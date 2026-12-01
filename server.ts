import express from 'express';
import cors from 'cors';
import { createServer as createViteServer } from 'vite';
import dotenv from 'dotenv';
import fs from 'fs';
import path from 'path';
import { createHash, randomBytes, randomUUID, timingSafeEqual } from 'crypto';
import { AsyncLocalStorage } from 'async_hooks';
import QRCode from 'qrcode';
import { fileURLToPath } from 'url';
import makeWASocket, {
  DisconnectReason,
  useMultiFileAuthState,
  Browsers,
  fetchLatestBaileysVersion,
  jidNormalizedUser,
  proto,
  type WAMessage,
} from '@whiskeysockets/baileys';
import pino from 'pino';

const userAgentPlatforms = proto.ClientPayload.UserAgent.Platform;
Object.defineProperty(userAgentPlatforms, 'WEB', { value: userAgentPlatforms.MACOS });

const PROJECT_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
dotenv.config({ path: path.join(PROJECT_ROOT, '.env') });
dotenv.config({ path: path.join(PROJECT_ROOT, '.env.local') });

const app = express();
const PORT = Number(process.env.PORT) || 3000;

app.use(express.json({ limit: '20mb' }));
app.use(cors());
app.use('/api', (req, res, next) => {
  res.setHeader('Cache-Control', 'no-store, no-cache, must-revalidate');
  res.setHeader('Pragma', 'no-cache');
  res.setHeader('Expires', '0');
  delete req.headers['if-none-match'];
  delete req.headers['if-modified-since'];
  next();
});


// --- TYPES ---

type KeywordMatchMode = 'keyword' | 'exact' | 'contains';

interface KeywordRule {
  id: string;
  keywords: string[];
  reply: string;
  matchMode: KeywordMatchMode;
  enabled: boolean;
}

interface OptionMenuOption {
  id: string;
  label: string;
  value: string;
  childLabels?: string[];
}

interface OptionMenuConfig {
  enabled: boolean;
  title: string;
  options: OptionMenuOption[];
}

interface AutoReplyConfig {
  enabled: boolean;
  keywordRules: KeywordRule[];
  fallbackEnabled: boolean;
  fallbackMessage: string;
  fallbackCooldownMinutes: number;
  typingDelaySeconds: number;
  autoReplyToGroups: boolean;
  autoReplyToAllChats: boolean;
  lastReplyGeneratedAt?: number;
  optionMenuConfig?: OptionMenuConfig;
}

interface ServerDataStore {
  account: {
    id: string;
    lidJid?: string;
    phoneNumber: string;
    displayName: string;
    profilePic: string;
    deviceInfo: string;
    isConnected: boolean;
    connectionState: 'disconnected' | 'connecting' | 'connected' | 'reconnecting';
    lastSyncTimestamp: number | null;
    totalMessagesCount: number;
    deduplicatedCount: number;
    syncErrors: string[];
  };
  lidToPn: Record<string, string>; // lidUser -> pnUser (digits)
  pnToLid: Record<string, string>; // pnUser (digits) -> lidUser
  contacts: any[];
  conversations: any[];
  messages: Record<string, any[]>;
  aiConfig: AutoReplyConfig;
  syncProgress: {
    isSyncing: boolean;
    progressPercent: number;
    currentPhase: string;
    processedItems: number;
    totalItems: number;
    lastSuccessTimestamp: number | null;
    error: string | null;
  };
}

interface QRConnectionStatus {
  isConnected: boolean;
  connectionState: ServerDataStore['account']['connectionState'];
  qrDataUrl: string | null;
  pairingCode: string | null;
  expiresInSeconds: number;
  retryAfterSeconds: number;
  error?: string;
}

interface SessionRuntime {
  id: string;
  ownerId: string;
  dataFile: string;
  authDir: string;
  avatarsDir: string;
  store: ServerDataStore;
  waSocket: any;
  currentRawQR: string | null;
  currentQRDataUrl: string | null;
  currentPairingCode: string | null;
  pendingDisplayName: string | null;
  isSocketStarting: boolean;
  nextSocketAttemptAt: number;
  qrSubscribers: Set<(status: QRConnectionStatus) => void>;
  pairingHandshakeTimer: ReturnType<typeof setTimeout> | null;
  reconnectTimer: ReturnType<typeof setTimeout> | null;
  isSocketReadyForPairing: boolean;
  socketReadyWaiters: Array<() => void>;
  lastPairingActivityAt: number;
  saveDebounceTimer: ReturnType<typeof setTimeout> | null;
  missingAvatarCache: Map<string, number>;
  inflightAvatarFetches: Map<string, Promise<Buffer | null>>;
  enrichmentQueue: Set<string>;
  isRunningEnrichment: boolean;
  lastFallbackSentMap: Map<string, number>;
  activeAutoReplyChats: Set<string>;
}

const DATA_DIR = process.env.WA_DATA_DIR
  ? path.resolve(process.env.WA_DATA_DIR)
  : path.resolve(PROJECT_ROOT, 'data');
const DATA_FILE = path.join(DATA_DIR, 'whatsapp_store.json');
const API_TOKENS_FILE = path.join(DATA_DIR, 'api_tokens.json');
const AUTH_DIR = path.join(DATA_DIR, 'wa_auth');
const AVATARS_DIR = path.join(DATA_DIR, 'avatars');

for (const dir of [DATA_DIR, AUTH_DIR, AVATARS_DIR, path.join(DATA_DIR, 'sessions')]) {
  if (!fs.existsSync(dir)) {
    fs.mkdirSync(dir, { recursive: true });
  }
}

interface ApiTokenRecord {
  id: string;
  name: string;
  hash: string;
  ownerId: string;
  createdAt: number;
  lastUsedAt: number | null;
  connectionEstablished?: boolean;
}

function loadApiTokens(): ApiTokenRecord[] {
  if (!fs.existsSync(API_TOKENS_FILE)) return [];
  try {
    const records = JSON.parse(fs.readFileSync(API_TOKENS_FILE, 'utf-8'));
    if (!Array.isArray(records)) throw new Error('API token store must contain an array.');
    return records
      .filter(
        (record) =>
          record &&
          typeof record.id === 'string' &&
          typeof record.name === 'string' &&
          typeof record.hash === 'string' &&
          /^[a-f0-9]{64}$/i.test(record.hash) &&
          typeof record.createdAt === 'number' &&
          (typeof record.lastUsedAt === 'number' || record.lastUsedAt === null)
      )
      .map((record) => ({
        ...record,
        ownerId: typeof record.ownerId === 'string' && record.ownerId.trim() ? record.ownerId : 'local',
      }));
  } catch (error) {
    console.error('Could not load API token store; API tokens are disabled until it is repaired:', error);
    return [];
  }
}

const apiTokens = loadApiTokens();

function saveApiTokens() {
  fs.writeFileSync(API_TOKENS_FILE, JSON.stringify(apiTokens, null, 2), 'utf-8');
}

function markTenantConnectionEstablished(ownerId: string) {
  let changed = false;
  for (const record of apiTokens) {
    if (record.ownerId === ownerId && record.connectionEstablished !== true) {
      record.connectionEstablished = true;
      changed = true;
    }
  }
  if (!changed) return;

  try {
    saveApiTokens();
  } catch (error) {
    console.error('Could not persist tenant connection state:', error);
  }
}

function validateNewTenantCredentials(
  tenantId: string,
  token: string
): { tokenHash: string } | { status: number; error: string } {
  if (!/^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/.test(tenantId) || tenantId.toLowerCase() === 'local') {
    return {
      status: 400,
      error: 'Tenant ID must be 1-64 letters, numbers, dots, underscores, or hyphens, and cannot be "local".',
    };
  }
  if (apiTokens.some((record) => record.ownerId === tenantId)) {
    return { status: 409, error: 'This tenant ID is already registered. Use its existing API token.' };
  }
  const isUuidV4Token =
    /^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/i.test(token);
  const isLegacyRandomToken = /^wsh_[0-9a-f]{64}$/i.test(token);
  const isLongHighEntropyToken =
    token.length >= 30 &&
    token.length <= 256 &&
    /^[A-Za-z0-9_-]+$/.test(token) &&
    new Set(token).size >= 20;
  if (
    token.toLowerCase() === tenantId.toLowerCase() ||
    (!isUuidV4Token && !isLegacyRandomToken && !isLongHighEntropyToken)
  ) {
    return {
      status: 400,
      error: 'API token must be a UUIDv4, an existing wsh_ plus 64-hex token, or 30-256 URL-safe characters with at least 20 distinct characters. It must differ from the tenant ID.',
    };
  }

  const tokenHash = createHash('sha256').update(token).digest('hex');
  if (apiTokens.some((record) => record.hash === tokenHash)) {
    return { status: 409, error: 'This API token already exists. Choose a different token value.' };
  }

  return { tokenHash };
}

const TENANT_REGISTRATION_WINDOW_MS = 60 * 60 * 1000;
const MAX_TENANT_REGISTRATIONS_PER_WINDOW = 10;
let tenantRegistrationWindowStartedAt = Date.now();
let tenantRegistrationsInWindow = 0;

function canRegisterTenant(): boolean {
  const now = Date.now();
  if (now - tenantRegistrationWindowStartedAt >= TENANT_REGISTRATION_WINDOW_MS) {
    tenantRegistrationWindowStartedAt = now;
    tenantRegistrationsInWindow = 0;
  }
  if (tenantRegistrationsInWindow >= MAX_TENANT_REGISTRATIONS_PER_WINDOW) return false;
  tenantRegistrationsInWindow += 1;
  return true;
}

function isLocalRequest(req: express.Request): boolean {
  const address = req.socket.remoteAddress || '';
  return address === '::1' || address === '127.0.0.1' || address === '::ffff:127.0.0.1';
}

function requireLocalRequest(req: express.Request, res: express.Response, next: express.NextFunction) {
  if (!isLocalRequest(req)) {
    return res.status(403).json({ error: 'API token management is only available from this machine.' });
  }
  next();
}

function isVersionedApiRequest(req: express.Request): boolean {
  return req.originalUrl.split('?')[0].startsWith('/api/v1/');
}

const sessionContext = new AsyncLocalStorage<SessionRuntime>();
let defaultSession: SessionRuntime;
const sessionRuntimes = new Map<string, SessionRuntime>();

function getSessionRuntime(): SessionRuntime {
  return sessionContext.getStore() || defaultSession;
}

function getQRConnectionStatus(): QRConnectionStatus {
  const recentPairingHandshake =
    runtime.lastPairingActivityAt > 0 && Date.now() - runtime.lastPairingActivityAt < 45000;
  const isHandshakeInProgress =
    !store.account.isConnected &&
    !runtime.currentQRDataUrl &&
    recentPairingHandshake;
  const connectionState = store.account.isConnected
    ? 'connected'
    : isHandshakeInProgress
      ? 'reconnecting'
      : runtime.currentQRDataUrl
        ? 'connecting'
        : store.account.connectionState === 'reconnecting'
          ? 'connecting'
          : store.account.connectionState;

  return {
    isConnected: store.account.isConnected,
    connectionState,
    qrDataUrl: runtime.currentQRDataUrl,
    pairingCode: runtime.currentPairingCode,
    expiresInSeconds: 60,
    retryAfterSeconds: connectionState === 'reconnecting'
      ? 10
      : runtime.currentQRDataUrl
        ? 50
        : Math.max(3, Math.ceil((runtime.nextSocketAttemptAt - Date.now()) / 1000)),
    error: store.syncProgress.error || undefined,
  };
}

function notifyQRSubscribers() {
  const status = getQRConnectionStatus();
  for (const subscriber of runtime.qrSubscribers) {
    subscriber(status);
  }
}

function clearPairingHandshakeTimer() {
  if (runtime.pairingHandshakeTimer) {
    clearTimeout(runtime.pairingHandshakeTimer);
    runtime.pairingHandshakeTimer = null;
  }
}

function schedulePairingHandshakeRecovery() {
  if (runtime.pairingHandshakeTimer) return;
  runtime.pairingHandshakeTimer = setTimeout(() => {
    runtime.pairingHandshakeTimer = null;
    if (
      store.account.isConnected ||
      runtime.currentQRDataUrl ||
      !runtime.lastPairingActivityAt
    ) {
      return;
    }

    if (runtime.isSocketStarting) {
      schedulePairingHandshakeRecovery();
      return;
    }

    console.error('WhatsApp pairing handshake timed out; restarting with fresh QR credentials.');
    runtime.lastPairingActivityAt = 0;
    void startWhatsAppSocket(true);
  }, 45000);
}

const runtime = new Proxy({} as SessionRuntime, {
  get(_target, property) {
    return Reflect.get(getSessionRuntime(), property);
  },
  set(_target, property, value) {
    return Reflect.set(getSessionRuntime(), property, value);
  },
});

function requireApiToken(req: express.Request, res: express.Response, next: express.NextFunction) {
  if (!isVersionedApiRequest(req)) {
    return next();
  }

  const authorization = req.get('authorization') || '';
  const match = authorization.match(/^Bearer\s+(\S+)$/i);
  if (!match) {
    return res.status(401).json({ error: 'A valid API token is required in the Authorization: Bearer header.' });
  }

  const providedHash = createHash('sha256').update(match[1]).digest('hex');
  const token = apiTokens.find((record) => {
    const storedHash = Buffer.from(record.hash, 'hex');
    const candidateHash = Buffer.from(providedHash, 'hex');
    return storedHash.length === candidateHash.length && timingSafeEqual(storedHash, candidateHash);
  });
  if (!token) {
    return res.status(401).json({ error: 'Invalid or revoked API token.' });
  }

  const tenantId = req.get('x-tenant-id');
  if (tenantId && tenantId !== token.ownerId) {
    return res.status(403).json({ error: 'X-Tenant-ID does not match the bearer token owner.' });
  }

  token.lastUsedAt = Date.now();
  try {
    saveApiTokens();
  } catch (error) {
    console.error('Could not update API token usage metadata:', error);
    return res.status(500).json({ error: 'Could not update API token metadata.' });
  }
  const runtime = getOrCreateSessionRuntime(token.ownerId);
  sessionContext.run(runtime, next);
}

// --- JID & PHONE NUMBER UTILITIES ---

function normalizeJid(rawJid?: string | null): string {
  if (!rawJid || typeof rawJid !== 'string') return '';
  const trimmed = rawJid.trim();
  if (!trimmed) return '';
  try {
    const norm = jidNormalizedUser(trimmed);
    if (norm) return norm;
  } catch {}
  if (trimmed.includes('@')) {
    const [userPart, domain] = trimmed.split('@');
    const cleanUser = userPart.split(':')[0];
    const normalizedDomain = domain === 'c.us' ? 's.whatsapp.net' : domain;
    return `${cleanUser}@${normalizedDomain}`;
  }
  return trimmed;
}

function isGroupJid(jid?: string | null): boolean {
  return Boolean(jid && jid.endsWith('@g.us'));
}

function isLidJid(jid?: string | null): boolean {
  if (!jid) return false;
  return jid.endsWith('@lid') || jid.endsWith('@hosted.lid');
}

function isPnJid(jid?: string | null): boolean {
  if (!jid) return false;
  return jid.endsWith('@s.whatsapp.net') || jid.endsWith('@c.us') || jid.endsWith('@hosted');
}

function extractUserPart(jid?: string | null): string {
  const norm = normalizeJid(jid);
  if (!norm.includes('@')) return norm;
  return norm.split('@')[0].split(':')[0];
}

function extractDigits(val?: string | null): string {
  if (!val) return '';
  return String(val).replace(/\D/g, '');
}

/**
 * Formats verified E.164 phone digits into a readable international number (e.g. +91 98765 43210).
 * Never pass @lid numbers here — only verified PN digits.
 */
function formatPhoneDisplay(rawDigitsOrJid?: string | null): string {
  if (!rawDigitsOrJid) return '';
  if (isLidJid(rawDigitsOrJid) || isGroupJid(rawDigitsOrJid)) return '';
  const userPart = rawDigitsOrJid.includes('@') ? extractUserPart(rawDigitsOrJid) : rawDigitsOrJid;
  const digits = extractDigits(userPart);
  if (digits.length < 7 || digits.length > 15) return '';

  // India (+91 XXXXX XXXXX)
  if (digits.length === 12 && digits.startsWith('91')) {
    return `+91 ${digits.slice(2, 7)} ${digits.slice(7)}`;
  }
  // US / Canada (+1 XXX XXX XXXX)
  if (digits.length === 11 && digits.startsWith('1')) {
    return `+1 ${digits.slice(1, 4)} ${digits.slice(4, 7)} ${digits.slice(7)}`;
  }
  // Pakistan (+92 XXX XXXXXXX)
  if (digits.length === 12 && digits.startsWith('92')) {
    return `+92 ${digits.slice(2, 5)} ${digits.slice(5)}`;
  }
  // UAE (+971 XX XXX XXXX)
  if (digits.length === 12 && digits.startsWith('971')) {
    return `+971 ${digits.slice(3, 5)} ${digits.slice(5, 8)} ${digits.slice(8)}`;
  }
  // UK (+44 XXXX XXXXXX)
  if (digits.length === 12 && digits.startsWith('44')) {
    return `+44 ${digits.slice(2, 6)} ${digits.slice(6)}`;
  }
  // Generic clean spacing
  if (digits.length > 10) {
    const ccLen = digits.length - 10;
    const cc = digits.slice(0, ccLen);
    const local = digits.slice(ccLen);
    return `+${cc} ${local.slice(0, 5)} ${local.slice(5)}`;
  }
  return `+${digits}`;
}

function isRawNumericOrLidName(name?: string | null, lidUser?: string, pnUser?: string): boolean {
  if (!name) return true;
  const trimmed = name.trim();
  if (!trimmed) return true;
  const digitsOnly = trimmed.replace(/[+\s()-]/g, '');
  if (/^\d{6,20}$/.test(digitsOnly)) {
    if (lidUser && digitsOnly === lidUser) return true;
    if (!trimmed.startsWith('+')) return true;
  }
  if (lidUser && (trimmed === lidUser || trimmed === `${lidUser}@lid`)) return true;
  if (pnUser && trimmed === pnUser) return true;
  return false;
}

// --- STORE INITIALIZATION & MIGRATION ---

function createCleanStore(): ServerDataStore {
  return {
    account: {
      id: '',
      phoneNumber: '',
      displayName: '',
      profilePic: '',
      deviceInfo: '',
      isConnected: false,
      connectionState: 'disconnected',
      lastSyncTimestamp: null,
      totalMessagesCount: 0,
      deduplicatedCount: 0,
      syncErrors: [],
    },
    lidToPn: {},
    pnToLid: {},
    contacts: [],
    conversations: [],
    messages: {},
    aiConfig: {
      enabled: false,
      keywordRules: [],
      fallbackEnabled: false,
      fallbackMessage: 'Thank you for your message! Our team will get back to you shortly.',
      fallbackCooldownMinutes: 0,
      typingDelaySeconds: 1,
      autoReplyToGroups: false,
      autoReplyToAllChats: true,
      optionMenuConfig: {
        enabled: true,
        title: 'Which service do you need?',
        options: [
          { id: 'sales', label: 'Sales', value: 'sales', childLabels: ['Sales 1', 'Sales 2', 'Cancel'] },
          { id: 'support', label: 'Support', value: 'support', childLabels: ['Support 1', 'Support 2', 'Cancel'] },
          { id: 'cancel', label: 'Cancel', value: 'cancel' },
        ],
      },
    },
    syncProgress: {
      isSyncing: false,
      progressPercent: 0,
      currentPhase: 'Awaiting WhatsApp QR pairing',
      processedItems: 0,
      totalItems: 0,
      lastSuccessTimestamp: null,
      error: null,
    },
  };
}

function migrateLegacyRulesFromJson(rawJson?: string): KeywordRule[] {
  if (!rawJson || !rawJson.trim()) return [];
  const rules: KeywordRule[] = [];
  try {
    const parsed = JSON.parse(rawJson.trim());
    const items = Array.isArray(parsed)
      ? parsed
      : Array.isArray(parsed?.qa)
      ? parsed.qa
      : Array.isArray(parsed?.rules)
      ? parsed.rules
      : [];
    for (const item of items) {
      if (!item || typeof item !== 'object') continue;
      const rawKw = item.keywords ?? item.keyword ?? item.question ?? item.q ?? item.trigger;
      const rawReply = item.reply ?? item.answer ?? item.a ?? item.response;
      let keywords: string[] = [];
      if (Array.isArray(rawKw)) {
        keywords = rawKw.map((k: any) => String(k).trim()).filter(Boolean);
      } else if (typeof rawKw === 'string') {
        keywords = rawKw.split(/[|,]/).map((k) => k.trim()).filter(Boolean);
      }
      if (keywords.length > 0 && rawReply) {
        rules.push({
          id: `rule_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`,
          keywords,
          reply: String(rawReply).trim(),
          matchMode: 'keyword',
          enabled: item.enabled !== false,
        });
      }
    }
  } catch {}
  return rules;
}

function sanitizeAvatarUrl(url?: string | null): string {
  if (!url || typeof url !== 'string') return '';
  if (url.includes('images.unsplash.com') || url.includes('placeholder.com') || url.includes('picsum.photos')) {
    return '';
  }
  return url;
}

function loadStore(dataFile = DATA_FILE): ServerDataStore {
  try {
    if (fs.existsSync(dataFile)) {
      const content = fs.readFileSync(dataFile, 'utf-8').trim();
      if (content) {
        const parsed = JSON.parse(content);
        if (parsed && parsed.account && Array.isArray(parsed.conversations)) {
          const base = createCleanStore();
          const legacyCfg = parsed.aiConfig || {};
          const migratedRules = Array.isArray(legacyCfg.keywordRules)
            ? legacyCfg.keywordRules
            : migrateLegacyRulesFromJson(legacyCfg.businessKnowledgeBase);

          const fallbackMsg =
            typeof legacyCfg.fallbackMessage === 'string'
              ? legacyCfg.fallbackMessage
              : typeof legacyCfg.noMatchFallback === 'string' && legacyCfg.noMatchFallback.trim()
              ? legacyCfg.noMatchFallback.trim()
              : base.aiConfig.fallbackMessage;

          const fallbackOn =
            legacyCfg.fallbackEnabled !== undefined
              ? Boolean(legacyCfg.fallbackEnabled)
              : Boolean(legacyCfg.noMatchFallback && String(legacyCfg.noMatchFallback).trim());

          const hydrated: ServerDataStore = {
            ...base,
            ...parsed,
            lidToPn: parsed.lidToPn || {},
            pnToLid: parsed.pnToLid || {},
            aiConfig: {
              enabled: Boolean(legacyCfg.enabled),
              keywordRules: migratedRules,
              fallbackEnabled: fallbackOn,
              fallbackMessage: fallbackMsg,
              fallbackCooldownMinutes: Number(legacyCfg.fallbackCooldownMinutes) || 0,
              typingDelaySeconds: Number(legacyCfg.typingDelaySeconds) || 1,
              autoReplyToGroups: Boolean(legacyCfg.autoReplyToGroups),
              autoReplyToAllChats: legacyCfg.autoReplyToAllChats !== undefined ? Boolean(legacyCfg.autoReplyToAllChats) : true,
              lastReplyGeneratedAt: legacyCfg.lastReplyGeneratedAt,
              optionMenuConfig:
                legacyCfg.optionMenuConfig && typeof legacyCfg.optionMenuConfig === 'object'
                  ? {
                      enabled: Boolean(legacyCfg.optionMenuConfig.enabled),
                      title: String(legacyCfg.optionMenuConfig.title || 'Which service do you need?'),
                      options: Array.isArray(legacyCfg.optionMenuConfig.options)
                        ? legacyCfg.optionMenuConfig.options.map((opt: any) => ({
                            id: String(opt?.id || opt?.value || opt?.label || `option_${Math.random().toString(36).slice(2, 8)}`),
                            label: String(opt?.label || opt?.value || 'Option'),
                            value: String(opt?.value || opt?.label || 'option'),
                            childLabels: Array.isArray(opt?.childLabels)
                              ? opt.childLabels.map((child: any) => String(child).trim()).filter(Boolean)
                              : Array.isArray(opt?.children)
                              ? opt.children.map((child: any) => String(child).trim()).filter(Boolean)
                              : [],
                          }))
                        : base.aiConfig.optionMenuConfig?.options || [],
                    }
                  : base.aiConfig.optionMenuConfig,
            },
          };

          hydrated.account.profilePic = sanitizeAvatarUrl(hydrated.account.profilePic);
          if (!hydrated.account.isConnected) {
            hydrated.account.connectionState = 'disconnected';
          }

          // Clean up any legacy fake Unsplash avatars or raw @lid phone numbers in stored conversations
          for (const conv of hydrated.conversations) {
            conv.avatarUrl = sanitizeAvatarUrl(conv.avatarUrl);
            if (isLidJid(conv.id)) {
              conv.lidJid = normalizeJid(conv.id);
              const lidUser = extractUserPart(conv.id);
              const mappedPn = hydrated.lidToPn[lidUser];
              if (mappedPn) {
                conv.pnJid = `${mappedPn}@s.whatsapp.net`;
                conv.phoneNumber = formatPhoneDisplay(mappedPn);
              } else if (conv.phoneNumber && extractDigits(conv.phoneNumber) === lidUser) {
                // Strip false @lid number that was mistakenly saved as phoneNumber
                conv.phoneNumber = undefined;
              }
            } else if (isPnJid(conv.id)) {
              conv.pnJid = normalizeJid(conv.id);
              conv.phoneNumber = formatPhoneDisplay(conv.id);
            }
          }

          for (const contact of hydrated.contacts) {
            contact.avatarUrl = sanitizeAvatarUrl(contact.avatarUrl);
          }

          return hydrated;
        }
      }
    }
  } catch (err) {
    console.error('Error reading store file, initializing clean store:', err);
  }
  const clean = createCleanStore();
  fs.writeFileSync(dataFile, JSON.stringify(clean, null, 2), 'utf-8');
  return clean;
}

function saveStore(data: ServerDataStore, immediate = false) {
  const runtime = getSessionRuntime();
  if (immediate) {
    if (runtime.saveDebounceTimer) {
      clearTimeout(runtime.saveDebounceTimer);
      runtime.saveDebounceTimer = null;
    }
    try {
      fs.writeFileSync(runtime.dataFile, JSON.stringify(data, null, 2), 'utf-8');
    } catch (err) {
      console.error('Error writing store file:', err);
    }
    return;
  }
  if (runtime.saveDebounceTimer) return;
  runtime.saveDebounceTimer = setTimeout(() => {
    runtime.saveDebounceTimer = null;
    try {
      fs.writeFileSync(runtime.dataFile, JSON.stringify(data, null, 2), 'utf-8');
    } catch (err) {
      console.error('Error writing store file:', err);
    }
  }, 400);
}

function createSessionRuntime(ownerId: string, id: string, dataDir: string): SessionRuntime {
  for (const dir of [dataDir, path.join(dataDir, 'wa_auth'), path.join(dataDir, 'avatars')]) {
    fs.mkdirSync(dir, { recursive: true });
  }
  return {
    id,
    ownerId,
    dataFile: path.join(dataDir, 'whatsapp_store.json'),
    authDir: path.join(dataDir, 'wa_auth'),
    avatarsDir: path.join(dataDir, 'avatars'),
    store: loadStore(path.join(dataDir, 'whatsapp_store.json')),
    waSocket: null,
    currentRawQR: null,
    currentQRDataUrl: null,
    currentPairingCode: null,
    pendingDisplayName: null,
    isSocketStarting: false,
    nextSocketAttemptAt: 0,
    qrSubscribers: new Set(),
    pairingHandshakeTimer: null,
    reconnectTimer: null,
    isSocketReadyForPairing: false,
    socketReadyWaiters: [],
    lastPairingActivityAt: 0,
    saveDebounceTimer: null,
    missingAvatarCache: new Map(),
    inflightAvatarFetches: new Map(),
    enrichmentQueue: new Set(),
    isRunningEnrichment: false,
    lastFallbackSentMap: new Map(),
    activeAutoReplyChats: new Set(),
  };
}

defaultSession = createSessionRuntime('local', 'local', DATA_DIR);
sessionRuntimes.set(defaultSession.ownerId, defaultSession);

const store = new Proxy({} as ServerDataStore, {
  get(_target, property) {
    return Reflect.get(getSessionRuntime().store, property);
  },
  set(_target, property, value) {
    return Reflect.set(getSessionRuntime().store, property, value);
  },
  has(_target, property) {
    return Reflect.has(getSessionRuntime().store, property);
  },
  ownKeys() {
    return Reflect.ownKeys(getSessionRuntime().store);
  },
  getOwnPropertyDescriptor(_target, property) {
    const descriptor = Reflect.getOwnPropertyDescriptor(getSessionRuntime().store, property);
    return descriptor ? { ...descriptor, configurable: true } : undefined;
  },
});

// Load any existing Baileys lid-mapping files from AUTH_DIR into store.lidToPn / pnToLid
function hydrateLidMappingsFromAuthDir() {
  try {
    const authDir = getSessionRuntime().authDir;
    if (!fs.existsSync(authDir)) return;
    const files = fs.readdirSync(authDir);
    for (const file of files) {
      if (file.startsWith('lid-mapping-') && file.endsWith('_reverse.json')) {
        const lidUser = file.replace(/^lid-mapping-/, '').replace(/_reverse\.json$/, '');
        const raw = fs.readFileSync(path.join(authDir, file), 'utf-8');
        const pnUser = JSON.parse(raw);
        if (lidUser && typeof pnUser === 'string' && /^\d+$/.test(pnUser)) {
          store.lidToPn[lidUser] = pnUser;
          store.pnToLid[pnUser] = lidUser;
        }
      }
    }
  } catch {}
}

sessionContext.run(defaultSession, hydrateLidMappingsFromAuthDir);

function getOrCreateSessionRuntime(ownerId: string): SessionRuntime {
  const existing = sessionRuntimes.get(ownerId);
  if (existing) return existing;

  const directoryKey = createHash('sha256').update(ownerId).digest('hex');
  const dataDir = path.join(DATA_DIR, 'sessions', directoryKey);
  const runtime = createSessionRuntime(ownerId, ownerId, dataDir);
  sessionRuntimes.set(ownerId, runtime);
  sessionContext.run(runtime, hydrateLidMappingsFromAuthDir);
  return runtime;
}

// --- LID <-> PHONE NUMBER RESOLUTION & CONVERSATION MERGING ---

function getKnownPnDigitsForJid(jid?: string | null, altJid?: string | null): string {
  if (altJid && isPnJid(altJid)) {
    return extractDigits(extractUserPart(altJid));
  }
  if (jid && isPnJid(jid)) {
    return extractDigits(extractUserPart(jid));
  }
  if (jid && isLidJid(jid)) {
    const lidUser = extractUserPart(jid);
    if (store.lidToPn[lidUser]) return store.lidToPn[lidUser];
  }
  if (altJid && isLidJid(altJid)) {
    const lidUser = extractUserPart(altJid);
    if (store.lidToPn[lidUser]) return store.lidToPn[lidUser];
  }
  return '';
}

function getKnownLidUserForJid(jid?: string | null, altJid?: string | null): string {
  if (jid && isLidJid(jid)) return extractUserPart(jid);
  if (altJid && isLidJid(altJid)) return extractUserPart(altJid);
  if (jid && isPnJid(jid)) {
    const pnUser = extractDigits(extractUserPart(jid));
    if (store.pnToLid[pnUser]) return store.pnToLid[pnUser];
  }
  if (altJid && isPnJid(altJid)) {
    const pnUser = extractDigits(extractUserPart(altJid));
    if (store.pnToLid[pnUser]) return store.pnToLid[pnUser];
  }
  return '';
}

function findContactForPeer(jid?: string | null, altJid?: string | null): any | undefined {
  const norm = normalizeJid(jid);
  const normAlt = normalizeJid(altJid);
  const pnDigits = getKnownPnDigitsForJid(norm, normAlt);
  const lidUser = getKnownLidUserForJid(norm, normAlt);
  const pnJid = pnDigits ? `${pnDigits}@s.whatsapp.net` : '';
  const lidJid = lidUser ? `${lidUser}@lid` : '';

  return store.contacts.find((c) => {
    const cid = normalizeJid(c.id);
    return (
      (norm && (cid === norm || c.pnJid === norm || c.lidJid === norm)) ||
      (normAlt && (cid === normAlt || c.pnJid === normAlt || c.lidJid === normAlt)) ||
      (pnJid && (cid === pnJid || c.pnJid === pnJid)) ||
      (lidJid && (cid === lidJid || c.lidJid === lidJid))
    );
  });
}

function findConversationForPeer(jid?: string | null, altJid?: string | null): any | undefined {
  const norm = normalizeJid(jid);
  if (!norm) return undefined;
  if (isGroupJid(norm)) {
    return store.conversations.find((c) => normalizeJid(c.id) === norm);
  }

  const normAlt = normalizeJid(altJid);
  const pnDigits = getKnownPnDigitsForJid(norm, normAlt);
  const lidUser = getKnownLidUserForJid(norm, normAlt);
  const pnJid = pnDigits ? `${pnDigits}@s.whatsapp.net` : '';
  const lidJid = lidUser ? `${lidUser}@lid` : '';

  return store.conversations.find((c) => {
    if (c.isGroup) return false;
    const cid = normalizeJid(c.id);
    return (
      cid === norm ||
      (normAlt && cid === normAlt) ||
      (pnJid && (cid === pnJid || c.pnJid === pnJid)) ||
      (lidJid && (cid === lidJid || c.lidJid === lidJid))
    );
  });
}

/**
 * Registers a verified LID <-> Phone Number pair and reconciles any existing contacts/conversations
 * so actual phone numbers appear immediately and duplicate @lid/@s.whatsapp.net threads merge cleanly.
 */
function registerLidPnMapping(rawA?: string | null, rawB?: string | null): boolean {
  if (!rawA || !rawB) return false;
  let lidJid = '';
  let pnJid = '';

  const normA = normalizeJid(rawA);
  const normB = normalizeJid(rawB);

  if (isLidJid(normA) && isPnJid(normB)) {
    lidJid = normA;
    pnJid = normB;
  } else if (isPnJid(normA) && isLidJid(normB)) {
    pnJid = normA;
    lidJid = normB;
  } else if (isLidJid(normA) && /^\+?\d{7,15}$/.test(normB)) {
    lidJid = normA;
    pnJid = `${extractDigits(normB)}@s.whatsapp.net`;
  } else if (isLidJid(normB) && /^\+?\d{7,15}$/.test(normA)) {
    lidJid = normB;
    pnJid = `${extractDigits(normA)}@s.whatsapp.net`;
  } else {
    return false;
  }

  const lidUser = extractUserPart(lidJid);
  const pnUser = extractDigits(extractUserPart(pnJid));
  if (!lidUser || !pnUser || pnUser.length < 7) return false;

  const isNew = store.lidToPn[lidUser] !== pnUser;
  store.lidToPn[lidUser] = pnUser;
  store.pnToLid[pnUser] = lidUser;

  const canonicalPnJid = `${pnUser}@s.whatsapp.net`;
  const canonicalLidJid = `${lidUser}@lid`;
  const formattedPhone = formatPhoneDisplay(pnUser);

  // Update matching contacts
  for (const c of store.contacts) {
    const cid = normalizeJid(c.id);
    if (cid === canonicalLidJid || cid === canonicalPnJid || c.lidJid === canonicalLidJid || c.pnJid === canonicalPnJid) {
      c.pnJid = canonicalPnJid;
      c.lidJid = canonicalLidJid;
      c.phoneNumber = formattedPhone;
      if (isRawNumericOrLidName(c.name, lidUser, pnUser)) {
        c.name = c.pushName || formattedPhone;
      }
    }
  }

  // Reconcile or merge conversations if both @lid and @s.whatsapp.net exist
  const matchingConvs = store.conversations.filter((conv) => {
    if (conv.isGroup) return false;
    const cid = normalizeJid(conv.id);
    return (
      cid === canonicalLidJid ||
      cid === canonicalPnJid ||
      conv.lidJid === canonicalLidJid ||
      conv.pnJid === canonicalPnJid
    );
  });

  if (matchingConvs.length === 1) {
    const conv = matchingConvs[0];
    conv.pnJid = canonicalPnJid;
    conv.lidJid = canonicalLidJid;
    conv.phoneNumber = formattedPhone;
    const contact = findContactForPeer(canonicalPnJid, canonicalLidJid);
    if (isRawNumericOrLidName(conv.name, lidUser, pnUser)) {
      const betterName =
        (contact && !isRawNumericOrLidName(contact.name, lidUser, pnUser) ? contact.name : '') ||
        conv.pushName ||
        formattedPhone;
      conv.name = betterName;
    }
  } else if (matchingConvs.length > 1) {
    // Merge into primary conversation (prefer PN JID as canonical ID)
    const primary =
      matchingConvs.find((c) => normalizeJid(c.id) === canonicalPnJid) || matchingConvs[0];
    const others = matchingConvs.filter((c) => c !== primary);

    primary.pnJid = canonicalPnJid;
    primary.lidJid = canonicalLidJid;
    primary.phoneNumber = formattedPhone;

    for (const other of others) {
      if (isRawNumericOrLidName(primary.name, lidUser, pnUser) && !isRawNumericOrLidName(other.name, lidUser, pnUser)) {
        primary.name = other.name;
      }
      primary.pushName = primary.pushName || other.pushName;
      primary.avatarUrl = primary.avatarUrl || other.avatarUrl;
      primary.unreadCount = (primary.unreadCount || 0) + (other.unreadCount || 0);
      primary.aiAutoReplyEnabled = Boolean(primary.aiAutoReplyEnabled || other.aiAutoReplyEnabled);

      const otherMsgs = store.messages[other.id] || [];
      if (otherMsgs.length > 0) {
        if (!store.messages[primary.id]) store.messages[primary.id] = [];
        const existingHashes = new Set(
          store.messages[primary.id].map((m: any) => m.id || m.dedupHash)
        );
        for (const m of otherMsgs) {
          if (!existingHashes.has(m.id) && !existingHashes.has(m.dedupHash)) {
            store.messages[primary.id].push({ ...m, chatId: primary.id });
          }
        }
        delete store.messages[other.id];
      }
    }

    if (store.messages[primary.id]?.length) {
      store.messages[primary.id].sort((a: any, b: any) => a.timestamp - b.timestamp);
      const last = store.messages[primary.id][store.messages[primary.id].length - 1];
      primary.lastMessage = {
        content: last.content,
        timestamp: last.timestamp,
        senderName: last.senderName,
        isFromMe: last.isFromMe,
        status: last.status,
      };
      primary.oldestMessageTimestamp = store.messages[primary.id][0].timestamp;
    }

    if (isRawNumericOrLidName(primary.name, lidUser, pnUser)) {
      primary.name = primary.pushName || formattedPhone;
    }

    const otherSet = new Set(others);
    store.conversations = store.conversations.filter((c) => !otherSet.has(c));
  }

  return isNew;
}

function resolveDisplayInfo(jid: string, altJid?: string, fallbackPushName?: string): {
  displayName: string;
  phoneNumber: string | undefined;
  pnJid: string | undefined;
  lidJid: string | undefined;
} {
  const norm = normalizeJid(jid);
  if (isGroupJid(norm)) {
    const existing = findConversationForPeer(norm);
    return {
      displayName: existing?.name || fallbackPushName || 'WhatsApp Group',
      phoneNumber: undefined,
      pnJid: undefined,
      lidJid: undefined,
    };
  }

  const pnDigits = getKnownPnDigitsForJid(norm, altJid);
  const lidUser = getKnownLidUserForJid(norm, altJid);
  const pnJid = pnDigits ? `${pnDigits}@s.whatsapp.net` : undefined;
  const lidJid = lidUser ? `${lidUser}@lid` : undefined;
  const formattedPhone = pnDigits ? formatPhoneDisplay(pnDigits) : undefined;

  const contact = findContactForPeer(norm, altJid);
  const cleanContactName =
    contact?.name && !isRawNumericOrLidName(contact.name, lidUser, pnDigits)
      ? contact.name
      : '';
  const cleanPushName =
    fallbackPushName && !isRawNumericOrLidName(fallbackPushName, lidUser, pnDigits)
      ? fallbackPushName
      : contact?.pushName && !isRawNumericOrLidName(contact.pushName, lidUser, pnDigits)
      ? contact.pushName
      : '';

  const displayName =
    cleanContactName ||
    cleanPushName ||
    formattedPhone ||
    'WhatsApp Contact';

  return {
    displayName,
    phoneNumber: formattedPhone,
    pnJid,
    lidJid,
  };
}

// --- BAILEYS WHATSAPP SOCKET & PROFILE PICTURE ENGINE ---

function getAvatarFileKey(jid: string): string {
  const norm = normalizeJid(jid);
  const pnDigits = getKnownPnDigitsForJid(norm);
  const canonical = pnDigits ? `${pnDigits}@s.whatsapp.net` : norm;
  return canonical.replace(/[^a-zA-Z0-9._-]/g, '_');
}

async function fetchAndCacheAvatarBuffer(rawTarget: string, forceRefresh = false): Promise<Buffer | null> {
  const isMe = rawTarget === 'me';
  const baseJid = isMe ? normalizeJid(store.account.id) : normalizeJid(rawTarget);
  if (!baseJid) return null;

  const fileKey = isMe ? `me_${extractDigits(store.account.phoneNumber) || 'account'}` : getAvatarFileKey(baseJid);
  const diskPath = path.join(runtime.avatarsDir, `${fileKey}.jpg`);

  if (!forceRefresh && fs.existsSync(diskPath)) {
    try {
      const stat = fs.statSync(diskPath);
      // Serve cached file directly if < 12 hours old (or if socket is currently offline)
      if (stat.size > 0 && (Date.now() - stat.mtimeMs < 12 * 60 * 60 * 1000 || !store.account.isConnected)) {
        return fs.readFileSync(diskPath);
      }
    } catch {}
  }

  if (!forceRefresh) {
    const missingSince = runtime.missingAvatarCache.get(fileKey);
    if (missingSince && Date.now() - missingSince < 5 * 60 * 1000) {
      return null;
    }
  }

  if (!runtime.waSocket || !store.account.isConnected) {
    if (fs.existsSync(diskPath)) {
      try {
        return fs.readFileSync(diskPath);
      } catch {}
    }
    return null;
  }

  const existingInflight = runtime.inflightAvatarFetches.get(fileKey);
  if (existingInflight) return existingInflight;

  const task = (async (): Promise<Buffer | null> => {
    try {
      const candidates: string[] = [];
      if (isMe) {
        if (baseJid) candidates.push(baseJid);
        if (store.account.lidJid) candidates.push(normalizeJid(store.account.lidJid));
      } else if (isGroupJid(baseJid)) {
        candidates.push(baseJid);
      } else {
        const pnDigits = getKnownPnDigitsForJid(baseJid);
        const lidUser = getKnownLidUserForJid(baseJid);
        if (pnDigits) candidates.push(`${pnDigits}@s.whatsapp.net`);
        if (lidUser) candidates.push(`${lidUser}@lid`);
        if (!candidates.includes(baseJid)) candidates.push(baseJid);
      }

      let resolvedUrl: string | undefined;
      for (const candidateJid of candidates) {
        if (!candidateJid) continue;
        // Try full image first, then preview thumbnail
        for (const picType of ['image', 'preview'] as const) {
          try {
            const url = await runtime.waSocket.profilePictureUrl(candidateJid, picType, 7000);
            if (url && typeof url === 'string' && url.startsWith('http')) {
              resolvedUrl = url;
              break;
            }
          } catch {}
        }
        if (resolvedUrl) break;
      }

      if (!resolvedUrl) {
        runtime.missingAvatarCache.set(fileKey, Date.now());
        return null;
      }

      const imgRes = await fetch(resolvedUrl);
      if (!imgRes.ok) {
        runtime.missingAvatarCache.set(fileKey, Date.now());
        return null;
      }

      const arrayBuf = await imgRes.arrayBuffer();
      const buf = Buffer.from(arrayBuf);
      if (buf.length < 64) {
        runtime.missingAvatarCache.set(fileKey, Date.now());
        return null;
      }

      fs.writeFileSync(diskPath, buf);
      runtime.missingAvatarCache.delete(fileKey);

      const statMtime = Math.floor(fs.statSync(diskPath).mtimeMs);
      const avatarApiPrefix = runtime.ownerId === 'local' ? '/api/avatar' : '/api/v1/avatar';
      let storeChanged = false;
      if (isMe) {
        const nextUrl = `${avatarApiPrefix}/me?v=${statMtime}`;
        if (store.account.profilePic !== nextUrl) {
          store.account.profilePic = nextUrl;
          storeChanged = true;
        }
      } else {
        const conv = findConversationForPeer(baseJid);
        if (conv) {
          const nextUrl = `${avatarApiPrefix}/${encodeURIComponent(conv.id)}?v=${statMtime}`;
          if (conv.avatarUrl !== nextUrl) {
            conv.avatarUrl = nextUrl;
            storeChanged = true;
          }
        }
        const contact = findContactForPeer(baseJid);
        if (contact) {
          const nextUrl = `${avatarApiPrefix}/${encodeURIComponent(contact.id)}?v=${statMtime}`;
          if (contact.avatarUrl !== nextUrl) {
            contact.avatarUrl = nextUrl;
            storeChanged = true;
          }
        }
      }
      if (storeChanged) {
        saveStore(store);
      }
      return buf;
    } catch {
      runtime.missingAvatarCache.set(fileKey, Date.now());
      return null;
    } finally {
      runtime.inflightAvatarFetches.delete(fileKey);
    }
  })();

  runtime.inflightAvatarFetches.set(fileKey, task);
  return task;
}

/**
 * Background worker that resolves missing @lid -> actual phone numbers, group names, and profile pictures.
 */
function enqueueEnrichment(jids: string[]) {
  for (const j of jids) {
    const norm = j === 'me' ? 'me' : normalizeJid(j);
    if (norm && norm !== 'status@broadcast') {
      runtime.enrichmentQueue.add(norm);
    }
  }
  runEnrichmentWorker();
}

async function runEnrichmentWorker() {
  if (runtime.isRunningEnrichment) return;
  runtime.isRunningEnrichment = true;

  try {
    while (runtime.enrichmentQueue.size > 0 && runtime.waSocket && store.account.isConnected) {
      const nextJid = runtime.enrichmentQueue.values().next().value;
      if (!nextJid) break;
      runtime.enrichmentQueue.delete(nextJid);

      if (nextJid === 'me') {
        await fetchAndCacheAvatarBuffer('me');
        continue;
      }

      // 1. If @lid chat has no resolved phone number yet, query Baileys LIDMappingStore
      if (isLidJid(nextJid)) {
        const lidUser = extractUserPart(nextJid);
        if (!store.lidToPn[lidUser] && runtime.waSocket?.signalRepository?.lidMapping) {
          try {
            const pnJid = await runtime.waSocket.signalRepository.lidMapping.getPNForLID(nextJid);
            if (pnJid) {
              registerLidPnMapping(nextJid, pnJid);
              saveStore(store);
            }
          } catch {}
        }
      }

      // 2. If group chat is missing real group subject or participants, fetch groupMetadata
      if (isGroupJid(nextJid) && typeof runtime.waSocket?.groupMetadata === 'function') {
        const conv = findConversationForPeer(nextJid);
        if (conv && (!conv.name || conv.name === extractUserPart(nextJid) || conv.name === 'WhatsApp Group' || !conv.participants?.length)) {
          try {
            const meta = await runtime.waSocket.groupMetadata(nextJid);
            if (meta?.subject) {
              conv.name = meta.subject;
            }
            if (Array.isArray(meta?.participants)) {
              for (const p of meta.participants) {
                if (p.lid && p.phoneNumber) {
                  registerLidPnMapping(p.lid, p.phoneNumber);
                } else if (isLidJid(p.id) && p.phoneNumber) {
                  registerLidPnMapping(p.id, p.phoneNumber);
                }
              }
              conv.participants = meta.participants.map((p: any) => {
                const info = resolveDisplayInfo(p.id, p.phoneNumber || p.lid, p.notify || p.name);
                return {
                  id: normalizeJid(p.id),
                  name: info.displayName,
                  phoneNumber: info.phoneNumber || '',
                  avatarUrl: '',
                  isAdmin: Boolean(p.admin),
                };
              });
            }
            saveStore(store);
          } catch {}
        }
      }

      // 3. Pre-fetch profile picture if not cached yet
      const conv = findConversationForPeer(nextJid);
      if (!conv || !conv.avatarUrl) {
        await fetchAndCacheAvatarBuffer(nextJid);
      }

      // Polite 220ms pause between WhatsApp IQ requests
      await new Promise((r) => setTimeout(r, 220));
    }
  } finally {
    runtime.isRunningEnrichment = false;
  }
}

function notifySocketReady() {
  runtime.isSocketReadyForPairing = true;
  const waiters = runtime.socketReadyWaiters.splice(0, runtime.socketReadyWaiters.length);
  for (const resolve of waiters) {
    resolve();
  }
}

function waitForSocketReady(timeoutMs = 15000): Promise<void> {
  if (runtime.isSocketReadyForPairing && runtime.waSocket) {
    return Promise.resolve();
  }
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => {
      runtime.socketReadyWaiters = runtime.socketReadyWaiters.filter((w) => w !== onReady);
      reject(new Error('Timed out waiting for WhatsApp pairing socket to initialize. Please try again.'));
    }, timeoutMs);

    const onReady = () => {
      clearTimeout(timer);
      resolve();
    };
    runtime.socketReadyWaiters.push(onReady);
  });
}

function formatPairingCode(rawCode: string): string {
  const cleaned = rawCode.replace(/[^A-Za-z0-9]/g, '').toUpperCase();
  if (cleaned.length === 8) {
    return `${cleaned.slice(0, 4)}-${cleaned.slice(4, 8)}`;
  }
  return rawCode;
}

function extractMessageContent(msg: WAMessage): { content: string; messageType: string } {
  if (!msg.message) return { content: '', messageType: 'text' };
  const m = msg.message;
  if (m.conversation) return { content: m.conversation, messageType: 'text' };
  if (m.extendedTextMessage?.text) return { content: m.extendedTextMessage.text, messageType: 'text' };
  if (m.imageMessage) return { content: m.imageMessage.caption || '[Photo]', messageType: 'image' };
  if (m.videoMessage) return { content: m.videoMessage.caption || '[Video]', messageType: 'video' };
  if (m.audioMessage) return { content: '[Voice Note]', messageType: 'audio' };
  if (m.documentMessage) return { content: m.documentMessage.fileName || '[Document]', messageType: 'document' };
  if (m.buttonsResponseMessage?.selectedDisplayText) {
    return { content: m.buttonsResponseMessage.selectedDisplayText, messageType: 'text' };
  }
  if (m.listResponseMessage?.title) {
    return { content: m.listResponseMessage.title, messageType: 'text' };
  }
  if (m.protocolMessage) return { content: '', messageType: 'system' };
  return { content: '', messageType: 'text' };
}

function generateDedupHash(chatId: string, sender: string, timestamp: number, content: string): string {
  const normalized = `${chatId}|${sender.trim().toLowerCase()}|${timestamp}|${content.trim().substring(0, 100)}`;
  let hash = 0;
  for (let i = 0; i < normalized.length; i++) {
    const char = normalized.charCodeAt(i);
    hash = (hash << 5) - hash + char;
    hash |= 0;
  }
  return `hash_${Math.abs(hash).toString(36)}`;
}

async function resetAuthDirectory() {
  try {
    fs.rmSync(runtime.authDir, { recursive: true, force: true });
    fs.mkdirSync(runtime.authDir, { recursive: true });
  } catch (e) {
    console.error('Error clearing auth directory:', e);
  }
}

function ingestContactRecord(c: any) {
  if (!c?.id) return;
  const normId = normalizeJid(c.id);
  if (!normId || normId === 'status@broadcast') return;

  // Register any LID <-> Phone Number pair present on this contact
  if (c.lid && c.phoneNumber) {
    registerLidPnMapping(c.lid, c.phoneNumber);
  }
  if (isLidJid(normId) && c.phoneNumber) {
    registerLidPnMapping(normId, c.phoneNumber);
  }
  if (isPnJid(normId) && c.lid) {
    registerLidPnMapping(c.lid, normId);
  }

  const pnDigits = getKnownPnDigitsForJid(normId, c.phoneNumber || c.lid);
  const lidUser = getKnownLidUserForJid(normId, c.lid || c.phoneNumber);
  const pnJid = pnDigits ? `${pnDigits}@s.whatsapp.net` : undefined;
  const lidJid = lidUser ? `${lidUser}@lid` : undefined;
  const formattedPhone = pnDigits ? formatPhoneDisplay(pnDigits) : undefined;

  const rawSavedName = c.name || c.verifiedName || '';
  const rawPushName = c.notify || '';

  const existing = findContactForPeer(normId, c.phoneNumber || c.lid);
  const bestName =
    (rawSavedName && !isRawNumericOrLidName(rawSavedName, lidUser, pnDigits) ? rawSavedName : '') ||
    (existing?.name && !isRawNumericOrLidName(existing.name, lidUser, pnDigits) ? existing.name : '') ||
    (rawPushName && !isRawNumericOrLidName(rawPushName, lidUser, pnDigits) ? rawPushName : '') ||
    formattedPhone ||
    'WhatsApp Contact';

  if (existing) {
    existing.pnJid = pnJid || existing.pnJid;
    existing.lidJid = lidJid || existing.lidJid;
    existing.phoneNumber = formattedPhone || existing.phoneNumber;
    existing.pushName = rawPushName || existing.pushName;
    if (bestName && (!existing.name || isRawNumericOrLidName(existing.name, lidUser, pnDigits) || rawSavedName)) {
      existing.name = bestName;
    }
  } else {
    store.contacts.push({
      id: pnJid || normId,
      pnJid,
      lidJid,
      name: bestName,
      pushName: rawPushName || undefined,
      phoneNumber: formattedPhone,
      avatarUrl: '',
      isWhatsAppUser: true,
    });
  }

  // Propagate resolved name & phone number to matching conversation immediately
  const conv = findConversationForPeer(normId, c.phoneNumber || c.lid);
  if (conv && !conv.isGroup) {
    conv.pnJid = pnJid || conv.pnJid;
    conv.lidJid = lidJid || conv.lidJid;
    conv.phoneNumber = formattedPhone || conv.phoneNumber;
    conv.pushName = rawPushName || conv.pushName;
    if (
      rawSavedName ||
      isRawNumericOrLidName(conv.name, lidUser, pnDigits) ||
      conv.name === 'WhatsApp Contact'
    ) {
      conv.name = bestName;
    }
  }
}

function upsertConversationFromChat(ch: any): any | null {
  if (!ch?.id) return null;
  const normId = normalizeJid(ch.id);
  if (!normId || normId === 'status@broadcast' || normId.endsWith('@newsletter')) return null;

  const isGroup = isGroupJid(normId);
  if (!isGroup) {
    if (ch.lidJid && ch.pnJid) registerLidPnMapping(ch.lidJid, ch.pnJid);
    if (isLidJid(normId) && ch.pnJid) registerLidPnMapping(normId, ch.pnJid);
    if (isPnJid(normId) && ch.lidJid) registerLidPnMapping(ch.lidJid, normId);
  }

  const altJid = ch.pnJid || ch.lidJid;
  const info = resolveDisplayInfo(normId, altJid, ch.name || ch.subject || ch.displayName);
  const canonicalId = !isGroup && info.pnJid ? info.pnJid : normId;

  let conv = findConversationForPeer(normId, altJid);
  const rawChatTitle = ch.subject || ch.name || ch.displayName || '';

  if (!conv) {
    conv = {
      id: canonicalId,
      pnJid: info.pnJid,
      lidJid: info.lidJid,
      name: isGroup ? rawChatTitle || 'WhatsApp Group' : info.displayName,
      pushName: !isGroup && rawChatTitle ? rawChatTitle : undefined,
      phoneNumber: isGroup ? undefined : info.phoneNumber,
      isGroup,
      avatarUrl: '',
      unreadCount: typeof ch.unreadCount === 'number' && ch.unreadCount > 0 ? ch.unreadCount : 0,
      createdAt: ch.conversationTimestamp ? Number(ch.conversationTimestamp) * 1000 : Date.now(),
      syncSource: 'live_multidevice',
      isHistoryComplete: false,
      aiAutoReplyEnabled: Boolean(store.aiConfig.autoReplyToAllChats && !isGroup),
      onlineStatus: 'offline',
    };
    store.conversations.push(conv);
  } else {
    conv.pnJid = info.pnJid || conv.pnJid;
    conv.lidJid = info.lidJid || conv.lidJid;
    if (!isGroup && info.phoneNumber) {
      conv.phoneNumber = info.phoneNumber;
    }
    if (isGroup && rawChatTitle) {
      conv.name = rawChatTitle;
    } else if (!isGroup && info.displayName && (isRawNumericOrLidName(conv.name, extractUserPart(conv.lidJid), extractDigits(conv.pnJid)) || conv.name === 'WhatsApp Contact')) {
      conv.name = info.displayName;
    }
    if (typeof ch.unreadCount === 'number' && ch.unreadCount >= 0) {
      conv.unreadCount = ch.unreadCount;
    }
  }

  return conv;
}

async function startWhatsAppSocket(forceFreshAuth = false) {
  if (runtime.isSocketStarting) return;
  runtime.isSocketStarting = true;
  runtime.nextSocketAttemptAt = 0;
  runtime.isSocketReadyForPairing = false;
  if (!store.account.isConnected) {
    store.account.connectionState = 'connecting';
    store.syncProgress.error = null;
    saveStore(store);
    notifyQRSubscribers();
  }

  if (runtime.reconnectTimer) {
    clearTimeout(runtime.reconnectTimer);
    runtime.reconnectTimer = null;
  }

  try {
    if (runtime.waSocket) {
      try {
        runtime.waSocket.ev?.removeAllListeners?.();
        runtime.waSocket.end(undefined);
      } catch {}
      runtime.waSocket = null;
    }

    if (forceFreshAuth) {
      await resetAuthDirectory();
      runtime.currentRawQR = null;
      runtime.currentQRDataUrl = null;
      runtime.currentPairingCode = null;
    }

    const logger = pino({ level: 'silent' });
    const { state, saveCreds } = await useMultiFileAuthState(runtime.authDir);
    hydrateLidMappingsFromAuthDir();

    let version: [number, number, number] = [2, 3000, 1020608496];
    let versionFetchTimeout: ReturnType<typeof setTimeout> | null = null;
    try {
      const latest = await Promise.race([
        fetchLatestBaileysVersion(),
        new Promise<never>((_resolve, reject) => {
          versionFetchTimeout = setTimeout(
            () => reject(new Error('Timed out fetching the latest WhatsApp Web version.')),
            10000
          );
        }),
      ]);
      if (latest?.version) {
        version = latest.version;
      }
    } catch (error) {
      console.error('Could not fetch the latest WhatsApp Web version; using the configured fallback:', error);
    } finally {
      if (versionFetchTimeout) clearTimeout(versionFetchTimeout);
    }

    const sock = makeWASocket({
      version,
      logger,
      auth: state,
      printQRInTerminal: false,
      browser: Browsers.ubuntu('Chrome'),
      syncFullHistory: true,
      generateHighQualityLinkPreview: true,
      connectTimeoutMs: 60000,
      keepAliveIntervalMs: 25000,
    });

    runtime.waSocket = sock;

    sock.ev.on('creds.update', () => {
      saveCreds();
      hydrateLidMappingsFromAuthDir();
    });

    sock.ev.on('connection.update', async (update: any) => {
      if (sock !== runtime.waSocket) return;
      const { connection, lastDisconnect, qr, isNewLogin } = update;

      if (isNewLogin) {
        runtime.lastPairingActivityAt = Date.now();
        schedulePairingHandshakeRecovery();
        runtime.currentRawQR = null;
        runtime.currentQRDataUrl = null;
        runtime.currentPairingCode = null;
        store.account.connectionState = 'reconnecting';
        store.syncProgress.currentPhase = 'QR scanned. Completing encrypted WhatsApp handshake...';
        saveStore(store);
      }

      if (qr) {
        clearPairingHandshakeTimer();
        runtime.currentRawQR = qr;
        try {
          runtime.currentQRDataUrl = await QRCode.toDataURL(qr, {
            errorCorrectionLevel: 'M',
            margin: 2,
            width: 320,
            color: { dark: '#0f172a', light: '#ffffff' },
          });
        } catch (e) {
          console.error('Failed to encode QR image:', e);
        }
        notifySocketReady();
        store.account.connectionState = 'connecting';
        store.syncProgress.currentPhase = 'QR ready. Scan with WhatsApp on your phone.';
        saveStore(store);
      }

      if (connection === 'open') {
        clearPairingHandshakeTimer();
        runtime.lastPairingActivityAt = 0;
        runtime.currentRawQR = null;
        runtime.currentQRDataUrl = null;
        runtime.currentPairingCode = null;
        runtime.isSocketReadyForPairing = true;

        const meObj: any = sock?.user || state.creds.me || {};
        const rawUserId = normalizeJid(meObj.id || '');
        const rawLid = normalizeJid(meObj.lid || '');
        if (rawLid && rawUserId) {
          registerLidPnMapping(rawLid, rawUserId);
        }

        const formattedPhone = formatPhoneDisplay(meObj.phoneNumber || rawUserId);
        const name =
          runtime.pendingDisplayName ||
          meObj.name ||
          meObj.notify ||
          state.creds.me?.name ||
          formattedPhone ||
          'WhatsApp Account';
        runtime.pendingDisplayName = null;

        store.account.isConnected = true;
        store.account.connectionState = 'connected';
        store.account.id = rawUserId;
        store.account.lidJid = rawLid || undefined;
        store.account.phoneNumber = formattedPhone;
        store.account.displayName = name;
        store.account.deviceInfo = formattedPhone ? `WhatsApp Linked · ${formattedPhone}` : 'WhatsApp Linked';
        markTenantConnectionEstablished(runtime.ownerId);
        store.account.lastSyncTimestamp = Date.now();

        store.syncProgress.progressPercent = 100;
        store.syncProgress.currentPhase = 'Connected & synchronized with WhatsApp';
        store.syncProgress.lastSuccessTimestamp = Date.now();

        saveStore(store, true);

        // Immediately queue connected account DP & top conversations for number/avatar enrichment
        const topJids = store.conversations.slice(0, 40).map((c) => c.id);
        enqueueEnrichment(['me', ...topJids]);
      }

      if (connection === 'close') {
        runtime.isSocketReadyForPairing = false;
        const statusCode = (lastDisconnect?.error as any)?.output?.statusCode;
        const isLoggedOut =
          statusCode === DisconnectReason.loggedOut || statusCode === 401 || statusCode === 403;
        const isRestartRequired = statusCode === DisconnectReason.restartRequired || statusCode === 515;

        store.account.isConnected = false;
        const disconnectMessage =
          lastDisconnect?.error instanceof Error ? lastDisconnect.error.message : '';
        console.error('WhatsApp connection closed:', {
          statusCode: statusCode ?? null,
          message: disconnectMessage || 'No disconnect message provided',
        });
        store.syncProgress.error = statusCode
          ? `WhatsApp connection closed with status ${statusCode}.`
          : 'WhatsApp connection closed; attempting to reconnect.';

        if (isLoggedOut) {
          clearPairingHandshakeTimer();
          runtime.lastPairingActivityAt = 0;
          runtime.currentRawQR = null;
          runtime.currentQRDataUrl = null;
          runtime.currentPairingCode = null;
          store.account.connectionState = 'disconnected';
          await resetAuthDirectory();
          saveStore(store, true);
          runtime.reconnectTimer = setTimeout(() => {
            startWhatsAppSocket(false);
          }, 800);
        } else {
          if (isRestartRequired) {
            runtime.lastPairingActivityAt = Date.now();
            schedulePairingHandshakeRecovery();
          }
          store.account.connectionState = 'reconnecting';
          runtime.currentRawQR = null;
          runtime.currentQRDataUrl = null;
          saveStore(store);
          const delayMs = isRestartRequired ? 250 : 1500;
          runtime.reconnectTimer = setTimeout(() => {
            startWhatsAppSocket(false);
          }, delayMs);
        }
      }
      notifyQRSubscribers();
    });

    // Live LID <-> Phone Number Mapping updates from Baileys v7
    sock.ev.on('lid-mapping.update', (mapping: any) => {
      const list = Array.isArray(mapping) ? mapping : [mapping];
      let updated = false;
      for (const item of list) {
        if (item?.lid && item?.pn) {
          if (registerLidPnMapping(item.lid, item.pn)) {
            updated = true;
          }
        }
      }
      if (updated) saveStore(store);
    });

    // Contacts Upsert & Update (names, phone numbers, and profile picture change notifications)
    sock.ev.on('contacts.upsert', (contacts: any[]) => {
      if (!Array.isArray(contacts)) return;
      const toEnrich: string[] = [];
      for (const c of contacts) {
        ingestContactRecord(c);
        if (c?.id) toEnrich.push(c.id);
      }
      saveStore(store);
      if (toEnrich.length > 0) enqueueEnrichment(toEnrich.slice(0, 30));
    });

    sock.ev.on('contacts.update', (updates: any[]) => {
      if (!Array.isArray(updates)) return;
      for (const u of updates) {
        if (!u?.id) continue;
        ingestContactRecord(u);
        if (u.imgUrl === 'changed' || (typeof u.imgUrl === 'string' && u.imgUrl.startsWith('http'))) {
          fetchAndCacheAvatarBuffer(u.id, true).catch(() => {});
        }
      }
      saveStore(store);
    });

    // Chats Upsert & Update
    sock.ev.on('chats.upsert', (chats: any[]) => {
      if (!Array.isArray(chats)) return;
      const toEnrich: string[] = [];
      for (const ch of chats) {
        const conv = upsertConversationFromChat(ch);
        if (conv) toEnrich.push(conv.id);
      }
      saveStore(store);
      if (toEnrich.length > 0) enqueueEnrichment(toEnrich.slice(0, 35));
    });

    sock.ev.on('chats.update', (updates: any[]) => {
      if (!Array.isArray(updates)) return;
      for (const u of updates) {
        upsertConversationFromChat(u);
      }
      saveStore(store);
    });

    // Groups Metadata Updates
    sock.ev.on('groups.upsert', (groups: any[]) => {
      if (!Array.isArray(groups)) return;
      for (const g of groups) {
        if (!g?.id) continue;
        const conv = upsertConversationFromChat({ id: g.id, subject: g.subject });
        if (conv && Array.isArray(g.participants)) {
          for (const p of g.participants) {
            if (p.lid && p.phoneNumber) registerLidPnMapping(p.lid, p.phoneNumber);
          }
          conv.participants = g.participants.map((p: any) => {
            const info = resolveDisplayInfo(p.id, p.phoneNumber || p.lid, p.notify || p.name);
            return {
              id: normalizeJid(p.id),
              name: info.displayName,
              phoneNumber: info.phoneNumber || '',
              avatarUrl: '',
              isAdmin: Boolean(p.admin),
            };
          });
        }
      }
      saveStore(store);
    });

    sock.ev.on('groups.update', (updates: any[]) => {
      if (!Array.isArray(updates)) return;
      for (const g of updates) {
        if (!g?.id) continue;
        const conv = findConversationForPeer(g.id);
        if (conv && g.subject) {
          conv.name = g.subject;
        }
      }
      saveStore(store);
    });

    // Live Presence Updates (online / typing...)
    sock.ev.on('presence.update', (presencePayload: any) => {
      if (!presencePayload?.id || !presencePayload?.presences) return;
      const conv = findConversationForPeer(presencePayload.id);
      if (!conv || conv.isGroup) return;
      const entries = Object.values(presencePayload.presences) as any[];
      const p = entries[0]?.lastKnownPresence;
      if (p === 'composing' || p === 'recording') {
        conv.onlineStatus = 'typing...';
      } else if (p === 'available') {
        conv.onlineStatus = 'online';
      } else {
        conv.onlineStatus = 'offline';
      }
    });

    // Initial Multi-Device History Synchronization
    sock.ev.on('messaging-history.set', (payload: any) => {
      const { chats, contacts, messages, lidPnMappings } = payload;
      let addedMsgs = 0;
      let dedupMsgs = 0;

      // 0. Ingest explicit LID <-> PN mappings first so every contact/chat/message below gets its real phone number
      if (Array.isArray(lidPnMappings)) {
        for (const pair of lidPnMappings) {
          if (pair?.lid && pair?.pn) {
            registerLidPnMapping(pair.lid, pair.pn);
          }
        }
      }

      // 1. Ingest Contacts
      if (Array.isArray(contacts)) {
        for (const c of contacts) {
          ingestContactRecord(c);
        }
      }

      // 2. Ingest Chats
      if (Array.isArray(chats)) {
        for (const ch of chats) {
          upsertConversationFromChat(ch);
        }
      }

      // 3. Ingest Messages
      if (Array.isArray(messages)) {
        for (const m of messages) {
          const rawChatJid = m.key?.remoteJid;
          const rawAltChatJid = (m.key as any)?.remoteJidAlt;
          if (!rawChatJid || rawChatJid === 'status@broadcast' || rawChatJid.endsWith('@newsletter')) continue;

          if (!isGroupJid(rawChatJid) && rawAltChatJid) {
            registerLidPnMapping(rawChatJid, rawAltChatJid);
          }
          if (m.key?.participant && (m.key as any)?.participantAlt) {
            registerLidPnMapping(m.key.participant, (m.key as any).participantAlt);
          }

          const { content, messageType } = extractMessageContent(m);
          if (!content) continue;

          const isFromMe = Boolean(m.key?.fromMe);
          const timestamp = m.messageTimestamp ? Number(m.messageTimestamp) * 1000 : Date.now();
          const isGroup = isGroupJid(rawChatJid);

          let conv = findConversationForPeer(rawChatJid, rawAltChatJid);
          if (!conv) {
            conv = upsertConversationFromChat({
              id: rawChatJid,
              pnJid: isPnJid(rawAltChatJid) ? rawAltChatJid : undefined,
              lidJid: isLidJid(rawAltChatJid) ? rawAltChatJid : undefined,
              name: !isGroup && !isFromMe ? m.pushName : undefined,
              conversationTimestamp: Math.floor(timestamp / 1000),
            });
          }
          if (!conv) continue;

          const senderJid = isGroup
            ? normalizeJid(m.key?.participant || '')
            : normalizeJid(rawChatJid);
          const senderAltJid = isGroup
            ? normalizeJid((m.key as any)?.participantAlt || '')
            : normalizeJid(rawAltChatJid || '');

          const senderInfo = isFromMe
            ? { displayName: 'You', phoneNumber: store.account.phoneNumber || undefined }
            : resolveDisplayInfo(senderJid, senderAltJid, m.pushName || undefined);

          if (!isGroup && !isFromMe && m.pushName) {
            conv.pushName = m.pushName;
            if (isRawNumericOrLidName(conv.name, extractUserPart(conv.lidJid), extractDigits(conv.pnJid)) || conv.name === 'WhatsApp Contact') {
              conv.name = senderInfo.displayName;
            }
          }

          const targetChatId = conv.id;
          const dedupHash = generateDedupHash(targetChatId, senderInfo.displayName, timestamp, content);

          if (!store.messages[targetChatId]) {
            store.messages[targetChatId] = [];
          }

          const alreadyExists = store.messages[targetChatId].some(
            (msg: any) => msg.id === m.key?.id || msg.dedupHash === dedupHash
          );

          if (alreadyExists) {
            dedupMsgs++;
          } else {
            store.messages[targetChatId].push({
              id: m.key?.id || `msg_${timestamp}_${Math.random().toString(36).slice(2, 6)}`,
              chatId: targetChatId,
              senderId: isFromMe ? 'me' : senderJid || targetChatId,
              senderName: senderInfo.displayName,
              senderPhone: senderInfo.phoneNumber,
              isFromMe,
              content,
              timestamp,
              messageType,
              source: 'live_sync',
              status: isFromMe ? 'delivered' : 'read',
              dedupHash,
            });
            addedMsgs++;
          }
        }
      }

      // Sort messages & sort conversations by latest activity
      for (const conv of store.conversations) {
        const msgs = store.messages[conv.id];
        if (msgs && msgs.length > 0) {
          msgs.sort((a: any, b: any) => a.timestamp - b.timestamp);
          const last = msgs[msgs.length - 1];
          conv.lastMessage = {
            content: last.content,
            timestamp: last.timestamp,
            senderName: last.senderName,
            isFromMe: last.isFromMe,
            status: last.status,
          };
          conv.oldestMessageTimestamp = msgs[0].timestamp;
        }
      }

      store.conversations.sort(
        (a, b) => (b.lastMessage?.timestamp || b.createdAt || 0) - (a.lastMessage?.timestamp || a.createdAt || 0)
      );

      store.account.totalMessagesCount += addedMsgs;
      store.account.deduplicatedCount += dedupMsgs;
      saveStore(store, true);

      // Enrich phone numbers & profile avatars for top conversations
      enqueueEnrichment(['me', ...store.conversations.slice(0, 45).map((c) => c.id)]);
    });

    // Real-Time Incoming & Outgoing Messages
    sock.ev.on('messages.upsert', async (upsert: any) => {
      if (!Array.isArray(upsert.messages)) return;
      const isLiveIncoming = upsert.type === 'notify';

      for (const m of upsert.messages) {
        const rawChatJid = m.key?.remoteJid;
        const rawAltChatJid = (m.key as any)?.remoteJidAlt;
        if (!rawChatJid || rawChatJid === 'status@broadcast' || rawChatJid.endsWith('@newsletter')) continue;

        const isGroup = isGroupJid(rawChatJid);
        if (!isGroup && rawAltChatJid) {
          registerLidPnMapping(rawChatJid, rawAltChatJid);
        }
        if (m.key?.participant && (m.key as any)?.participantAlt) {
          registerLidPnMapping(m.key.participant, (m.key as any).participantAlt);
        }

        const { content, messageType } = extractMessageContent(m);
        if (!content) continue;

        const isFromMe = Boolean(m.key?.fromMe);
        const timestamp = m.messageTimestamp ? Number(m.messageTimestamp) * 1000 : Date.now();

        let conv = findConversationForPeer(rawChatJid, rawAltChatJid);
        if (!conv) {
          conv = upsertConversationFromChat({
            id: rawChatJid,
            pnJid: isPnJid(rawAltChatJid) ? rawAltChatJid : undefined,
            lidJid: isLidJid(rawAltChatJid) ? rawAltChatJid : undefined,
            name: !isGroup && !isFromMe ? m.pushName : undefined,
            conversationTimestamp: Math.floor(timestamp / 1000),
          });
        }
        if (!conv) continue;

        const senderJid = isGroup
          ? normalizeJid(m.key?.participant || '')
          : normalizeJid(rawChatJid);
        const senderAltJid = isGroup
          ? normalizeJid((m.key as any)?.participantAlt || '')
          : normalizeJid(rawAltChatJid || '');

        const senderInfo = isFromMe
          ? { displayName: 'You', phoneNumber: store.account.phoneNumber || undefined }
          : resolveDisplayInfo(senderJid, senderAltJid, m.pushName || undefined);

        if (!isGroup && !isFromMe) {
          if (m.pushName) conv.pushName = m.pushName;
          if (senderInfo.phoneNumber) conv.phoneNumber = senderInfo.phoneNumber;
          if (
            isRawNumericOrLidName(conv.name, extractUserPart(conv.lidJid), extractDigits(conv.pnJid)) ||
            conv.name === 'WhatsApp Contact'
          ) {
            conv.name = senderInfo.displayName;
          }
        }

        const targetChatId = conv.id;
        const dedupHash = generateDedupHash(targetChatId, senderInfo.displayName, timestamp, content);

        if (!store.messages[targetChatId]) {
          store.messages[targetChatId] = [];
        }

        const exists = store.messages[targetChatId].some(
          (msg: any) => msg.id === m.key?.id || msg.dedupHash === dedupHash
        );
        if (exists) continue;

        const newMsg = {
          id: m.key?.id || `msg_${timestamp}_${Math.random().toString(36).slice(2, 6)}`,
          chatId: targetChatId,
          senderId: isFromMe ? 'me' : senderJid || targetChatId,
          senderName: senderInfo.displayName,
          senderPhone: senderInfo.phoneNumber,
          isFromMe,
          content,
          timestamp,
          messageType,
          source: 'live_sync' as const,
          status: isFromMe ? 'delivered' : 'read',
          dedupHash,
        };

        store.messages[targetChatId].push(newMsg);
        store.account.totalMessagesCount += 1;

        if (!isFromMe) conv.unreadCount = (conv.unreadCount || 0) + 1;
        store.conversations = [conv, ...store.conversations.filter((c) => c.id !== conv.id)];

        conv.lastMessage = {
          content,
          timestamp,
          senderName: senderInfo.displayName,
          isFromMe,
          status: 'delivered',
        };

        // Ensure phone number & profile picture are resolved for this active chat
        enqueueEnrichment([normalizeJid(rawChatJid), conv.id]);

        // Keyword & Fallback Auto-Reply Check
        const isRecentMessage = Date.now() - timestamp < 2 * 60 * 1000;
        const shouldChatAutoReply = store.aiConfig.autoReplyToAllChats || conv.aiAutoReplyEnabled;
        const isGroupAllowed = !conv.isGroup || store.aiConfig.autoReplyToGroups;

        if (
          isLiveIncoming &&
          isRecentMessage &&
          !isFromMe &&
          messageType !== 'system' &&
          store.aiConfig.enabled &&
          shouldChatAutoReply &&
          isGroupAllowed
        ) {
          const replyTargetJid = normalizeJid(rawChatJid);
          handleKeywordOrFallbackAutoReply(
            conv,
            replyTargetJid,
            senderInfo.displayName,
            content
          );
        }
      }

      saveStore(store);
    });
  } catch (err) {
    console.error('Failed to initialize Baileys socket:', err);
    store.account.connectionState = 'disconnected';
    store.syncProgress.error = err instanceof Error ? err.message : String(err);
    runtime.lastPairingActivityAt = 0;
    runtime.nextSocketAttemptAt = Date.now() + 10000;
    saveStore(store);
    notifyQRSubscribers();
  } finally {
    runtime.isSocketStarting = false;
  }
}

// --- PURE KEYWORD & FALLBACK AUTO-REPLY ENGINE ---

function normalizeKeywordText(input: string): string {
  return String(input || '')
    .toLowerCase()
    .replace(/[^\p{L}\p{N}\s]/gu, ' ')
    .replace(/\s+/g, ' ')
    .trim();
}

function personalizeReplyText(template: string, senderName: string): string {
  const cleanSender = senderName && senderName !== 'WhatsApp Contact' ? senderName : 'there';
  return template.replace(/\{name\}|\{customer\}/gi, cleanSender);
}

function evaluateKeywordAndFallback(
  incomingMessage: string,
  config: AutoReplyConfig,
  senderName: string,
  chatId?: string,
  enforceCooldown = false
): {
  shouldReply: boolean;
  replyText: string | null;
  matchType: 'keyword' | 'fallback' | 'cooldown_skipped' | 'none';
  matchedKeyword: string | null;
  ruleId: string | null;
} {
  const rawLower = String(incomingMessage || '').trim().toLowerCase();
  const normMsg = normalizeKeywordText(incomingMessage);
  const msgWords = normMsg ? normMsg.split(' ') : [];

  if (rawLower) {
    const activeRules = Array.isArray(config.keywordRules)
      ? config.keywordRules.filter((r) => r && r.enabled && Array.isArray(r.keywords) && r.reply?.trim())
      : [];

    for (const rule of activeRules) {
      const mode: KeywordMatchMode = rule.matchMode || 'keyword';
      for (const rawKw of rule.keywords) {
        const kwTrimmed = String(rawKw || '').trim();
        if (!kwTrimmed) continue;
        const kwLower = kwTrimmed.toLowerCase();
        const normKw = normalizeKeywordText(kwTrimmed);

        let isMatch = false;

        if (mode === 'exact') {
          isMatch = rawLower === kwLower || (Boolean(normKw) && normMsg === normKw);
        } else if (mode === 'contains') {
          isMatch = rawLower.includes(kwLower) || (Boolean(normKw) && normMsg.includes(normKw));
        } else {
          // Default 'keyword' mode: whole word or exact phrase boundary match
          if (normKw) {
            const kwParts = normKw.split(' ');
            if (kwParts.length === 1) {
              isMatch = msgWords.includes(normKw);
            } else {
              isMatch = ` ${normMsg} `.includes(` ${normKw} `);
            }
          } else {
            isMatch = rawLower === kwLower;
          }
        }

        if (isMatch) {
          return {
            shouldReply: true,
            replyText: personalizeReplyText(rule.reply.trim(), senderName),
            matchType: 'keyword',
            matchedKeyword: kwTrimmed,
            ruleId: rule.id,
          };
        }
      }
    }
  }

  // Fallback check when no keyword matched
  if (config.fallbackEnabled && config.fallbackMessage?.trim()) {
    const cooldownMins = Number(config.fallbackCooldownMinutes) || 0;
    if (enforceCooldown && chatId && cooldownMins > 0) {
      const lastSent = runtime.lastFallbackSentMap.get(chatId) || 0;
      if (Date.now() - lastSent < cooldownMins * 60 * 1000) {
        return {
          shouldReply: false,
          replyText: null,
          matchType: 'cooldown_skipped',
          matchedKeyword: null,
          ruleId: null,
        };
      }
    }

    if (enforceCooldown && chatId) {
      runtime.lastFallbackSentMap.set(chatId, Date.now());
    }

    return {
      shouldReply: true,
      replyText: personalizeReplyText(config.fallbackMessage.trim(), senderName),
      matchType: 'fallback',
      matchedKeyword: null,
      ruleId: null,
    };
  }

  return {
    shouldReply: false,
    replyText: null,
    matchType: 'none',
    matchedKeyword: null,
    ruleId: null,
  };
}

async function handleKeywordOrFallbackAutoReply(
  conv: any,
  sendToJid: string,
  senderName: string,
  incomingContent: string
) {
  const lockKey = conv.id;
  if (runtime.activeAutoReplyChats.has(lockKey)) return;
  runtime.activeAutoReplyChats.add(lockKey);

  try {
    const decision = evaluateKeywordAndFallback(
      incomingContent,
      store.aiConfig,
      senderName,
      conv.id,
      true
    );

    if (!decision.shouldReply || !decision.replyText) {
      return;
    }

    const delayMs = Math.max(300, (store.aiConfig.typingDelaySeconds ?? 1) * 1000);
    if (runtime.waSocket && store.account.isConnected) {
      try {
        await runtime.waSocket.sendPresenceUpdate('composing', sendToJid);
      } catch {}
    }

    await new Promise((resolve) => setTimeout(resolve, delayMs));

    if (runtime.waSocket && store.account.isConnected) {
      await runtime.waSocket.sendMessage(sendToJid, { text: decision.replyText });
      try {
        await runtime.waSocket.sendPresenceUpdate('paused', sendToJid);
      } catch {}
    }

    const replyTime = Date.now();
    const isFallback = decision.matchType === 'fallback';
    const sourceTag = isFallback ? ('fallback_auto_reply' as const) : ('keyword_auto_reply' as const);

    const autoReplyMessage = {
      id: `msg_auto_${replyTime}_${Math.random().toString(36).slice(2, 6)}`,
      chatId: conv.id,
      senderId: 'me',
      senderName: 'You',
      isFromMe: true,
      content: decision.replyText,
      timestamp: replyTime,
      messageType: 'text' as const,
      source: sourceTag,
      status: 'delivered' as const,
      isAutoReply: true,
      matchedKeyword: decision.matchedKeyword,
      isFallbackReply: isFallback,
      dedupHash: generateDedupHash(conv.id, 'You', replyTime, decision.replyText),
    };

    if (!store.messages[conv.id]) {
      store.messages[conv.id] = [];
    }
    store.messages[conv.id].push(autoReplyMessage);

    conv.lastMessage = {
      content: decision.replyText,
      timestamp: replyTime,
      senderName: 'You',
      isFromMe: true,
      status: 'delivered',
    };
    conv.unreadCount = 0;
    store.account.totalMessagesCount += 1;
    store.aiConfig.lastReplyGeneratedAt = replyTime;

    saveStore(store);
  } catch (err) {
    console.error('Error sending keyword/fallback auto-reply:', err);
  } finally {
    runtime.activeAutoReplyChats.delete(lockKey);
  }
}

// Start WhatsApp Socket immediately
startWhatsAppSocket();
for (const ownerId of new Set(apiTokens.map((token) => token.ownerId))) {
  const session = getOrCreateSessionRuntime(ownerId);
  sessionContext.run(session, () => startWhatsAppSocket());
}

// --- REST API ENDPOINTS ---

app.get('/api/v1/api-tokens', requireApiToken, (_req, res) => {
  res.json({
    tokens: apiTokens
      .filter((record) => record.ownerId === runtime.ownerId)
      .map(({ id, name, ownerId, createdAt, lastUsedAt }) => ({ id, name, ownerId, createdAt, lastUsedAt })),
  });
});

app.post('/api/v1/api-tokens', requireApiToken, (req, res) => {
  if (runtime.ownerId === 'local') {
    return res.status(403).json({ error: 'Local sessions cannot create tenant API tokens.' });
  }

  const name = typeof req.body?.name === 'string' ? req.body.name.trim() : '';
  if (!name || name.length > 80) {
    return res.status(400).json({ error: 'Token name must be between 1 and 80 characters.' });
  }

  let token: string;
  let tokenHash: string;
  do {
    token = randomBytes(48).toString('base64url');
    tokenHash = createHash('sha256').update(token).digest('hex');
  } while (apiTokens.some((record) => record.hash === tokenHash));

  const connectionEstablished =
    store.account.isConnected ||
    Boolean(store.account.id || store.account.phoneNumber || store.syncProgress.lastSuccessTimestamp) ||
    apiTokens.some(
      (record) => record.ownerId === runtime.ownerId && record.connectionEstablished === true
    );
  const record: ApiTokenRecord = {
    id: randomUUID(),
    name,
    hash: tokenHash,
    ownerId: runtime.ownerId,
    createdAt: Date.now(),
    lastUsedAt: null,
    connectionEstablished,
  };
  apiTokens.unshift(record);

  try {
    saveApiTokens();
  } catch (error) {
    apiTokens.shift();
    console.error('Could not save newly created tenant API token:', error);
    return res.status(500).json({ error: 'Could not save API token. Check the server data directory.' });
  }

  res.status(201).json({
    token,
    tokenInfo: {
      id: record.id,
      name: record.name,
      ownerId: record.ownerId,
      createdAt: record.createdAt,
      lastUsedAt: record.lastUsedAt,
    },
  });
});

app.get('/api/api-tokens', requireLocalRequest, (_req, res) => {
  res.json({
    tokens: apiTokens.map(({ id, name, ownerId, createdAt, lastUsedAt }) => ({ id, name, ownerId, createdAt, lastUsedAt })),
  });
});

app.post('/api/api-tokens', requireLocalRequest, (req, res) => {
  const name = typeof req.body?.name === 'string' ? req.body.name.trim() : '';
  if (!name || name.length > 80) {
    return res.status(400).json({ error: 'Token name must be between 1 and 80 characters.' });
  }

  const requestedOwnerId = typeof req.body?.ownerId === 'string' ? req.body.ownerId.trim() : '';
  const token = typeof req.body?.token === 'string' ? req.body.token : '';
  const credentials = validateNewTenantCredentials(requestedOwnerId, token);
  if ('error' in credentials) {
    return res.status(credentials.status).json({ error: credentials.error });
  }

  const record: ApiTokenRecord = {
    id: randomUUID(),
    name,
    hash: credentials.tokenHash,
    ownerId: requestedOwnerId,
    createdAt: Date.now(),
    lastUsedAt: null,
    connectionEstablished: false,
  };
  apiTokens.unshift(record);

  try {
    saveApiTokens();
  } catch (error) {
    apiTokens.shift();
    console.error('Could not save newly created API token:', error);
    return res.status(500).json({ error: 'Could not save API token. Check the server data directory.' });
  }

  const session = getOrCreateSessionRuntime(record.ownerId);
  sessionContext.run(session, () => startWhatsAppSocket());

  res.status(201).json({
    token,
    tokenInfo: { id: record.id, name: record.name, ownerId: record.ownerId, createdAt: record.createdAt, lastUsedAt: record.lastUsedAt },
  });
});

app.post(['/api/tenant/register', '/api/v1/tenant/register'], (req, res) => {
  const tenantId = typeof req.body?.tenantId === 'string' ? req.body.tenantId.trim() : '';
  const token = typeof req.body?.apiToken === 'string' ? req.body.apiToken : '';
  const credentials = validateNewTenantCredentials(tenantId, token);
  if ('error' in credentials) {
    return res.status(credentials.status).json({ error: credentials.error });
  }
  if (!canRegisterTenant()) {
    return res.status(429).json({ error: 'Tenant registration is temporarily limited. Try again later.' });
  }

  const requestedName = typeof req.body?.name === 'string' ? req.body.name.trim() : '';
  if (requestedName.length > 80) {
    return res.status(400).json({ error: 'Tenant name must be 80 characters or fewer.' });
  }

  const record: ApiTokenRecord = {
    id: randomUUID(),
    name: requestedName || tenantId,
    hash: credentials.tokenHash,
    ownerId: tenantId,
    createdAt: Date.now(),
    lastUsedAt: null,
    connectionEstablished: false,
  };
  apiTokens.unshift(record);

  try {
    saveApiTokens();
  } catch (error) {
    apiTokens.shift();
    console.error('Could not save self-registered tenant credentials:', error);
    return res.status(500).json({ error: 'Could not save tenant credentials. Please try again later.' });
  }

  res.status(201).json({
    token,
    tokenInfo: {
      id: record.id,
      name: record.name,
      ownerId: record.ownerId,
      createdAt: record.createdAt,
      lastUsedAt: record.lastUsedAt,
    },
  });
});

function revokeApiTokenAtIndex(tokenIndex: number): boolean {
  const [revokedToken] = apiTokens.splice(tokenIndex, 1);
  try {
    saveApiTokens();
  } catch (error) {
    apiTokens.splice(tokenIndex, 0, revokedToken);
    console.error('Could not revoke API token:', error);
    return false;
  }

  if (revokedToken.ownerId !== 'local' && !apiTokens.some((record) => record.ownerId === revokedToken.ownerId)) {
    const session = sessionRuntimes.get(revokedToken.ownerId);
    if (session) {
      sessionContext.run(session, () => {
        if (runtime.reconnectTimer) clearTimeout(runtime.reconnectTimer);
        runtime.reconnectTimer = null;
        if (runtime.waSocket) {
          runtime.waSocket.ev?.removeAllListeners?.();
          runtime.waSocket.end(new Error('API token revoked'));
          runtime.waSocket = null;
        }
        runtime.currentRawQR = null;
        runtime.currentQRDataUrl = null;
        runtime.currentPairingCode = null;
        runtime.isSocketReadyForPairing = false;
        store.account.isConnected = false;
        store.account.connectionState = 'disconnected';
        saveStore(store, true);
      });
    }
  }
  return true;
}

app.delete('/api/v1/api-tokens/:id', requireApiToken, (req, res) => {
  const tokenIndex = apiTokens.findIndex(
    (record) => record.id === req.params.id && record.ownerId === runtime.ownerId
  );
  if (tokenIndex === -1) return res.status(404).json({ error: 'API token not found.' });
  if (!revokeApiTokenAtIndex(tokenIndex)) {
    return res.status(500).json({ error: 'Could not revoke API token. Check the server data directory.' });
  }
  res.json({ success: true });
});

app.delete('/api/api-tokens/:id', requireLocalRequest, (req, res) => {
  const tokenIndex = apiTokens.findIndex((record) => record.id === req.params.id);
  if (tokenIndex === -1) return res.status(404).json({ error: 'API token not found.' });
  if (!revokeApiTokenAtIndex(tokenIndex)) {
    return res.status(500).json({ error: 'Could not revoke API token. Check the server data directory.' });
  }
  res.json({ success: true });
});

app.post('/api/v1/messages/send', requireApiToken, async (req, res) => {
  const body = req.body || {};
  const messageType = String(body.messageType || body.type || 'text').toLowerCase();
  const supportedTypes = ['text', 'image', 'audio', 'video', 'document', 'location', 'contact'];
  if (!supportedTypes.includes(messageType)) {
    return res.status(400).json({ error: `messageType must be one of: ${supportedTypes.join(', ')}.` });
  }

  const recipient = String(body.to || body.chatId || '').trim();
  if (!recipient) return res.status(400).json({ error: 'The "to" recipient is required.' });

  const phoneDigits = recipient.replace(/\D/g, '');
  const chatId =
    !recipient.includes('@') && phoneDigits.length >= 7 && phoneDigits.length <= 15
      ? `${phoneDigits}@s.whatsapp.net`
      : recipient;
  const content = typeof body.content === 'string' ? body.content : typeof body.text === 'string' ? body.text : '';
  let attachment = body.attachment || body.media;
  if (typeof attachment === 'string') {
    attachment = { type: messageType, dataBase64: attachment };
  } else if (attachment && typeof attachment === 'object') {
    attachment = { ...attachment, type: attachment.type || messageType };
  }

  if (['image', 'audio', 'video', 'document'].includes(messageType) && !attachment) {
    return res.status(400).json({ error: `${messageType} messages require a base64 attachment in "attachment" or "media".` });
  }

  return sendMessageToChat({ body: { ...body, chatId, content, messageType, attachment } }, res, true);
});

app.use('/api', (req, res, next) => {
  if (isVersionedApiRequest(req)) {
    return next();
  }
  return requireLocalRequest(req, res, next);
});

app.post('/api/v1/auth/cleanup-pending', requireApiToken, async (_req, res) => {
  if (runtime.ownerId === 'local') {
    return res.status(403).json({ error: 'Local sessions cannot be cleared by this endpoint.' });
  }

  const tenantTokens = apiTokens.filter((record) => record.ownerId === runtime.ownerId);
  if (tenantTokens.length === 0) {
    return res.json({ deleted: false });
  }

  const hasConnectionHistory = () =>
    Boolean(
      store.account.isConnected ||
        store.account.id ||
        store.account.phoneNumber ||
        store.account.lastSyncTimestamp ||
        store.account.totalMessagesCount ||
        store.syncProgress.lastSuccessTimestamp ||
        store.conversations.length ||
        store.contacts.length ||
        Object.keys(store.messages).length
    );

  if (hasConnectionHistory()) {
    markTenantConnectionEstablished(runtime.ownerId);
    return res.json({ deleted: false });
  }

  const hasNewPendingRegistration = tenantTokens.some((record) => record.connectionEstablished === false);
  const hasRecentLegacyPendingRegistration = tenantTokens.some(
    (record) =>
      record.connectionEstablished === undefined &&
      Date.now() - record.createdAt < 24 * 60 * 60 * 1000
  );
  if (!hasNewPendingRegistration && !hasRecentLegacyPendingRegistration) {
    return res.json({ deleted: false });
  }

  const startDeadline = Date.now() + 15000;
  while (runtime.isSocketStarting && Date.now() < startDeadline) {
    await new Promise<void>((resolve) => setTimeout(resolve, 100));
  }
  if (runtime.isSocketStarting) {
    return res.status(409).json({ error: 'The WhatsApp session is still starting. Refresh again shortly.' });
  }
  if (hasConnectionHistory()) {
    markTenantConnectionEstablished(runtime.ownerId);
    return res.json({ deleted: false });
  }

  const sessionsRoot = path.resolve(DATA_DIR, 'sessions');
  const sessionDir = path.resolve(path.dirname(runtime.dataFile));
  if (path.dirname(sessionDir) !== sessionsRoot) {
    console.error('Refusing to remove a tenant session outside the sessions directory:', sessionDir);
    return res.status(500).json({ error: 'Could not safely remove the pending session.' });
  }

  if (runtime.reconnectTimer) clearTimeout(runtime.reconnectTimer);
  if (runtime.pairingHandshakeTimer) clearTimeout(runtime.pairingHandshakeTimer);
  if (runtime.saveDebounceTimer) clearTimeout(runtime.saveDebounceTimer);
  runtime.reconnectTimer = null;
  runtime.pairingHandshakeTimer = null;
  runtime.saveDebounceTimer = null;
  runtime.lastPairingActivityAt = 0;
  runtime.currentRawQR = null;
  runtime.currentQRDataUrl = null;
  runtime.currentPairingCode = null;
  runtime.pendingDisplayName = null;
  runtime.isSocketReadyForPairing = false;
  store.account.isConnected = false;
  store.account.connectionState = 'disconnected';
  store.syncProgress.error = null;

  const socket = runtime.waSocket;
  runtime.waSocket = null;
  if (socket) {
    try {
      socket.ev?.removeAllListeners?.();
      socket.end(new Error('Pending tenant session was cleared after page reload.'));
    } catch (error) {
      console.error('Could not cleanly stop the pending WhatsApp socket:', error);
    }
  }

  try {
    fs.rmSync(sessionDir, { recursive: true, force: true });
  } catch (error) {
    console.error('Could not remove pending tenant session files:', error);
    return res.status(500).json({ error: 'Could not remove the pending WhatsApp session.' });
  }

  const originalTokens = apiTokens.slice();
  for (let index = apiTokens.length - 1; index >= 0; index -= 1) {
    if (apiTokens[index].ownerId === runtime.ownerId) {
      apiTokens.splice(index, 1);
    }
  }
  try {
    saveApiTokens();
  } catch (error) {
    apiTokens.splice(0, apiTokens.length, ...originalTokens);
    console.error('Could not remove pending tenant credentials:', error);
    return res.status(500).json({ error: 'Could not remove the pending tenant credentials.' });
  }

  notifyQRSubscribers();
  runtime.qrSubscribers.clear();
  sessionRuntimes.delete(runtime.ownerId);
  res.json({ deleted: true });
});

// 1. System Status
app.get(['/api/status', '/api/v1/status'], requireApiToken, (req, res) => {
  const response: Record<string, unknown> = {
    account: store.account,
    syncProgress: store.syncProgress,
    aiConfig: store.aiConfig,
    activeContactsCount: store.contacts.length,
    activeConversationsCount: store.conversations.length,
  };
  if (req.path.startsWith('/api/v1/')) {
    response.ownerId = runtime.ownerId;
    response.sessionId = runtime.id;
  }
  res.json(response);
});

// 2. Real WhatsApp Avatar Proxy & Cache
app.get(['/api/avatar/:jid', '/api/v1/avatar/:jid'], requireApiToken, async (req, res) => {
  const jid = decodeURIComponent(req.params.jid || '');
  const forceRefresh = req.query.refresh === '1';
  if (!jid) {
    return res.status(404).end();
  }

  const buffer = await fetchAndCacheAvatarBuffer(jid, forceRefresh);
  if (!buffer) {
    return res.status(404).end();
  }

  res.setHeader('Content-Type', 'image/jpeg');
  res.setHeader('Cache-Control', 'no-store');
  res.send(buffer);
});

// 3. Get Live WhatsApp Web QR Code
app.get(['/api/auth/qr', '/api/v1/auth/qr'], requireApiToken, async (req, res) => {
  const forceRefresh = req.query.refresh === 'true';
  const hasRecentPairingHandshake =
    runtime.lastPairingActivityAt > 0 && Date.now() - runtime.lastPairingActivityAt < 45000;
  const isStaleReconnectState =
    !store.account.isConnected &&
    store.account.connectionState === 'reconnecting' &&
    runtime.reconnectTimer === null &&
    !hasRecentPairingHandshake;

  if (forceRefresh && !store.account.isConnected && !runtime.isSocketStarting) {
    runtime.lastPairingActivityAt = 0;
    await startWhatsAppSocket(true);
  } else if (
    (!runtime.waSocket || isStaleReconnectState) &&
    !store.account.isConnected &&
    !runtime.isSocketStarting &&
    runtime.reconnectTimer === null &&
    Date.now() >= runtime.nextSocketAttemptAt
  ) {
    startWhatsAppSocket(false);
  }

  const isHandshakeInProgress = getQRConnectionStatus().connectionState === 'reconnecting';
  if (
    !runtime.currentQRDataUrl &&
    !store.account.isConnected &&
    !isHandshakeInProgress &&
    (runtime.isSocketStarting || runtime.waSocket)
  ) {
    try {
      await waitForSocketReady(2500);
    } catch {}
  }

  res.json(getQRConnectionStatus());
});

app.get(['/api/auth/qr/stream', '/api/v1/auth/qr/stream'], requireApiToken, (_req, res) => {
  res.status(200);
  res.setHeader('Content-Type', 'text/event-stream; charset=utf-8');
  res.setHeader('Cache-Control', 'no-cache, no-store, no-transform');
  res.setHeader('Connection', 'keep-alive');
  res.setHeader('X-Accel-Buffering', 'no');
  res.flushHeaders();

  const subscribers = runtime.qrSubscribers;
  const sendStatus = (status: QRConnectionStatus) => {
    if (!res.destroyed && !res.writableEnded) {
      res.write(`data: ${JSON.stringify(status)}\n\n`);
    }
  };
  subscribers.add(sendStatus);
  sendStatus(getQRConnectionStatus());

  const hasRecentPairingHandshake =
    runtime.lastPairingActivityAt > 0 && Date.now() - runtime.lastPairingActivityAt < 45000;
  const isStaleReconnectState =
    !store.account.isConnected &&
    store.account.connectionState === 'reconnecting' &&
    runtime.reconnectTimer === null &&
    !hasRecentPairingHandshake;
  if (
    !store.account.isConnected &&
    (!runtime.waSocket || isStaleReconnectState) &&
    !runtime.isSocketStarting &&
    runtime.reconnectTimer === null &&
    Date.now() >= runtime.nextSocketAttemptAt
  ) {
    startWhatsAppSocket(false);
  }

  const heartbeat = setInterval(() => {
    if (!res.destroyed && !res.writableEnded) {
      res.write(': keep-alive\n\n');
    }
  }, 15000);

  res.on('close', () => {
    clearInterval(heartbeat);
    subscribers.delete(sendStatus);
  });
});

// 4. Request Official WhatsApp 8-Character Pairing Code
app.post(['/api/auth/pairing-code', '/api/v1/auth/pairing-code'], requireApiToken, async (req, res) => {
  const { phoneNumber, displayName } = req.body;
  if (!phoneNumber) {
    return res.status(400).json({ error: 'Phone number is required' });
  }

  const cleanPhone = String(phoneNumber).replace(/[^0-9]/g, '');
  if (cleanPhone.length < 7 || cleanPhone.length > 15) {
    return res.status(400).json({
      error: 'Please enter a valid phone number including country code (e.g. +91 98765 43210) without leading zeros.',
    });
  }

  if (displayName?.trim()) {
    runtime.pendingDisplayName = displayName.trim();
  }

  try {
    const needsFreshSocket =
      !runtime.waSocket ||
      runtime.waSocket.authState?.creds?.registered ||
      Boolean(runtime.waSocket.authState?.creds?.pairingCode) ||
      Boolean(runtime.waSocket.authState?.creds?.me);

    if (needsFreshSocket) {
      await startWhatsAppSocket(true);
    }

    await waitForSocketReady(15000);

    if (!runtime.waSocket || typeof runtime.waSocket.requestPairingCode !== 'function') {
      throw new Error('WhatsApp companion socket is not ready. Please try again.');
    }

    const rawCode = await runtime.waSocket.requestPairingCode(cleanPhone);
    if (!rawCode) {
      throw new Error('WhatsApp server did not return a pairing code.');
    }

    const formattedCode = formatPairingCode(rawCode);
    runtime.currentPairingCode = formattedCode;
    store.account.connectionState = 'connecting';
    saveStore(store);
    notifyQRSubscribers();

    res.json({ success: true, pairingCode: formattedCode });
  } catch (err: any) {
    console.error('Error requesting WhatsApp pairing code:', err);
    res.status(500).json({
      error: err?.message || 'Failed to request pairing code from WhatsApp. Check the phone number and country code.',
    });
  }
});

// 5. Disconnect WhatsApp Session
app.post(['/api/auth/disconnect', '/api/v1/auth/disconnect'], requireApiToken, async (_req, res) => {
  try {
    if (runtime.reconnectTimer) {
      clearTimeout(runtime.reconnectTimer);
      runtime.reconnectTimer = null;
    }

    if (runtime.waSocket) {
      const sockToClose = runtime.waSocket;
      runtime.waSocket = null;
      sockToClose.ev?.removeAllListeners?.('connection.update');
      await sockToClose.logout().catch(() => {});
      try {
        sockToClose.end(new Error('User unlinked device'));
      } catch {}
    }

    await resetAuthDirectory();
    runtime.missingAvatarCache.clear();
    runtime.enrichmentQueue.clear();

    runtime.currentRawQR = null;
    runtime.currentQRDataUrl = null;
    runtime.currentPairingCode = null;
    runtime.isSocketReadyForPairing = false;

    store.account = {
      id: '',
      phoneNumber: '',
      displayName: '',
      profilePic: '',
      deviceInfo: '',
      isConnected: false,
      connectionState: 'disconnected',
      lastSyncTimestamp: null,
      totalMessagesCount: 0,
      deduplicatedCount: 0,
      syncErrors: [],
    };
    store.conversations = [];
    store.contacts = [];
    store.messages = {};

    saveStore(store, true);
    notifyQRSubscribers();
    setTimeout(() => startWhatsAppSocket(false), 600);

    res.json({ success: true, account: store.account });
  } catch (err: any) {
    res.status(500).json({ error: err.message });
  }
});

// 6. Trigger Sync & Profile/Number Enrichment Pass
app.post(['/api/sync/start', '/api/v1/sync/start'], requireApiToken, async (_req, res) => {
  if (!store.account.isConnected) {
    return res.status(400).json({ error: 'WhatsApp account is not linked yet.' });
  }

  hydrateLidMappingsFromAuthDir();
  runtime.missingAvatarCache.clear();

  // Re-apply any newly discovered LID -> PN mappings to conversations
  for (const conv of store.conversations) {
    if (!conv.isGroup && isLidJid(conv.lidJid || conv.id)) {
      const lidUser = extractUserPart(conv.lidJid || conv.id);
      const mappedPn = store.lidToPn[lidUser];
      if (mappedPn) {
        registerLidPnMapping(`${lidUser}@lid`, `${mappedPn}@s.whatsapp.net`);
      }
    }
  }

  let totalMsgs = 0;
  for (const cid in store.messages) {
    totalMsgs += store.messages[cid].length;
  }
  store.account.totalMessagesCount = totalMsgs;
  store.account.lastSyncTimestamp = Date.now();
  store.syncProgress.lastSuccessTimestamp = Date.now();

  enqueueEnrichment(['me', ...store.conversations.slice(0, 50).map((c) => c.id)]);
  saveStore(store, true);

  res.json({ success: true, syncProgress: store.syncProgress, account: store.account });
});

// 7. Get Conversations
app.get(['/api/conversations', '/api/v1/conversations'], requireApiToken, (_req, res) => {
  res.json({ conversations: store.conversations });
});

// 8. Get Paginated Messages for Conversation
app.get(['/api/conversations/:id/messages', '/api/v1/conversations/:id/messages'], requireApiToken, (req, res) => {
  const { id } = req.params;
  const page = parseInt(req.query.page as string, 10) || 1;
  const limit = parseInt(req.query.limit as string, 10) || 25;

  const conv = findConversationForPeer(id) || store.conversations.find((c) => c.id === id);
  const canonicalId = conv ? conv.id : id;

  // Trigger background avatar + number check whenever a chat is opened
  if (conv && store.account.isConnected && (!conv.avatarUrl || (!conv.isGroup && !conv.phoneNumber))) {
    enqueueEnrichment([conv.lidJid || conv.id, conv.pnJid || conv.id]);
  }

  const allMessages = store.messages[canonicalId] || store.messages[id] || [];
  allMessages.sort((a: any, b: any) => a.timestamp - b.timestamp);

  const total = allMessages.length;
  const endIndex = total;
  const startIndex = Math.max(0, total - page * limit);
  const paginatedMessages = allMessages.slice(startIndex, endIndex);
  const hasMore = startIndex > 0;
  const remainingCount = startIndex;

  res.json({
    chatId: canonicalId,
    messages: paginatedMessages,
    total,
    page,
    limit,
    hasMore,
    remainingCount,
  });
});

function normalizeAttachmentPayload(rawAttachment: any) {
  if (!rawAttachment || typeof rawAttachment !== 'object') {
    return undefined;
  }

  const fileName = String(rawAttachment.fileName || rawAttachment.name || 'document').trim() || 'document';
  const dataBase64 =
    rawAttachment.dataBase64 || rawAttachment.base64 || rawAttachment.fileData || rawAttachment.content || '';
  const type = ['image', 'audio', 'video', 'document'].includes(rawAttachment.type)
    ? rawAttachment.type
    : 'document';
  const defaultMimeType: Record<string, string> = {
    image: 'image/jpeg',
    audio: 'audio/mpeg',
    video: 'video/mp4',
    document: 'application/octet-stream',
  };
  const mimeType =
    String(rawAttachment.mimeType || rawAttachment.mimetype || defaultMimeType[type]).trim() ||
    defaultMimeType[type];

  return {
    type,
    url: rawAttachment.url,
    fileName,
    fileSize: rawAttachment.fileSize,
    mimeType,
    dataBase64: typeof dataBase64 === 'string' ? dataBase64 : '',
  };
}

function buildInteractiveOptionPayload(content: string) {
  const lines = String(content || '')
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter(Boolean);

  if (lines.length === 0) {
    return { text: 'Choose an option' };
  }

  const title = lines[0];
  const optionLabels = lines.slice(1).map((line) => line.replace(/^[-*•]\s*/, '').trim()).filter(Boolean);

  if (optionLabels.length === 0) {
    return { text: title };
  }

  const buttonOptions = optionLabels.slice(0, 3).map((label, index) => ({
    buttonId: `option_${index}_${label.toLowerCase().replace(/[^a-z0-9]+/g, '_')}`,
    buttonText: { displayText: label },
    type: 1,
  }));

  if (buttonOptions.length <= 3) {
    return {
      text: title,
      contentText: title,
      footer: 'Tap a choice',
      footerText: 'Tap a choice',
      buttons: buttonOptions,
      headerType: 1,
      buttonsMessage: {
        contentText: title,
        footerText: 'Tap a choice',
        buttons: buttonOptions,
        headerType: 1,
      },
    };
  }

  const listSections = [
    {
      title: 'Options',
      rows: optionLabels.map((label, index) => ({
        title: label,
        rowId: `option_row_${index}_${label.toLowerCase().replace(/[^a-z0-9]+/g, '_')}`,
        description: '',
      })),
    },
  ];

  return {
    text: title,
    footer: 'Tap a choice',
    buttonText: 'Choose option',
    sections: listSections,
    listMessage: {
      title,
      description: 'Tap a choice',
      buttonText: 'Choose option',
      sections: listSections,
    },
  };
}

async function sendMessageToChat(req: any, res: any, requireDelivery = false) {
  const { chatId, content, messageType = 'text', attachment, location, contact } = req.body;
  const normalizedAttachment = normalizeAttachmentPayload(attachment);
  const locationPayload =
    location && typeof location === 'object'
      ? {
          latitude: Number(location.latitude ?? location.lat),
          longitude: Number(location.longitude ?? location.lng ?? location.lon),
          name: typeof location.name === 'string' ? location.name.trim() : '',
          address: typeof location.address === 'string' ? location.address.trim() : '',
        }
      : undefined;
  const contactPayload =
    contact && typeof contact === 'object'
      ? {
          name: typeof contact.name === 'string' ? contact.name.trim() : '',
          phone: typeof contact.phone === 'string' ? contact.phone.trim() : '',
        }
      : undefined;
  const textBody = typeof content === 'string' ? content.trim() : '';

  if (!chatId || (!textBody && !normalizedAttachment && messageType !== 'location' && messageType !== 'contact')) {
    return res.status(400).json({ error: 'chatId and content or attachment are required' });
  }

  if (requireDelivery && !store.account.isConnected) {
    return res.status(503).json({ error: 'WhatsApp is not connected. Connect the account before sending API messages.' });
  }
  if (
    requireDelivery &&
    messageType === 'location' &&
    (!locationPayload ||
      !Number.isFinite(locationPayload.latitude) ||
      !Number.isFinite(locationPayload.longitude) ||
      Math.abs(locationPayload.latitude) > 90 ||
      Math.abs(locationPayload.longitude) > 180)
  ) {
    return res.status(400).json({ error: 'Location messages require valid latitude (-90 to 90) and longitude (-180 to 180).' });
  }
  if (
    requireDelivery &&
    messageType === 'contact' &&
    (!contactPayload?.name || !contactPayload.phone || !/\d/.test(contactPayload.phone))
  ) {
    return res.status(400).json({ error: 'Contact messages require a contact name and phone number.' });
  }
  if (
    requireDelivery &&
    ['image', 'audio', 'video', 'document'].includes(messageType) &&
    (!normalizedAttachment?.dataBase64 || normalizedAttachment.type !== messageType)
  ) {
    return res.status(400).json({ error: `A valid base64 ${messageType} attachment is required.` });
  }
  if (requireDelivery && normalizedAttachment?.dataBase64) {
    const rawBase64 = normalizedAttachment.dataBase64.replace(/^data:[^,]*;base64,/i, '');
    if (!/^[A-Za-z0-9+/]*={0,2}$/.test(rawBase64)) {
      return res.status(400).json({ error: 'The attachment must contain valid base64 data.' });
    }
    if (Buffer.from(rawBase64, 'base64').length > 14 * 1024 * 1024) {
      return res.status(413).json({ error: 'Attachments must be 14 MB or smaller.' });
    }
  }

  const conv = findConversationForPeer(chatId) || store.conversations.find((c) => c.id === chatId);
  const canonicalChatId = conv ? conv.id : chatId;
  const targetWaJid = conv?.pnJid || conv?.lidJid || normalizeJid(chatId);
  if (requireDelivery && (!targetWaJid || !targetWaJid.includes('@'))) {
    return res.status(400).json({ error: 'The recipient must be a WhatsApp phone number or chat JID.' });
  }

  const timestamp = Date.now();
  const msgId = `msg_out_${timestamp}_${Math.random().toString(36).slice(2, 6)}`;
  const messageContent =
    textBody ||
    (normalizedAttachment?.fileName
      ? `[${normalizedAttachment.fileName}]`
      : messageType === 'location'
        ? [locationPayload?.name, locationPayload?.address].filter(Boolean).join(' — ') || 'Location'
        : messageType === 'contact'
          ? `${contactPayload?.name || 'Contact'} (${contactPayload?.phone || ''})`
          : '');

  const newMessage = {
    id: msgId,
    chatId: canonicalChatId,
    senderId: 'me',
    senderName: 'You',
    isFromMe: true,
    content: messageContent,
    timestamp,
    messageType,
    source: 'manual_outgoing' as const,
    status: 'sent' as const,
    attachment: normalizedAttachment
      ? {
          type: normalizedAttachment.type,
          url: normalizedAttachment.url,
          fileName: normalizedAttachment.fileName,
          fileSize: normalizedAttachment.fileSize,
          mimeType: normalizedAttachment.mimeType,
        }
      : undefined,
  };

  let sentMessageId: string | undefined;

  // Forward to real WhatsApp socket if connected
  if (runtime.waSocket && store.account.isConnected && targetWaJid && targetWaJid.includes('@')) {
    try {
      if (normalizedAttachment?.dataBase64) {
        const rawBase64 = normalizedAttachment.dataBase64.includes(',')
          ? normalizedAttachment.dataBase64.split(',')[1]
          : normalizedAttachment.dataBase64;
        const buffer = Buffer.from(rawBase64, 'base64');
        if (normalizedAttachment.type === 'image') {
          const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, {
            image: buffer,
            caption: textBody || undefined,
          });
          sentMessageId = sentMessage?.key?.id;
        } else if (normalizedAttachment.type === 'audio') {
          const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, {
            audio: buffer,
            mimetype: normalizedAttachment.mimeType || 'audio/mpeg',
          });
          sentMessageId = sentMessage?.key?.id;
        } else if (normalizedAttachment.type === 'video') {
          const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, {
            video: buffer,
            mimetype: normalizedAttachment.mimeType || 'video/mp4',
            caption: textBody || undefined,
          });
          sentMessageId = sentMessage?.key?.id;
        } else {
          const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, {
            document: buffer,
            fileName: normalizedAttachment.fileName || 'document',
            mimetype: normalizedAttachment.mimeType || 'application/octet-stream',
            caption: textBody || undefined,
          });
          sentMessageId = sentMessage?.key?.id;
        }
      } else if (messageType === 'option_select') {
        const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, buildInteractiveOptionPayload(textBody || 'Choose an option'));
        sentMessageId = sentMessage?.key?.id;
      } else if (messageType === 'location' && locationPayload) {
        const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, {
          location: {
            degreesLatitude: locationPayload.latitude,
            degreesLongitude: locationPayload.longitude,
            name: locationPayload.name || undefined,
            address: locationPayload.address || undefined,
          },
        });
        sentMessageId = sentMessage?.key?.id;
      } else if (messageType === 'contact' && contactPayload) {
        const phoneDigits = contactPayload.phone.replace(/\D/g, '');
        const vcardName = contactPayload.name.replace(/[\r\n;]/g, ' ').trim();
        const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, {
          contacts: {
            displayName: vcardName,
            contacts: [
              {
                vcard: `BEGIN:VCARD\nVERSION:3.0\nFN:${vcardName}\nTEL;type=CELL;type=VOICE;waid=${phoneDigits}:${contactPayload.phone}\nEND:VCARD`,
              },
            ],
          },
        });
        sentMessageId = sentMessage?.key?.id;
      } else {
        const sentMessage = await runtime.waSocket.sendMessage(targetWaJid, { text: textBody });
        sentMessageId = sentMessage?.key?.id;
      }
      newMessage.status = 'delivered' as any;
    } catch (e) {
      console.warn('Could not forward message to live WhatsApp socket:', e);
      if (requireDelivery) {
        return res.status(502).json({ error: 'WhatsApp could not deliver the message. Check the recipient and payload.' });
      }
    }
  } else if (requireDelivery) {
    return res.status(503).json({ error: 'WhatsApp connection is not ready to send messages.' });
  }

  if (sentMessageId) newMessage.id = sentMessageId;

  if (!store.messages[canonicalChatId]) {
    store.messages[canonicalChatId] = [];
  }
  const existingMessage = store.messages[canonicalChatId].find((message: any) => message.id === newMessage.id);
  const storedMessage = existingMessage || newMessage;
  if (!existingMessage) {
    store.messages[canonicalChatId].push(newMessage);
    store.account.totalMessagesCount += 1;
  }

  if (conv) {
    conv.lastMessage = {
      content: storedMessage.content,
      timestamp: storedMessage.timestamp,
      senderName: storedMessage.senderName,
      isFromMe: storedMessage.isFromMe,
      status: storedMessage.status,
    };
    store.conversations = [conv, ...store.conversations.filter((c) => c.id !== conv.id)];
  }

  saveStore(store);
  return res.json({ success: true, message: storedMessage });
}

// 9. Send Message (Text or Real Uploaded Image/Document)
app.post('/api/messages/send', async (req, res) => sendMessageToChat(req, res));

app.post(['/api/messages/send-pdf', '/api/v1/messages/send-pdf'], requireApiToken, async (req, res) => {
  const { chatId, content = '', fileName = 'document.pdf', base64 } = req.body;

  if (!chatId || !base64) {
    return res.status(400).json({
      error: 'chatId and base64 PDF content are required. Use a valid PDF base64 string.',
    });
  }

  return sendMessageToChat(
    {
      body: {
        chatId,
        content,
        messageType: 'document',
        attachment: normalizeAttachmentPayload({
          type: 'document',
          fileName,
          mimeType: 'application/pdf',
          dataBase64: base64,
        }),
      },
    },
    res
  );
});

// 10. Import WhatsApp Chat Export (.txt) with Deduplication
app.post(['/api/messages/import-export', '/api/v1/messages/import-export'], requireApiToken, (req, res) => {
  const { chatId, messages: importedMessages, chatName, isGroup } = req.body;
  if (!chatId || !Array.isArray(importedMessages)) {
    return res.status(400).json({ error: 'chatId and messages array are required' });
  }

  if (!store.messages[chatId]) {
    store.messages[chatId] = [];
  }

  const existingMessages = store.messages[chatId];
  const existingHashSet = new Set(
    existingMessages.map((m: any) => m.dedupHash || `${m.senderName}|${m.timestamp}|${m.content}`)
  );

  let addedCount = 0;
  let dedupCount = 0;

  for (const msg of importedMessages) {
    const hash = msg.dedupHash || `${msg.senderName}|${msg.timestamp}|${msg.content}`;
    if (existingHashSet.has(hash)) {
      dedupCount++;
    } else {
      existingHashSet.add(hash);
      existingMessages.push({
        ...msg,
        chatId,
        source: 'imported_export',
      });
      addedCount++;
    }
  }

  existingMessages.sort((a: any, b: any) => a.timestamp - b.timestamp);

  let conv = store.conversations.find((c) => c.id === chatId);
  if (!conv) {
    conv = {
      id: chatId,
      name: chatName || 'Imported Chat',
      phoneNumber: isPnJid(chatId) ? formatPhoneDisplay(chatId) : undefined,
      isGroup: Boolean(isGroup),
      avatarUrl: '',
      unreadCount: 0,
      createdAt: Date.now(),
      syncSource: 'imported_archive',
      isHistoryComplete: true,
      aiAutoReplyEnabled: false,
    };
    store.conversations.unshift(conv);
  } else {
    conv.syncSource = conv.syncSource === 'live_multidevice' ? 'hybrid' : 'imported_archive';
    conv.isHistoryComplete = true;
  }

  if (existingMessages.length > 0) {
    const last = existingMessages[existingMessages.length - 1];
    conv.lastMessage = {
      content: last.content,
      timestamp: last.timestamp,
      senderName: last.senderName,
      isFromMe: last.isFromMe,
      status: last.status || 'read',
    };
    conv.oldestMessageTimestamp = existingMessages[0].timestamp;
  }

  store.account.totalMessagesCount += addedCount;
  store.account.deduplicatedCount += dedupCount;
  saveStore(store, true);

  res.json({
    success: true,
    addedCount,
    dedupCount,
    totalMessagesNow: existingMessages.length,
    conversation: conv,
  });
});

// 11. Suggest Keyword / Fallback Reply for Active Chat Composer
app.post(['/api/ai/reply', '/api/v1/ai/reply'], requireApiToken, (req, res) => {
  const { chatId } = req.body;
  if (!chatId) {
    return res.status(400).json({ error: 'chatId is required' });
  }

  const conv = findConversationForPeer(chatId) || store.conversations.find((c) => c.id === chatId);
  if (!conv) {
    return res.status(404).json({ error: 'Conversation not found' });
  }

  const allMessages = store.messages[conv.id] || [];
  allMessages.sort((a: any, b: any) => a.timestamp - b.timestamp);
  const latestIncoming = [...allMessages].reverse().find((m: any) => !m.isFromMe);

  const decision = evaluateKeywordAndFallback(
    latestIncoming?.content || '',
    store.aiConfig,
    conv.name,
    conv.id,
    false
  );

  res.json({
    success: true,
    matched: decision.matchType === 'keyword',
    matchType: decision.matchType,
    matchedKeyword: decision.matchedKeyword,
    replyText: decision.replyText || '',
  });
});

// 12. Live Rule Tester for Keyword & Fallback Modal
app.post(['/api/ai/test-agent', '/api/v1/ai/test-agent'], requireApiToken, (req, res) => {
  const { message, draftConfig } = req.body;
  if (!message || !String(message).trim()) {
    return res.status(400).json({ error: 'Test message is required' });
  }

  const effectiveConfig: AutoReplyConfig = {
    ...store.aiConfig,
    ...(draftConfig || {}),
  };

  const decision = evaluateKeywordAndFallback(
    String(message).trim(),
    effectiveConfig,
    'Customer',
    undefined,
    false
  );

  res.json({
    success: true,
    shouldReply: decision.shouldReply,
    matchType: decision.matchType,
    matchedKeyword: decision.matchedKeyword,
    replyText: decision.replyText,
  });
});

// 13. Save Keyword Rules & Fallback Settings
app.post(['/api/ai/settings', '/api/v1/ai/settings'], requireApiToken, (req, res) => {
  const {
    enabled,
    keywordRules,
    fallbackEnabled,
    fallbackMessage,
    fallbackCooldownMinutes,
    typingDelaySeconds,
    autoReplyToGroups,
    autoReplyToAllChats,
    optionMenuConfig,
  } = req.body;

  if (enabled !== undefined) store.aiConfig.enabled = Boolean(enabled);
  if (Array.isArray(keywordRules)) {
    store.aiConfig.keywordRules = keywordRules
      .map((r: any) => ({
        id: String(r.id || `rule_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`),
        keywords: Array.isArray(r.keywords)
          ? r.keywords.map((k: any) => String(k).trim()).filter(Boolean)
          : String(r.keywords || '')
              .split(/[|,]/)
              .map((k) => k.trim())
              .filter(Boolean),
        reply: String(r.reply || '').trim(),
        matchMode: (['keyword', 'exact', 'contains'].includes(r.matchMode) ? r.matchMode : 'keyword') as KeywordMatchMode,
        enabled: r.enabled !== false,
      }))
      .filter((r: KeywordRule) => r.keywords.length > 0 && r.reply.length > 0);
  }
  if (fallbackEnabled !== undefined) store.aiConfig.fallbackEnabled = Boolean(fallbackEnabled);
  if (fallbackMessage !== undefined) store.aiConfig.fallbackMessage = String(fallbackMessage);
  if (fallbackCooldownMinutes !== undefined) {
    store.aiConfig.fallbackCooldownMinutes = Math.max(0, Number(fallbackCooldownMinutes) || 0);
  }
  if (typingDelaySeconds !== undefined) {
    store.aiConfig.typingDelaySeconds = Math.max(1, Math.min(10, Number(typingDelaySeconds) || 1));
  }
  if (autoReplyToGroups !== undefined) store.aiConfig.autoReplyToGroups = Boolean(autoReplyToGroups);
  if (autoReplyToAllChats !== undefined) store.aiConfig.autoReplyToAllChats = Boolean(autoReplyToAllChats);
  if (optionMenuConfig && typeof optionMenuConfig === 'object') {
    const normalizedOptions = Array.isArray(optionMenuConfig.options)
      ? optionMenuConfig.options.map((opt: any) => ({
          id: String(opt?.id || opt?.value || opt?.label || `option_${Math.random().toString(36).slice(2, 8)}`),
          label: String(opt?.label || opt?.value || 'Option').trim(),
          value: String(opt?.value || opt?.label || 'option').trim(),
          childLabels: Array.isArray(opt?.childLabels)
            ? opt.childLabels.map((child: any) => String(child).trim()).filter(Boolean)
            : [],
        }))
      .filter((opt: any) => opt.label)
      : [];

    store.aiConfig.optionMenuConfig = {
      enabled: Boolean(optionMenuConfig.enabled !== false),
      title: String(optionMenuConfig.title || 'Which service do you need?').trim() || 'Which service do you need?',
      options: normalizedOptions.length > 0 ? normalizedOptions : store.aiConfig.optionMenuConfig?.options || [],
    };
  }

  saveStore(store, true);
  res.json({ success: true, aiConfig: store.aiConfig });
});

// 14. Toggle Per-Chat Auto-Reply
app.post(['/api/conversations/:id/toggle-ai', '/api/v1/conversations/:id/toggle-ai'], requireApiToken, (req, res) => {
  const { id } = req.params;
  const conv = findConversationForPeer(id) || store.conversations.find((c) => c.id === id);
  if (!conv) {
    return res.status(404).json({ error: 'Conversation not found' });
  }
  conv.aiAutoReplyEnabled = !conv.aiAutoReplyEnabled;
  saveStore(store, true);
  res.json({ success: true, aiAutoReplyEnabled: conv.aiAutoReplyEnabled });
});

// 15. Mark Conversation as Read
app.post(['/api/conversations/:id/read', '/api/v1/conversations/:id/read'], requireApiToken, (req, res) => {
  const { id } = req.params;
  const conv = findConversationForPeer(id) || store.conversations.find((c) => c.id === id);
  if (conv && conv.unreadCount > 0) {
    conv.unreadCount = 0;
    saveStore(store);
  }
  res.json({ success: true });
});


app.get('/api/health', (req, res) => {
  res.json({ status: 'ok', timestamp: Date.now() });
});


// Unmatched API fallback
app.all('/api/*', (req, res) => {
  res.status(404).json({ error: `API endpoint not found: ${req.method} ${req.originalUrl}` });
});



async function startServer() {
  if (process.env.NODE_ENV !== 'production') {
    const normalizedDataDir = DATA_DIR.replace(/\\/g, '/');
    const vite = await createViteServer({
      root: PROJECT_ROOT,
      server: {
        middlewareMode: true,
        hmr: process.env.DISABLE_HMR !== 'true',
        watch:
          process.env.DISABLE_HMR === 'true'
            ? null
            : {
                ignored: [
                  '**/data/**',
                  '**/wa_auth/**',
                  '**/avatars/**',
                  `${normalizedDataDir}/**`,
                ],
              },
      },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  } else {
    app.use(express.static(path.join(PROJECT_ROOT, 'dist')));
    app.get('*', (_req, res) => {
      res.sendFile(path.join(PROJECT_ROOT, 'dist', 'index.html'));
    });
  }

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`WhatsApp Sync & Keyword Auto-Responder running on port ${PORT}`);
  });
}

startServer();
