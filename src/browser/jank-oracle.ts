// Live CDP/browser jank oracle sampling rAF frame pacing, long tasks, LoAF, CLS, and INP with graceful degradation.
import {
  computeDigest,
  createReceipt,
  mintEngineReceipt,
  type EngineReceipt,
  type ProofLevel,
  type ReceiptFinding,
  type TrustBoundaryItem,
  type VerificationReceipt,
} from "../receipt"
import type { BrowserPageLike } from "./geometry-oracle"

/** Options controlling `auditPageJank`. */
export interface JankOracleOptions {
  /** Sampling duration in milliseconds for `requestAnimationFrame` deltas (default `1000`). */
  readonly sampleMs?: number
  /** Target frame rate defining frame budget (`60` => `16.67ms`, `120` => `8.33ms`; default `60`). */
  readonly targetFps?: 60 | 120
  /** Maximum acceptable cumulative layout shift score (default `0.1`). */
  readonly maxCls?: number
  /** Maximum acceptable single long-task / LoAF duration in ms (default `50`). */
  readonly maxLongTaskMs?: number
  /** Maximum acceptable event INP duration in ms (default `200`). */
  readonly maxInpMs?: number
}

/** Raw telemetry payload returned from the in-page evaluation script. */
export interface RawJankSnapshot {
  readonly frameDeltasMs: readonly number[]
  readonly longTasks: readonly { readonly startTime: number; readonly duration: number }[]
  readonly longAnimationFrames: readonly { readonly startTime: number; readonly duration: number; readonly blockingDuration: number; readonly scriptCount: number }[]
  readonly layoutShifts: readonly { readonly startTime: number; readonly value: number; readonly hadRecentInput: boolean }[]
  readonly events: readonly { readonly name: string; readonly duration: number }[]
  readonly supportedObservers: readonly string[]
  readonly unsupportedObservers: readonly string[]
}

/** Finding emitted by the live browser jank oracle. */
export interface JankOracleFinding {
  readonly code: "dropped-frames" | "high-jank-score" | "cls-exceeded" | "long-task" | "long-animation-frame" | "high-inp"
  readonly severity: "error" | "warning"
  readonly metric: string
  readonly measured: number
  readonly threshold: number
  readonly message: string
  readonly level: ProofLevel
}

/** Structured report returned by `auditPageJank`. */
export interface JankOracleReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly targetFps: 60 | 120
  readonly frameBudgetMs: number
  readonly frames: number
  readonly p50Ms: number
  readonly p95Ms: number
  readonly maxFrameMs: number
  readonly droppedFrames: number
  readonly jankScore: number
  readonly cls: number
  readonly worstLongTaskMs: number
  readonly worstLoafMs: number
  readonly worstLoafBlockingMs: number
  readonly worstInpMs: number
  readonly supportedObservers: readonly string[]
  readonly unsupportedObservers: readonly string[]
  readonly findings: readonly JankOracleFinding[]
  readonly engineReceipt: EngineReceipt
  readonly receipt: VerificationReceipt
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const buildSampleJankScript = (sampleMs: number): string => `(async () => {
  const TARGET_TYPES = ["longtask", "long-animation-frame", "layout-shift", "event"];
  const longTasks = [];
  const longAnimationFrames = [];
  const layoutShifts = [];
  const events = [];
  const supportedObservers = [];
  const unsupportedObservers = [];
  const observers = [];
  const recordEntry = (type, entry) => {
    if (!entry) return;
    if (type === "longtask") {
      longTasks.push({ startTime: Number(entry.startTime || 0), duration: Number(entry.duration || 0) });
    } else if (type === "long-animation-frame") {
      longAnimationFrames.push({
        startTime: Number(entry.startTime || 0),
        duration: Number(entry.duration || 0),
        blockingDuration: Number(entry.blockingDuration || 0),
        scriptCount: Array.isArray(entry.scripts) ? entry.scripts.length : 0,
      });
    } else if (type === "layout-shift") {
      layoutShifts.push({
        startTime: Number(entry.startTime || 0),
        value: Number(entry.value || 0),
        hadRecentInput: Boolean(entry.hadRecentInput),
      });
    } else if (type === "event") {
      events.push({ name: String(entry.name || "event"), duration: Number(entry.duration || 0) });
    }
  };
  const supportedList = typeof PerformanceObserver === "function" && Array.isArray(PerformanceObserver.supportedEntryTypes)
    ? PerformanceObserver.supportedEntryTypes
    : null;
  if (typeof PerformanceObserver === "function") {
    for (const type of TARGET_TYPES) {
      if (supportedList !== null && !supportedList.includes(type)) {
        unsupportedObservers.push(type);
        continue;
      }
      try {
        const obs = new PerformanceObserver((list) => {
          const items = list && typeof list.getEntries === "function" ? list.getEntries() : [];
          for (const entry of items) recordEntry(type, entry);
        });
        obs.observe({ type, buffered: true });
        observers.push(obs);
        supportedObservers.push(type);
      } catch (_err) {
        unsupportedObservers.push(type);
      }
    }
  } else {
    for (const type of TARGET_TYPES) unsupportedObservers.push(type);
  }
  const frameDeltasMs = [];
  await new Promise((resolve) => {
    let done = false;
    let rafId = 0;
    const finish = () => {
      if (done) return;
      done = true;
      if (rafId && typeof cancelAnimationFrame === "function") cancelAnimationFrame(rafId);
      resolve();
    };
    const timer = setTimeout(finish, ${Math.max(50, Math.floor(sampleMs) + 120)});
    if (typeof requestAnimationFrame !== "function") {
      clearTimeout(timer);
      finish();
      return;
    }
    const start = typeof performance === "object" && typeof performance.now === "function" ? performance.now() : Date.now();
    let prev = null;
    const step = (ts) => {
      if (done) return;
      const now = typeof ts === "number" ? ts : (typeof performance === "object" && typeof performance.now === "function" ? performance.now() : Date.now());
      if (prev !== null && now >= prev) frameDeltasMs.push(Math.round((now - prev) * 100) / 100);
      prev = now;
      if (now - start >= ${Math.max(16, Math.floor(sampleMs))}) {
        clearTimeout(timer);
        finish();
        return;
      }
      rafId = requestAnimationFrame(step);
    };
    rafId = requestAnimationFrame(step);
  });
  for (const obs of observers) {
    try {
      if (typeof obs.takeRecords === "function") {
        const tail = obs.takeRecords();
        for (const entry of tail) recordEntry(entry && entry.entryType ? entry.entryType : "", entry);
      }
      obs.disconnect();
    } catch (_err) {
      // Observer already disconnected by engine.
    }
  }
  if (typeof performance === "object" && typeof performance.getEntriesByType === "function") {
    for (const type of TARGET_TYPES) {
      if (supportedObservers.includes(type)) continue;
      try {
        const entries = performance.getEntriesByType(type) || [];
        for (const entry of entries) recordEntry(type, entry);
      } catch (_err) {
        // Entry type unsupported on this engine.
      }
    }
  }
  return { frameDeltasMs, longTasks, longAnimationFrames, layoutShifts, events, supportedObservers, unsupportedObservers };
})()`

const DEFAULT_SAMPLE_MS = 1000
const FRAME_BUDGET_60HZ_MS = 16.67
const FRAME_BUDGET_120HZ_MS = 8.33
const DROPPED_FRAME_MULTIPLIER = 1.5
const JANK_SCORE_ERROR_THRESHOLD = 20
const DEFAULT_MAX_CLS = 0.1
const DEFAULT_MAX_LONG_TASK_MS = 50
const DEFAULT_MAX_INP_MS = 200

const percentile = (sorted: readonly number[], p: number): number => {
  if (sorted.length === 0) return 0
  const idx = Math.min(sorted.length - 1, Math.max(0, Math.ceil((p / 100) * sorted.length) - 1))
  return Math.round((sorted[idx] ?? 0) * 100) / 100
}

const round2 = (v: number): number => Math.round(v * 100) / 100

/** Sample live browser rendering smoothness via `requestAnimationFrame` and buffered PerformanceObservers. */
export const auditPageJank = async (page: BrowserPageLike, opts: JankOracleOptions = {}): Promise<JankOracleReport> => {
  const sampleMs = opts.sampleMs ?? DEFAULT_SAMPLE_MS
  const targetFps: 60 | 120 = opts.targetFps ?? 60
  const frameBudgetMs = targetFps === 120 ? FRAME_BUDGET_120HZ_MS : FRAME_BUDGET_60HZ_MS
  const droppedThresholdMs = frameBudgetMs * DROPPED_FRAME_MULTIPLIER
  const maxCls = opts.maxCls ?? DEFAULT_MAX_CLS
  const maxLongTaskMs = opts.maxLongTaskMs ?? DEFAULT_MAX_LONG_TASK_MS
  const maxInpMs = opts.maxInpMs ?? DEFAULT_MAX_INP_MS

  const raw = await page.evaluate<RawJankSnapshot>(buildSampleJankScript(sampleMs))
  const deltas = Array.isArray(raw?.frameDeltasMs) ? raw.frameDeltasMs.filter((n) => Number.isFinite(n) && n >= 0) : []
  const sorted = [...deltas].sort((a, b) => a - b)
  const frames = sorted.length
  const p50Ms = percentile(sorted, 50)
  const p95Ms = percentile(sorted, 95)
  const maxFrameMs = frames > 0 ? round2(sorted[frames - 1] ?? 0) : 0
  const droppedFrames = sorted.filter((d) => d > droppedThresholdMs).length
  const overshootRatio = frames > 0 ? sorted.reduce((acc, d) => acc + Math.max(0, d - frameBudgetMs) / frameBudgetMs, 0) / frames : 0
  const jankScore = frames > 0 ? round2(Math.min(100, overshootRatio * 50 + (droppedFrames / frames) * 50)) : 0

  const shifts = Array.isArray(raw?.layoutShifts) ? raw.layoutShifts : []
  const cls = round2(shifts.filter((s) => !s.hadRecentInput).reduce((acc, s) => acc + Math.max(0, s.value), 0))
  const longTasks = Array.isArray(raw?.longTasks) ? raw.longTasks : []
  const worstLongTaskMs = round2(longTasks.reduce((m, t) => Math.max(m, t.duration), 0))
  const loafs = Array.isArray(raw?.longAnimationFrames) ? raw.longAnimationFrames : []
  const worstLoafMs = round2(loafs.reduce((m, l) => Math.max(m, l.duration), 0))
  const worstLoafBlockingMs = round2(loafs.reduce((m, l) => Math.max(m, l.blockingDuration), 0))
  const events = Array.isArray(raw?.events) ? raw.events : []
  const worstInpMs = round2(events.reduce((m, e) => Math.max(m, e.duration), 0))
  const supportedObservers = Array.isArray(raw?.supportedObservers) ? raw.supportedObservers : []
  const unsupportedObservers = Array.isArray(raw?.unsupportedObservers) ? raw.unsupportedObservers : []

  const findings: JankOracleFinding[] = []
  if (droppedFrames > 0) {
    findings.push({
      code: "dropped-frames",
      severity: droppedFrames >= 3 || (frames > 0 && droppedFrames / frames > 0.1) ? "error" : "warning",
      metric: "droppedFrames",
      measured: droppedFrames,
      threshold: 0,
      message: `Observed ${droppedFrames}/${frames} dropped frame(s) exceeding ${round2(droppedThresholdMs)}ms (1.5x ${frameBudgetMs}ms budget at ${targetFps}Hz; p95=${p95Ms}ms, max=${maxFrameMs}ms).`,
      level: "oracle-checked",
    })
  }
  if (jankScore >= JANK_SCORE_ERROR_THRESHOLD) {
    findings.push({
      code: "high-jank-score",
      severity: "error",
      metric: "jankScore",
      measured: jankScore,
      threshold: JANK_SCORE_ERROR_THRESHOLD,
      message: `Frame-pacing jank score ${jankScore} exceeds threshold ${JANK_SCORE_ERROR_THRESHOLD} (p50=${p50Ms}ms, p95=${p95Ms}ms).`,
      level: "oracle-checked",
    })
  }
  if (cls > maxCls) {
    findings.push({
      code: "cls-exceeded",
      severity: "error",
      metric: "cls",
      measured: cls,
      threshold: maxCls,
      message: `Cumulative Layout Shift (${cls}) exceeds threshold (${maxCls}).`,
      level: "oracle-checked",
    })
  }
  if (worstLongTaskMs > maxLongTaskMs) {
    findings.push({
      code: "long-task",
      severity: "error",
      metric: "worstLongTaskMs",
      measured: worstLongTaskMs,
      threshold: maxLongTaskMs,
      message: `Worst longtask duration (${worstLongTaskMs}ms) exceeds threshold (${maxLongTaskMs}ms).`,
      level: "oracle-checked",
    })
  }
  if (worstLoafMs > maxLongTaskMs) {
    findings.push({
      code: "long-animation-frame",
      severity: "error",
      metric: "worstLoafMs",
      measured: worstLoafMs,
      threshold: maxLongTaskMs,
      message: `Worst Long Animation Frame (${worstLoafMs}ms, blocking=${worstLoafBlockingMs}ms) exceeds threshold (${maxLongTaskMs}ms).`,
      level: "oracle-checked",
    })
  }
  if (worstInpMs > maxInpMs) {
    findings.push({
      code: "high-inp",
      severity: "error",
      metric: "worstInpMs",
      measured: worstInpMs,
      threshold: maxInpMs,
      message: `Worst interaction event duration (${worstInpMs}ms) exceeds INP threshold (${maxInpMs}ms).`,
      level: "oracle-checked",
    })
  }

  const trustBoundary: TrustBoundaryItem[] = [
    {
      surface: "Sampled browser telemetry window",
      reason: `Oracle sampled ${sampleMs}ms at ${targetFps}Hz on the live engine; unobserved interactions outside the window are not covered.`,
      mitigation: "Combine with static verifyJankDeep proofs and representative scroll/input journeys.",
    },
  ]
  if (unsupportedObservers.length > 0) {
    trustBoundary.push({
      surface: `Unsupported PerformanceObserver entry types: ${unsupportedObservers.join(", ")}`,
      reason: "The active browser engine does not expose these observer entry types; metrics defaulted safely to 0.",
      mitigation: "Re-run against Chromium for full LoAF, CLS, and event timing parity.",
    })
  }

  const assertionCount = Math.max(1, frames + supportedObservers.length)
  const queryDigest = computeDigest(JSON.stringify({ targetFps, frames, p95Ms, maxFrameMs, droppedFrames, cls, worstLongTaskMs, worstLoafMs, worstInpMs }))
  const engineReceipt = mintEngineReceipt({ ruleId: "screenproof/jank-oracle", engine: "browser", status: "checked", queryDigest, assertionCount })
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: f.severity,
    code: f.code,
    location: typeof page.url === "function" ? page.url() : "live-page",
    message: f.message,
    level: "oracle-checked",
  }))
  const receipt = createReceipt({
    target: typeof page.url === "function" ? page.url() : "live-page",
    proved: [
      {
        subject: "rAF frame pacing",
        property: `${targetFps}Hz budget (${frameBudgetMs}ms)`,
        level: "oracle-checked",
        detail: `${frames} frames sampled; p50=${p50Ms}ms, p95=${p95Ms}ms, max=${maxFrameMs}ms, dropped=${droppedFrames}, jankScore=${jankScore}`,
      },
    ],
    trustBoundary,
    findings: receiptFindings,
  })

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "oracle-checked",
    targetFps,
    frameBudgetMs,
    frames,
    p50Ms,
    p95Ms,
    maxFrameMs,
    droppedFrames,
    jankScore,
    cls,
    worstLongTaskMs,
    worstLoafMs,
    worstLoafBlockingMs,
    worstInpMs,
    supportedObservers,
    unsupportedObservers,
    findings,
    engineReceipt,
    receipt,
    trustBoundary,
  }
}
