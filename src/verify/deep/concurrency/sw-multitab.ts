// lemmascript-exempt(io-adapter): Multi-tab Service Worker and IndexedDB concurrency typestate verifier.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export type SwMultitabFindingCode = "idb-tx-auto-commit" | "sw-split-brain-chunk-skew" | "idb-missing-versionchange" | "cross-tab-auth-resurrection"

export interface SwMultitabFinding {
  readonly code: SwMultitabFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
}

export interface SwMultitabOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
}

export interface SwMultitabReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SwMultitabFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "External IDB wrapper helpers",
    reason: "Transaction auto-commit typestate models standard IDBDatabase.transaction and idb-compatible request calls.",
    mitigation: "Perform fetch, crypto.subtle, and timer awaits outside open IndexedDB transactions.",
  },
  {
    surface: "Cross-tab deployment orchestration",
    reason: "Service Worker split-brain analysis checks single-module skipWaiting/clients.claim/caches.delete patterns.",
    mitigation: "Version cache cleanup after active clients reload or retain previous chunk hashes.",
  },
]

const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const IDB_METHODS = new Set(["objectStore", "put", "get", "getAll", "getKey", "getAllKeys", "add", "delete", "clear", "count", "openCursor", "openKeyCursor", "index", "commit"])

const isIdbAwaitExpr = (ts: TsModule, sf: TsSourceFile, expr: TsNode, txVars: ReadonlySet<string>, storeVars: ReadonlySet<string>): boolean => {
  const text = expr.getText(sf)
  if (/\b(?:tx|transaction)\.done\b/.test(text)) return true
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
    const recv = expr.expression.expression.getText(sf)
    const method = expr.expression.name.text
    if ((txVars.has(recv) || storeVars.has(recv)) && IDB_METHODS.has(method)) return true
  }
  if (ts.isPropertyAccessExpression(expr)) {
    const recv = expr.expression.getText(sf)
    if (txVars.has(recv) && expr.name.text === "done") return true
  }
  return false
}

const checkIdbTxAutoCommit = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const analyzeFn = (body: TsNode): void => {
    const txVars = new Set<string>()
    const storeVars = new Set<string>()
    const deadTxs = new Set<string>()
    const deadReason = new Map<string, string>()

    const walk = (n: TsNode): void => {
      if (ts.isFunctionLike(n) && n !== body) {
        analyzeFn(n)
        return
      }
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
        const initText = n.initializer.getText(sf)
        if (/\.transaction\s*\(/.test(initText)) {
          txVars.add(n.name.text)
        } else if (ts.isCallExpression(n.initializer) && ts.isPropertyAccessExpression(n.initializer.expression)) {
          const recv = n.initializer.expression.expression.getText(sf)
          const method = n.initializer.expression.name.text
          if (txVars.has(recv) && method === "objectStore") {
            storeVars.add(n.name.text)
            if (deadTxs.has(recv)) {
              const reason = deadReason.get(recv) ?? "non-IDB await"
              findings.push({
                code: "idb-tx-auto-commit",
                severity: "error",
                line: lineOf(sf, n),
                level: "static-ir-proved",
                message: `IndexedDB transaction "${recv}" used via .objectStore() after ${reason}, throwing TransactionInactiveError.`,
                witness: `db.transaction() opened -> ${reason} yields microtask queue -> browser auto-commits ${recv} -> .objectStore() throws TransactionInactiveError`,
              })
            }
          }
        }
      }
      if (ts.isAwaitExpression(n) && txVars.size > 0) {
        if (!isIdbAwaitExpr(ts, sf, n.expression, txVars, storeVars)) {
          const reason = `await ${n.expression.getText(sf).slice(0, 48)}`
          for (const tx of txVars) {
            deadTxs.add(tx)
            deadReason.set(tx, reason)
          }
          for (const st of storeVars) {
            deadTxs.add(st)
            deadReason.set(st, reason)
          }
        }
        return
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
        const recv = n.expression.expression.getText(sf)
        const method = n.expression.name.text
        if ((deadTxs.has(recv) || deadTxs.has(recv.split(".")[0] ?? "")) && IDB_METHODS.has(method)) {
          const reason = deadReason.get(recv) ?? deadReason.get(recv.split(".")[0] ?? "") ?? "non-IDB await"
          findings.push({
            code: "idb-tx-auto-commit",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: `IndexedDB .${method}() on "${recv}" runs after ${reason}, when the browser has auto-committed the transaction.`,
            witness: `db.transaction() opened -> ${reason} yields microtask queue -> browser auto-commits tx -> ${recv}.${method}() throws TransactionInactiveError`,
          })
        }
      }
      ts.forEachChild(n, walk)
    }
    walk(body)
  }
  analyzeFn(sf)
}

const checkSwSplitBrain = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const fullText = sf.getFullText()
  const hasSkipWaiting = /\bskipWaiting\s*\(\s*\)/.test(fullText)
  const hasClientsClaim = /\bclients\.claim\s*\(\s*\)/.test(fullText)
  if (!hasSkipWaiting || !hasClientsClaim) return

  let hasActivateListener = false
  let cachesDeleteLine: number | undefined
  let hasReloadOrRetainGuard = false

  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "addEventListener") {
      const evArg = n.arguments[0]
      if (evArg !== undefined && ts.isStringLiteral(evArg) && evArg.text === "activate") {
        hasActivateListener = true
        const handler = n.arguments[1]
        if (handler !== undefined) {
          const hText = handler.getText(sf)
          if (/\bcaches\.delete\s*\(/.test(hText)) {
            cachesDeleteLine = lineOf(sf, n)
          }
          if (/\bpostMessage\s*\([^)]*(?:reload|update|version|skip)/i.test(hText) || /\bretainVersions\b|\bkeepCaches\b|\bpreviousVersion\b/i.test(hText)) {
            hasReloadOrRetainGuard = true
          }
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)

  if (hasActivateListener && cachesDeleteLine !== undefined && !hasReloadOrRetainGuard) {
    findings.push({
      code: "sw-split-brain-chunk-skew",
      severity: "error",
      line: cachesDeleteLine,
      level: "model-checked",
      message: "Service Worker pairs skipWaiting() + clients.claim() with caches.delete() in activate, causing split-brain chunk 404s in open v1 tabs.",
      witness: "Tab v1 open -> SW v2 runs skipWaiting() + clients.claim() + activate caches.delete(v1) -> Tab v1 lazy chunk import 404s",
    })
  }
}

const checkIdbMissingVersionChange = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const fullText = sf.getFullText()
  const hasCloseInVersionChange =
    /\bonversionchange\s*=\s*(?:async\s*)?(?:\([^)]*\)|[A-Za-z_$][\w$]*)?\s*=>[^;]*\.close\s*\(/.test(fullText) ||
    /\bonversionchange\s*=\s*function[^{]*\{[\s\S]*?\.close\s*\(/.test(fullText) ||
    /addEventListener\s*\(\s*["']versionchange["'][\s\S]*?\.close\s*\(/.test(fullText) ||
    /\bblocking\s*\([^)]*\)\s*\{[\s\S]*?\.close\s*\(/.test(fullText) ||
    /\bblocking\s*:\s*\([^)]*\)\s*=>[\s\S]*?\.close\s*\(/.test(fullText)

  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = n.expression.expression.getText(sf)
      const method = n.expression.name.text
      if ((recv === "indexedDB" || recv === "window.indexedDB" || recv === "self.indexedDB") && method === "open") {
        if (!hasCloseInVersionChange) {
          findings.push({
            code: "idb-missing-versionchange",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: "indexedDB.open() lacks an onversionchange / versionchange handler calling db.close(), risking permanent upgrade deadlocks across tabs.",
            witness: "Tab 1 holds IDB v1 open without onversionchange db.close() -> Tab 2 calls indexedDB.open(name, 2) -> onupgradeneeded permanently deadlocks",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const isAuthStorageKey = (text: string): boolean => /["'`](?:token|auth|access_token|refresh_token|session|jwt|authToken|sessionToken)["'`]/i.test(text)

const checkCrossTabAuthResurrection = (ts: TsModule, sf: TsSourceFile, findings: SwMultitabFinding[]): void => {
  const fullText = sf.getFullText()
  const hasLogoutSignal =
    (/\bBroadcastChannel\b/.test(fullText) && /\blogout\b/i.test(fullText)) ||
    (/\b(?:localStorage|sessionStorage)\.removeItem\s*\(\s*([^)]+)\)/.test(fullText) && isAuthStorageKey(fullText))

  if (!hasLogoutSignal) return

  const visit = (n: TsNode): void => {
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)) && n.body !== undefined) {
      const isAsync = ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
      if (!isAsync) return
      const bodyText = n.body.getText(sf)
      const hasAwait = /\bawait\b/.test(bodyText)
      const setItemMatch = /\blocalStorage\.setItem\s*\(\s*([^,]+),/.exec(bodyText)
      if (hasAwait && setItemMatch !== null && setItemMatch[1] !== undefined && isAuthStorageKey(setItemMatch[1])) {
        const hasEpochGuard = /\b(?:sessionEpoch|authEpoch|tokenEpoch|sessionGen|authVersion|tokenVersion|epoch)\b/i.test(bodyText) && /!==|===|!=|==|<|>/.test(bodyText)
        if (!hasEpochGuard) {
          findings.push({
            code: "cross-tab-auth-resurrection",
            severity: "error",
            line: lineOf(sf, n),
            level: "model-checked",
            message: "Async auth refresh writes token back to localStorage after cross-tab logout without checking a monotonic session epoch.",
            witness:
              "Tab 1 starts async refresh (epoch 1) -> Tab 2 broadcasts logout & removes token (epoch 2) -> Tab 1 refresh resolves & writes stale token back to localStorage",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

/**
 * Verify multi-tab Service Worker and IndexedDB concurrency hazards:
 * transaction auto-commit across non-IDB awaits, split-brain chunk skew,
 * missing onversionchange db.close(), and cross-tab auth-refresh resurrection.
 */
export const verifySwMultitab = async (source: string, opts: SwMultitabOptions = {}): Promise<SwMultitabReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "static-ir-proved",
      findings: [{ code: "idb-tx-auto-commit", severity: "warning", line: 1, level: "static-ir-proved", message: "TypeScript compiler unavailable", witness: "missing-ts" }],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "sw.ts"
  const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const findings: SwMultitabFinding[] = []

  checkIdbTxAutoCommit(ts, sf, findings)
  checkSwSplitBrain(ts, sf, findings)
  checkIdbMissingVersionChange(ts, sf, findings)
  checkCrossTabAuthResurrection(ts, sf, findings)

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: findings.some((f) => f.level === "model-checked") ? "model-checked" : "static-ir-proved",
    findings,
    receipts: [],
    trustBoundary: TRUST_BOUNDARY,
  }
}
