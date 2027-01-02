import { filterAsync, someAsync } from "../../../lang/ts/async"
import type { Expression, SourceFile } from "../../../lang/ts"
import type { EngineReceipt, ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import { idbTransactionScenario, idbVersionScenario, TRANSACTION_CODE, UPGRADE_CODE } from "./idb-model"
import type { ConcurrencySmtOptions } from "./interleaving-z3"
import { certify, emptyEvidence, exploreSchedules, incomplete, observedLevel, type ModelFinding, type Scenario } from "./model-check"
import { ownNodes, sourceModel, type SourceModel } from "./source"
import { authScenario, AUTH_CODE, authKey, serviceWorkerScenario, SW_CODE, type LogoutSite } from "./tab-model"

export type SwMultitabFindingCode = typeof TRANSACTION_CODE | typeof UPGRADE_CODE | typeof SW_CODE | typeof AUTH_CODE
export interface SwMultitabFinding extends Omit<ModelFinding<SwMultitabFindingCode>, "trace"> {
  readonly trace?: readonly string[]
}
export interface SwMultitabOptions extends ConcurrencySmtOptions {
  readonly fileName?: string
  readonly sourceFile?: SourceFile
}
export interface SwMultitabReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly sitesChecked: number
  readonly findings: readonly SwMultitabFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Browser resources and deployment",
    reason:
      "IndexedDB models one old connection and one upgrade, or active transactions with task boundaries. Service Worker models one older page relying on a named cache. Auth models one overlapping refresh and logout for the same shared storage key.",
    mitigation: "Exercise deployed cache names, storage listeners, non-local wrapper APIs and background workers in the browser.",
  },
]

const PROPERTIES: Record<SwMultitabFindingCode, string> = {
  [TRANSACTION_CODE]: "IndexedDB operations only use an active transaction",
  [UPGRADE_CODE]: "The selected prior connection closes on a versionchange event",
  [SW_CODE]: "The previous page can still read chunks from its old cache when a new worker takes control",
  [AUTH_CODE]: "An overlapping stale refresh cannot restore the cleared shared storage key",
}

export const verifySwMultitab = async function (source: string, opts: SwMultitabOptions = {}, shared?: SourceModel): Promise<SwMultitabReport> {
  const fileName = opts.fileName ?? "sw.ts"
  const text = opts.sourceFile?.text ?? source
  const evidence = emptyEvidence<SwMultitabFindingCode>()
  const ts = shared?.ts ?? (await loadTypeScript())
  if (!ts) for (const code of Object.keys(PROPERTIES) as SwMultitabFindingCode[]) incomplete(evidence, fileName, code, 1, "TypeScript compiler is unavailable.")
  if (ts) {
    const model = shared ?? (await sourceModel(ts, fileName, text))
    const calls = await filterAsync(model.calls, model.reachable)
    const check = async (code: SwMultitabFindingCode, line: number, create: () => Scenario | Promise<Scenario>, bound: string) =>
      certify(evidence, await exploreSchedules(create, opts.signal), { code, line, property: PROPERTIES[code], bound }, { fileName, source: text })
    const phases = new Map<string, Expression[]>()
    const cacheKeys = new Set<string>()
    const logout: LogoutSite[] = []
    for (const call of calls) {
      const api = await model.api(call.expression)
      if (api === "indexedDB.open" || api === "idb.openDB") {
        await check(UPGRADE_CODE, model.line(call), async () => idbVersionScenario(model, call), "Two connections and one version upgrade")
      }
      if (api === "caches.delete" && call.arguments[0]) {
        const arg = await model.expression(call.arguments[0])
        if (ts.isStringLiteralLike(arg)) cacheKeys.add(arg.text)
      }
      if (api === "addEventListener" && call.arguments[0] && call.arguments[1]) {
        const event = await model.expression(call.arguments[0])
        if (ts.isStringLiteralLike(event)) {
          if (event.text === "activate" || event.text === "install") {
            const current = phases.get(event.text) ?? []
            current.push(call.arguments[1])
            phases.set(event.text, current)
          }
          if (event.text === "storage") logout.push({ node: call, callback: call.arguments[1], delivered: true })
        }
      }
      if (ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "addEventListener" && call.arguments[0] && call.arguments[1]) {
        const receiver = await model.expression(call.expression.expression)
        const event = await model.expression(call.arguments[0])
        if (ts.isNewExpression(receiver) && (await model.api(receiver.expression)) === "BroadcastChannel" && ts.isStringLiteralLike(event) && event.text === "message") {
          logout.push({ node: call, callback: call.arguments[1], delivered: true })
        }
      }
    }
    for (const node of model.nodes) {
      if (
        !ts.isBinaryExpression(node) ||
        node.operatorToken.kind !== ts.SyntaxKind.EqualsToken ||
        !ts.isPropertyAccessExpression(node.left) ||
        node.left.name.text !== "onmessage" ||
        !(await model.reachable(node))
      )
        continue
      const receiver = await model.expression(node.left.expression)
      if (ts.isNewExpression(receiver) && (await model.api(receiver.expression)) === "BroadcastChannel") logout.push({ node, callback: node.right, delivered: true })
    }
    const install = phases.get("install") ?? []
    const activate = phases.get("activate") ?? []
    for (const start of install)
      for (const next of activate) {
        if (!(await someAsync(calls, async (c) => (await model.api(c.expression)) === "caches.delete"))) continue
        if (cacheKeys.size === 0) {
          incomplete(evidence, fileName, SW_CODE, model.line(next), "Cannot identify a previous-version cache for the dynamic deletion.")
        } else {
          for (const cache of cacheKeys)
            await check(
              SW_CODE,
              model.line(next),
              async () => serviceWorkerScenario(model, start, next, cache),
              `Two tabs with a previous page served by cache ${JSON.stringify(cache)}`
            )
        }
      }
    for (const fn of await filterAsync(model.functions, model.reachable)) {
      const operations = (await ownNodes(model, fn)).filter(ts.isCallExpression)
      const transactions = await filterAsync(operations, async (call) => {
        if (!ts.isPropertyAccessExpression(call.expression) || call.expression.name.text !== "transaction") return false
        const mode = call.arguments[1] ? await model.expression(call.arguments[1]) : undefined
        if (mode && ts.isStringLiteralLike(mode) && !["readonly", "readwrite", "versionchange"].includes(mode.text)) return false
        return true
      })
      if (transactions.length > 0)
        await check(
          TRANSACTION_CODE,
          model.line(fn),
          async () => await idbTransactionScenario(model, fn, transactions),
          "One callback, represented awaits, and asynchronous transaction auto-commit"
        )
      if (await someAsync(logout, async (site) => (await model.fn(site.callback)) === fn)) continue
      if (
        await someAsync(operations, async (call) => {
          if ((await model.api(call.expression)) !== "localStorage.removeItem" || !call.arguments[0]) return false
          const key = await model.expression(call.arguments[0])
          return !ts.isStringLiteralLike(key) || authKey(key.text)
        })
      )
        logout.push({ node: fn, callback: fn, delivered: false })
    }
    for (const fn of await filterAsync(model.functions, model.reachable)) {
      const nodes = await ownNodes(model, fn)
      if (!nodes.some(ts.isAwaitExpression)) continue
      if (
        !(await someAsync(nodes.filter(ts.isCallExpression), async (call) => {
          if ((await model.api(call.expression)) !== "localStorage.setItem" || !call.arguments[0]) return false
          const key = await model.expression(call.arguments[0])
          return !ts.isStringLiteralLike(key) || authKey(key.text)
        }))
      )
        continue
      for (const site of logout) await check(AUTH_CODE, model.line(fn), async () => authScenario(model, fn, site), "Two tabs, one outstanding refresh and one logout")
    }
  }
  const findings = evidence.findings.map<SwMultitabFinding>(({ trace, ...f }) => ({ ...f, ...(trace ? { trace: trace.map((s) => s.label) } : {}) }))
  return {
    ok: findings.length === 0 && evidence.incomplete.length === 0,
    proofLevel: observedLevel(evidence),
    sitesChecked: evidence.checked,
    findings,
    incomplete: evidence.incomplete,
    proved: evidence.proved,
    receipts: evidence.receipts,
    trustBoundary: TRUST_BOUNDARY,
  }
}
