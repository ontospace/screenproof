import { filterAsync, someAsync } from "../../../lang/ts/async"
import type { Expression, JsxOpeningLikeElement, Node, SourceFile } from "../../../lang/ts"
import type { EngineReceipt, ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import { blurScenario, handler, imeScenario, jsxOwner, portalScenario, shadowScenario, submitScenario, within } from "./event-model"
import { historyScenario, navigation } from "./history-model"
import type { ConcurrencySmtOptions } from "./interleaving-z3"
import { certify, emptyEvidence, exploreSchedules, incomplete, observedLevel, type ModelFinding, type Scenario } from "./model-check"
import { isTransport } from "./network"
import { componentScope } from "./runtime-values"
import { ownNodes, sourceModel, type SourceModel } from "./source"

export type EventLoopFindingCode =
  | "blur-unmounts-click"
  | "double-submit-before-commit"
  | "portal-synthetic-bubble"
  | "shadow-dom-retargeting"
  | "ime-uncomposition-guarded-input"
  | "url-sync-back-button-trap"

export interface EventLoopFinding extends Omit<ModelFinding<EventLoopFindingCode>, "trace"> {
  readonly trace?: readonly string[]
}
export interface EventLoopOptions extends ConcurrencySmtOptions {
  readonly fileName?: string
  readonly sourceFile?: SourceFile
  readonly usesShadowDom?: boolean
}
export interface EventLoopReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checkedModels: number
  readonly findings: readonly EventLoopFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Browser event ordering and JSX mount predicates",
    reason:
      "The model executes local callback bodies for a focus transfer, up to two submit dispatches, a React portal click, an open-shadow composed click, representative IME input and one Back operation.",
    mitigation: "Test external handlers, closed shadow roots, and application-specific event sources in browser integration tests.",
  },
]

const OBLIGATIONS: Record<EventLoopFindingCode, string> = {
  "blur-unmounts-click": "A pre-click blur and React commit preserve the originally mounted click target",
  "double-submit-before-commit": "A second dispatch cannot send a mutating request while the first remains in flight",
  "portal-synthetic-bubble": "A portal click cannot reach an unintended ancestor action",
  "shadow-dom-retargeting": "The listener does not inspect the shadow host in place of the originating element",
  "ime-uncomposition-guarded-input": "The controlled field preserves composing text",
  "url-sync-back-button-trap": "Back navigation does not trigger a history push from the route synchronization effect",
}

export const verifyEventLoop = async function (source: string, opts: EventLoopOptions = {}, shared?: SourceModel): Promise<EventLoopReport> {
  const fileName = opts.fileName ?? "component.tsx"
  const text = opts.sourceFile?.text ?? source
  const evidence = emptyEvidence<EventLoopFindingCode>()
  const ts = shared?.ts ?? (await loadTypeScript())
  if (!ts) for (const code of Object.keys(OBLIGATIONS) as EventLoopFindingCode[]) incomplete(evidence, fileName, code, 1, "TypeScript compiler is unavailable.")
  if (ts) {
    const model = shared ?? (await sourceModel(ts, fileName, text))
    const liveCalls = await filterAsync(model.calls, model.reachable)
    const elements = await filterAsync(
      model.nodes.filter((node): node is JsxOpeningLikeElement => ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)),
      model.reachable
    )
    const check = async (code: EventLoopFindingCode, node: Node, create: () => Scenario | Promise<Scenario>, bound: string) =>
      certify(evidence, await exploreSchedules(create, opts.signal), { code, line: model.line(node), property: OBLIGATIONS[code], bound }, { fileName, source: text })
    const hasCall = async function (expr: Expression, pred: (name: string) => boolean, visited = new Set<Node>()): Promise<boolean> {
      const fn = await model.fn(expr)
      if (!fn || visited.has(fn)) return false
      visited.add(fn)
      return await someAsync(
        await ownNodes(model, fn),
        async (n) =>
          ts!.isCallExpression(n) && (pred((await model.api(n.expression)) ?? n.expression.getText().split(".").at(-1) ?? "") || (await hasCall(n.expression, pred, visited)))
      )
    }
    const clickTargets = elements.filter((element) => handler(model, element, "onClick") !== undefined)
    for (const element of elements) {
      const blur = handler(model, element, "onBlur")
      const submit = handler(model, element, "onSubmit") ?? handler(model, element, "onClick")
      const change = handler(model, element, "onChange")
      const value = handler(model, element, "value")
      if (blur) {
        const owner = componentScope(model, element)
        for (const click of clickTargets.filter((n) => owner === componentScope(model, n))) {
          await check("blur-unmounts-click", element, async () => await blurScenario(model, element, click, blur), "Pointer down, focus transfer and one React commit")
        }
      }
      if (submit && (await hasCall(submit, isTransport)))
        await check("double-submit-before-commit", submit, async () => await submitScenario(model, element, submit), "Two handler dispatches and represented commit ordering")
      if ((element.tagName.getText() === "input" || element.tagName.getText() === "textarea") && change && value) {
        for (const text of [" aAz ", "éß", "a\u0301"])
          await check("ime-uncomposition-guarded-input", change, async () => await imeScenario(model, element, change, value, text), `Composing text ${JSON.stringify(text)}`)
      }
    }
    for (const call of liveCalls) {
      const name = await model.api(call.expression)
      if (name === "reactDOM.createPortal" && call.arguments[0]) {
        const root = call.arguments[0]
        const ancestors = clickTargets.filter((el) => within(call, jsxOwner(model, el))).sort((a, b) => b.pos - a.pos)
        const outerHandlers = ancestors.flatMap((el) => handler(model, el, "onClick") ?? [])
        if (outerHandlers.length > 0) {
          const candidates = elements.filter((el) => within(el, root))
          const leaves = candidates.filter((el) => !candidates.some((other) => other !== el && within(other, jsxOwner(model, el))))
          if (leaves.length === 0) incomplete(evidence, fileName, "portal-synthetic-bubble", model.line(call), "Cannot resolve the JSX click targets inside the portal.")
          for (const target of leaves) {
            const inner = candidates.filter((el) => within(target, jsxOwner(model, el))).sort((a, b) => b.pos - a.pos)
            const handlers = inner.flatMap((el) => handler(model, el, "onClick") ?? [])
            await check("portal-synthetic-bubble", target, async () => await portalScenario(model, target, handlers, outerHandlers), "One click in a separate portal DOM container")
          }
        }
      }
      if (
        (name === "react.useEffect" || name === "react.useLayoutEffect") &&
        call.arguments[0] &&
        (await hasCall(call.arguments[0], navigation)) &&
        (await someAsync(liveCalls, async (c) => (await model.api(c.expression)) === "router.useSearchParams" || c.expression.getText() === "URLSearchParams"))
      ) {
        await check("url-sync-back-button-trap", call, async () => await historyScenario(model, call), "One route change and up to two Back navigations")
      }
      if (!ts.isPropertyAccessExpression(call.expression) || call.expression.name.text !== "addEventListener") continue
      const listener = call.arguments[1]
      if (!listener || !(await model.fn(listener))) continue
      const receiver = await model.expression(call.expression.expression)
      const inside = ts.isCallExpression(receiver) && ts.isPropertyAccessExpression(receiver.expression) && receiver.expression.name.text === "attachShadow"
      const usesShadow = opts.usesShadowDom === true || liveCalls.some((site) => ts!.isPropertyAccessExpression(site.expression) && site.expression.name.text === "attachShadow")
      if (inside || usesShadow)
        await check(
          "shadow-dom-retargeting",
          listener,
          async () => await shadowScenario(model, listener, !inside),
          inside ? "Listener inside the originating shadow root" : "One composed event from inside an open root"
        )
    }
    if (opts.usesShadowDom === true) {
      for (const element of clickTargets) {
        const listener = handler(model, element, "onClick")!
        await check("shadow-dom-retargeting", listener, async () => await shadowScenario(model, listener, true), "One composed event from inside an open root")
      }
    }
  }
  const findings = evidence.findings.map<EventLoopFinding>(({ trace, ...f }) => ({ ...f, ...(trace ? { trace: trace.map((s) => s.label) } : {}) }))
  return {
    ok: findings.length === 0 && evidence.incomplete.length === 0,
    proofLevel: observedLevel(evidence),
    checkedModels: evidence.checked,
    findings,
    incomplete: evidence.incomplete,
    proved: evidence.proved,
    receipts: evidence.receipts,
    trustBoundary: TRUST_BOUNDARY,
  }
}
