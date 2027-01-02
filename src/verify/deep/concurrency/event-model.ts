import { flatMapAsync } from "../../../lang/ts/async"
import type { Expression, JsxAttribute, JsxAttributes, JsxOpeningLikeElement, Node } from "../../../lang/ts"
import { ModelLimit, type Actor, type Observation } from "./model-check"
import { network, NETWORK_METHODS } from "./network"
import { runtime } from "./runtime"
import { ApiValue, JsThrow, ObjectValue, objectProperty, runtimeHeap, truth, UNMODELED, type Eval, type RuntimeContext, type Value } from "./runtime-values"
import type { SourceModel } from "./source"

const throwLimit = function (error: unknown, model: SourceModel, node: Node, label: string): never {
  if (!(error instanceof JsThrow)) throw error
  const name = objectProperty(error.value, "name") ?? (error.value instanceof ObjectValue ? error.value.type : String(error.value))
  throw new ModelLimit(`Cannot evaluate ${label} at line ${model.line(node)}: threw ${String(name)}.`)
}

const evalOrLimit = async function* (model: SourceModel, ctx: RuntimeContext, expr: Expression, label: string): Eval {
  try {
    return yield* ctx.evaluate(expr, ctx.ambientScope(expr))
  } catch (error) {
    return throwLimit(error, model, expr, label)
  }
}

const alwaysExits = function (ts: SourceModel["ts"], stmt: Node): boolean {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return true
  if (ts.isBlock(stmt)) return stmt.statements.some((s) => alwaysExits(ts, s))
  if (ts.isIfStatement(stmt)) return Boolean(stmt.elseStatement && alwaysExits(ts, stmt.thenStatement) && alwaysExits(ts, stmt.elseStatement))
  return false
}

const collectConditionReads = function (ts: SourceModel["ts"], root: Node): { readonly ids: Set<string>; readonly heap: boolean } {
  const ids = new Set<string>()
  let heap = false
  const visit = (n: Node): void => {
    if (ts.isIdentifier(n)) {
      if (ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) return
      ids.add(n.text)
      return
    }
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n) || ts.isCallExpression(n)) heap = true
    ts.forEachChild(n, visit)
  }
  visit(root)
  return { ids, heap }
}

const mutatesCondition = function (ts: SourceModel["ts"], stmt: Node, reads: { readonly ids: Set<string>; readonly heap: boolean }): boolean {
  let dirty = false
  const K = ts.SyntaxKind
  const touches = (target: Node) =>
    (ts.isIdentifier(target) && reads.ids.has(target.text)) || (reads.heap && (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)))
  const visit = (n: Node): void => {
    if (dirty) return
    if (
      (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && reads.ids.has(n.name.text)) ||
      (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment && touches(n.left)) ||
      ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === K.PlusPlusToken || n.operator === K.MinusMinusToken) && touches(n.operand)) ||
      (reads.heap && (ts.isCallExpression(n) || ts.isDeleteExpression(n)))
    ) {
      dirty = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(stmt)
  return dirty
}

export const attribute = function (model: SourceModel, attributes: JsxAttributes, name: string): JsxAttribute | undefined {
  return attributes.properties.find((p): p is JsxAttribute => model.ts.isJsxAttribute(p) && p.name.getText() === name)
}
export const handler = function (model: SourceModel, element: JsxOpeningLikeElement, name: string): Expression | undefined {
  const value = attribute(model, element.attributes, name)?.initializer
  return value && model.ts.isJsxExpression(value) ? value.expression : undefined
}
export const jsxOwner = function (model: SourceModel, element: JsxOpeningLikeElement): Node {
  return model.ts.isJsxOpeningElement(element) ? element.parent : element
}
export const within = function (node: Node, root: Node): boolean {
  return node.pos >= root.pos && node.end <= root.end
}

export interface HookBinding {
  readonly state: string
  readonly setter: string
  readonly initializer: Expression | undefined
}
export const hooksIn = async function (model: SourceModel): Promise<HookBinding[]> {
  const { ts } = model
  return await flatMapAsync(model.calls, async (call) => {
    const api = await model.api(call.expression)
    if (api !== "react.useState" || !ts.isVariableDeclaration(call.parent) || !ts.isArrayBindingPattern(call.parent.name)) return []
    const [state, setter] = call.parent.name.elements
    if (!state || !setter || !ts.isBindingElement(state) || !ts.isBindingElement(setter) || !ts.isIdentifier(state.name!) || !ts.isIdentifier(setter.name!)) return []
    return [{ state: await model.key(state.name!), setter: `ReactState:${call.getStart()}`, initializer: call.arguments[0] }]
  })
}

export const browserEvent = function (
  type: string,
  flags: { readonly contains?: boolean; readonly composing?: boolean; readonly text?: string; readonly retargeted?: boolean } = {}
) {
  const inner = new ObjectValue("inner target", { tagName: "INPUT", nodeName: "INPUT", id: "field", value: flags.text ?? " Àbc ", className: "field" })
  const outer = new ObjectValue("shadow host", { tagName: "HOST-ELEMENT", nodeName: "HOST-ELEMENT", id: "host", className: "host" })
  return new ObjectValue("UIEvent", {
    type,
    target: flags.retargeted ? outer : inner,
    inner,
    currentTarget: new ObjectValue("event receiver"),
    relatedTarget: inner,
    contains: flags.contains ?? true,
    defaultPrevented: false,
    stopped: false,
    isComposing: flags.composing ?? false,
    nativeEvent: new ObjectValue("NativeEvent", { isComposing: flags.composing ?? false }),
  })
}

const record = function (out: Observation[], code: string, node: Node, model: SourceModel, actual: number, message: string, detail: string): void {
  out.push({ code, line: model.line(node), actual, limit: 0, message, detail })
}

export const eventRuntime = async function (model: SourceModel) {
  const heap = runtimeHeap()
  const bindings = await hooksIn(model)
  const state = new Map<string, Value>()
  const queued = new Map<string, Value>()
  const observations: Observation[] = []
  let immediate = false
  let currentEvent: ObjectValue | undefined
  const commit = (): void => {
    for (const [key, value] of queued) state.set(key, value)
    queued.clear()
  }
  const create = function (actor: number, request?: (node: Node, method: string) => void, track?: (recv: Value, key: string, node: Node) => void, effect?: () => void) {
    const net = network({
      onRequest: (operation) => {
        if (operation.method === undefined) throw new ModelLimit("Cannot resolve the HTTP method for the submit handler.")
        if (NETWORK_METHODS.has(operation.method)) request?.(operation.node, operation.method)
      },
    })
    return runtime(
      model,
      heap,
      {
        ...net,
        binding(_node, key) {
          return state.has(key) ? state.get(key) : UNMODELED
        },
        read(recv, key, node, ctx) {
          track?.(recv, key, node)
          if (recv instanceof ObjectValue && recv.type === "UIEvent") {
            if (["preventDefault", "stopPropagation", "composedPath"].includes(key)) return new ApiValue(`UIEvent.${key}`, recv)
          }
          if (recv instanceof ObjectValue && recv.type === "event receiver" && key === "contains") return new ApiValue("eventReceiver.contains", recv)
          if (["inner target", "shadow host"].includes(recv instanceof ObjectValue ? recv.type : "") && key === "matches") return new ApiValue("target.matches", recv)
          return net.read?.(recv, key, node, ctx) ?? UNMODELED
        },
        async *call(api, args, node, ctx) {
          const event = api.receiver instanceof ObjectValue && api.receiver.type === "UIEvent" ? api.receiver : currentEvent
          switch (api.name) {
            case "UIEvent.preventDefault":
              event?.properties.set("defaultPrevented", true)
              return undefined
            case "UIEvent.stopPropagation":
              event?.properties.set("stopped", true)
              return undefined
            case "UIEvent.composedPath":
              return [event?.properties.get("inner")]
            case "eventReceiver.contains":
              return event?.properties.get("contains") === true && args[0] === event.properties.get("inner")
            case "target.matches":
              return typeof args[0] === "string" && (args[0].toUpperCase() === objectProperty(api.receiver, "tagName") || args[0] === `#${objectProperty(api.receiver, "id")}`)
            case "reactDOM.flushSync":
              immediate = true
              try {
                return yield* ctx.invoke(args[0], [], node)
              } finally {
                commit()
                immediate = false
              }
            default: {
              const binding = bindings.find((b) => b.setter === api.name)
              const ambientKey = /^set[A-Z]/.test(api.name) ? `ambient:${api.name[3]?.toLowerCase()}${api.name.slice(4)}` : undefined
              const key = binding?.state ?? ambientKey
              if (key !== undefined) {
                let next = args[0]
                if (next instanceof ObjectValue && next.type === "UIEvent") throw new ModelLimit("Cannot assign an event object as controlled state.")
                if (args[0] && typeof args[0] === "object" && "fn" in args[0]) {
                  const old = state.get(key) ?? (binding?.initializer ? yield* ctx.evaluate(binding.initializer, ctx.ambientScope(node)) : undefined)
                  next = yield* ctx.invoke(args[0], [old], node)
                }
                queued.set(key, next)
                if (immediate) commit()
                effect?.()
                return undefined
              }
              const result = net.call(api, args, node, ctx)
              if (result !== UNMODELED) return result
              // An opaque UI sink can perform an action. It cannot certify stoppage or prevention.
              if (effect && !args.some((arg) => arg instanceof ObjectValue && arg.type === "UIEvent")) {
                effect()
                return undefined
              }
              return UNMODELED
            }
          }
        },
      },
      actor
    )
  }
  const send = async function* (ctx: RuntimeContext, expression: Expression, event: ObjectValue): Eval {
    const old = currentEvent
    currentEvent = event
    try {
      const fn = yield* ctx.evaluate(expression, ctx.ambientScope(expression))
      if (fn instanceof ApiValue && fn.name === expression.getText()) {
        // Event-handler props supplied by the caller are not a local implementation.
        throw new ModelLimit(`Cannot inspect event handler ${fn.name} at line ${model.line(expression)}.`)
      }
      return yield* ctx.invoke(fn, [event], expression)
    } catch (error) {
      if (error instanceof JsThrow) return undefined
      throw error
    } finally {
      currentEvent = old
    }
  }
  const sync = async (ctx: RuntimeContext, expression: Expression, event: ObjectValue): Promise<void> => {
    // Browser dispatch visits the next listener without waiting for promises.
    await send(ctx, expression, event).next()
  }
  return { create, observations, commit, send, sync, state }
}

const isMounted = async function* (model: SourceModel, ctx: RuntimeContext, element: Node): Eval<boolean> {
  const { ts } = model
  let child = element
  for (let parent = element.parent; parent && !ts.isFunctionLike(parent); parent = parent.parent) {
    if (ts.isConditionalExpression(parent) && (child === parent.whenTrue || child === parent.whenFalse)) {
      const branch = truth(yield* evalOrLimit(model, ctx, parent.condition, "mount condition"))
      if (branch !== (child === parent.whenTrue)) return false
    }
    if (ts.isBinaryExpression(parent) && parent.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && child === parent.right) {
      if (!truth(yield* evalOrLimit(model, ctx, parent.left, "mount guard"))) return false
    }
    if (ts.isIfStatement(parent) && (child === parent.thenStatement || child === parent.elseStatement)) {
      const branch = truth(yield* evalOrLimit(model, ctx, parent.expression, "mount branch guard"))
      if (branch !== (child === parent.thenStatement)) return false
    }
    if (ts.isBlock(parent)) {
      const idx = parent.statements.indexOf(child as import("../../../lang/ts").Statement)
      for (let i = 0; i < idx; i++) {
        const stmt = parent.statements[i]!
        if (!ts.isIfStatement(stmt)) continue
        const exitOnTrue = alwaysExits(ts, stmt.thenStatement) && !stmt.elseStatement
        const exitOnFalse = Boolean(stmt.elseStatement && alwaysExits(ts, stmt.elseStatement))
        if (!exitOnTrue && !exitOnFalse) continue
        const reads = collectConditionReads(ts, stmt.expression)
        const between = parent.statements.slice(i + 1, idx)
        if (between.some((s) => mutatesCondition(ts, s, reads))) continue
        if (exitOnFalse && mutatesCondition(ts, stmt.thenStatement, reads)) continue
        const val = truth(yield* evalOrLimit(model, ctx, stmt.expression, "early-return mount guard"))
        if (exitOnTrue ? val : !val) return false
      }
    }
    child = parent
  }
  return true
}

export const blurScenario = async function (model: SourceModel, focus: JsxOpeningLikeElement, click: JsxOpeningLikeElement, blur: Expression) {
  const ui = await eventRuntime(model)
  const ctx = ui.create(0)
  const down = handler(model, click, "onMouseDown") ?? handler(model, click, "onPointerDown")
  const event = browserEvent("pointerdown")
  let mounted = false
  let blurRan = false
  let clicked = false
  const actors: Actor[] = [
    {
      name: "Pointer down on click target",
      channel: "tab",
      async *run() {
        mounted = yield* isMounted(model, ctx, jsxOwner(model, click))
        if (!mounted) return
        if (down) await ui.sync(ctx, down, event)
        clicked = true
      },
    },
    {
      name: "Focus moves before click",
      channel: "tab",
      initiallyEnabled: () => clicked,
      async run() {
        if (event.properties.get("defaultPrevented") !== true) {
          const contains = within(jsxOwner(model, click), jsxOwner(model, focus))
          await ui.sync(ctx, blur, browserEvent("blur", { contains }))
        }
        blurRan = true
      },
    },
    {
      name: "React commits and browser dispatches click",
      channel: "tab",
      initiallyEnabled: () => blurRan,
      async *run() {
        ui.commit()
        const remains = yield* isMounted(model, ctx, jsxOwner(model, click))
        record(
          ui.observations,
          "blur-unmounts-click",
          focus,
          model,
          Number(!remains),
          "The blur handler removes the click target before click dispatch.",
          remains ? "The click target stays mounted." : "Pointerdown occurred on an element removed by the blur commit."
        )
      },
    },
  ]
  return { actors, observations: ui.observations }
}

export const submitScenario = async function (model: SourceModel, element: JsxOpeningLikeElement, submit: Expression) {
  const ui = await eventRuntime(model)
  const posted = new Set<number>()
  const disabled = handler(model, element, "disabled")
  let firstDispatched = false
  let firstFinished = false
  let scheduledCommit = false
  const request = (actor: number, node: Node, method: string): void => {
    posted.add(actor)
    record(
      ui.observations,
      "double-submit-before-commit",
      node,
      model,
      Number(posted.size > 1),
      "Two invocations dispatch a mutating request before the first completes.",
      posted.size > 1 ? `Both submit handlers reach ${method} while the first request is still pending.` : `Only one invocation has reached ${method}.`
    )
  }
  const actors: Actor[] = [0, 1].map((index) => {
    const ctx = ui.create(index, (node, method) => request(index, node, method))
    return {
      name: `Submit #${index + 1} dispatched`,
      channel: "tab",
      initiallyEnabled: () => index === 0 || (firstDispatched && !firstFinished),
      async *run() {
        if (disabled && truth(yield* evalOrLimit(model, ctx, disabled, "disabled prop"))) return
        if (index === 0) firstDispatched = true
        yield* ui.send(ctx, submit, browserEvent("submit"))
        if (index === 0) firstFinished = true
      },
    }
  })
  actors.push({
    name: "React commits the pending render",
    channel: "tab",
    initiallyEnabled: () => firstDispatched && !scheduledCommit,
    run() {
      ui.commit()
      scheduledCommit = true
    },
  })
  return { actors, observations: ui.observations }
}

export const portalScenario = async function (model: SourceModel, origin: Node, inner: readonly Expression[], ancestors: readonly Expression[]) {
  const ui = await eventRuntime(model)
  const event = browserEvent("click", { contains: false })
  let effect = false
  const ctx = ui.create(0, undefined, undefined, () => {
    effect = true
  })
  const actors: Actor[] = [
    {
      name: "Click in the portal's separate DOM container",
      channel: "tab",
      async *run() {
        for (const local of inner) {
          await ui.sync(ctx, local, event)
          if (event.properties.get("stopped") === true) break
        }
        for (const ancestor of ancestors) {
          if (event.properties.get("stopped") === true) break
          effect = false
          const fn = yield* evalOrLimit(model, ctx, ancestor, "ancestor handler")
          if (fn instanceof ApiValue) effect = true
          else await ui.sync(ctx, ancestor, event)
          if (effect) break
        }
        record(
          ui.observations,
          "portal-synthetic-bubble",
          origin,
          model,
          Number(effect && event.properties.get("stopped") !== true),
          "A React ancestor acts on the portal click across its DOM boundary.",
          effect ? "The portal click reaches an ancestor action." : "No ancestor action follows the portal click."
        )
      },
    },
  ]
  return { actors, observations: ui.observations }
}

export const shadowScenario = async function (model: SourceModel, listener: Expression, outside: boolean) {
  const ui = await eventRuntime(model)
  const readProperties = new Set(["tagName", "nodeName", "id", "matches", "closest", "classList", "className"])
  const event = browserEvent("click", { retargeted: outside })
  let reads = 0
  const ctx = ui.create(
    0,
    undefined,
    (receive, key, node) => {
      const type = receive instanceof ObjectValue ? receive.type : undefined
      if ((type !== "shadow host" && type !== "inner target") || !readProperties.has(key)) return
      reads++
      record(
        ui.observations,
        "shadow-dom-retargeting",
        node,
        model,
        Number(type === "shadow host"),
        "An external listener reads the retargeted shadow host instead of the originating element.",
        `${key} is read from the ${type}.`
      )
    },
    () => {}
  )
  const actors: Actor[] = [
    {
      name: outside ? "Composed click crosses an open shadow boundary" : "Click is delivered inside its shadow root",
      channel: "tab",
      async run() {
        await ui.sync(ctx, listener, event)
        if (reads === 0)
          record(ui.observations, "shadow-dom-retargeting", listener, model, 0, "The listener does not read the retargeted element.", "No target property read was reached.")
      },
    },
  ]
  return { actors, observations: ui.observations }
}

export const imeScenario = async function (model: SourceModel, element: JsxOpeningLikeElement, change: Expression, value: Expression, text: string) {
  const ui = await eventRuntime(model)
  const ctx = ui.create(0)
  let active = false
  const begin = handler(model, element, "onCompositionStart")
  const actors: Actor[] = [
    {
      name: "Composition starts",
      channel: "tab",
      async run() {
        if (begin) await ui.sync(ctx, begin, browserEvent("compositionstart", { composing: true, text }))
        ui.commit()
        active = true
      },
    },
    {
      name: "Controlled input change during composition",
      channel: "tab",
      initiallyEnabled: () => active,
      async *run() {
        if (!(yield* isMounted(model, ctx, jsxOwner(model, element)))) return
        const prior = yield* evalOrLimit(model, ctx, value, "controlled value")
        await ui.sync(ctx, change, browserEvent("input", { composing: true, text }))
        ui.commit()
        const next = yield* evalOrLimit(model, ctx, value, "controlled value")
        const transforms = typeof next === "string" && next !== prior && next !== text
        record(
          ui.observations,
          "ime-uncomposition-guarded-input",
          change,
          model,
          Number(transforms),
          "The controlled input commits transformed text during IME composition.",
          transforms ? `Composing text ${JSON.stringify(text)} is replaced with ${JSON.stringify(next)}.` : "No transformed text is committed during this composition."
        )
      },
    },
  ]
  return { actors, observations: ui.observations }
}
