import { mapAsync, someAsync } from "../lang/ts/async"
import type { DataflowProgram } from "./ts-dataflow"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"
import { createReactiveBindings, walkReactiveAst, type ReactiveBindings, type ReactiveFramework } from "./symbolic-reactive-bindings"
import { makeReactiveLowerer } from "./symbolic-reactive-lower"
import { atom, opaque, type ReactiveCallback, type ReactiveCell, type ReactiveFunction, type ReactiveProgram, type Term } from "./symbolic-reactive-program"
import { SVELTE_MACROS, VUE_MACROS } from "./symbolic-reactive-macros"

type Decl = import("../lang/ts").VariableDeclaration | import("../lang/ts").PropertyDeclaration
type Call = import("../lang/ts").CallExpression
interface ReadSlot {
  readonly id: string
  readonly subject: string
  readonly access: "invoke" | "value" | "direct" | "proxy"
  readonly initial: TsExpression | undefined
  readonly mode: ReactiveCell["mode"]
  readonly stringInputs?: boolean
  readonly referenceRule?: ReactiveCell["referenceRule"]
}

const OPTIONS = {
  vue: {
    cells: new Map([
      ["ref", "value"],
      ["shallowRef", "value"],
      ["reactive", "proxy"],
    ] as const),
    computed: new Set(["computed"]),
    effects: new Set(["watch", "watchEffect", "watchPostEffect", "watchSyncEffect"]),
  },
  solid: { cells: new Map([["createSignal", "invoke"]] as const), computed: new Set(["createMemo"]), effects: new Set(["createEffect", "createRenderEffect", "createComputed"]) },
  svelte: {
    cells: new Map([
      ["$state", "direct"],
      ["$state.raw", "direct"],
      ["$state.frozen", "direct"],
    ] as const),
    computed: new Set(["$derived", "$derived.by"]),
    effects: new Set(["$effect", "$effect.pre"]),
  },
  angular: {
    cells: new Map([
      ["signal", "invoke"],
      ["model", "invoke"],
      ["model.required", "invoke"],
    ] as const),
    computed: new Set(["computed"]),
    effects: new Set(["effect"]),
  },
  preact: { cells: new Map([["signal", "value"]] as const), computed: new Set(["computed"]), effects: new Set(["effect"]) },
  effect: { cells: new Map([["makeSignal", "value"]] as const), computed: new Set(["makeComputed"]), effects: new Set(["makeEffect"]) },
} satisfies Record<ReactiveFramework, { cells: ReadonlyMap<string, ReadSlot["access"]>; computed: ReadonlySet<string>; effects: ReadonlySet<string> }>

const nearestScope = (ts: TsModule, node: TsNode): TsNode => {
  for (let n = node.parent; n; n = n.parent) {
    if (ts.isFunctionLike(n) || ts.isClassDeclaration(n) || ts.isSourceFile(n)) return n
  }
  return node.getSourceFile()
}

const literalKey = (ts: TsModule, property: TsExpression): string | undefined => (ts.isStringLiteral(property) || ts.isNumericLiteral(property) ? property.text : undefined)

const valuePath = (ts: TsModule, expr: TsExpression): { readonly base: TsExpression; readonly fields: readonly string[] } => {
  const e = unwrapExpr(ts, expr)
  if (ts.isPropertyAccessExpression(e) && !e.questionDotToken && e.expression.kind !== ts.SyntaxKind.ThisKeyword) {
    const parent = valuePath(ts, e.expression)
    return { base: parent.base, fields: [...parent.fields, e.name.text] }
  }
  if (ts.isElementAccessExpression(e) && !e.questionDotToken) {
    const key = literalKey(ts, e.argumentExpression)
    if (key !== undefined) {
      const parent = valuePath(ts, e.expression)
      return { base: parent.base, fields: [...parent.fields, key] }
    }
  }
  return { base: e, fields: [] }
}

const propertyValue = (ts: TsModule, n: TsExpression | undefined, key: string): TsExpression | undefined => {
  if (n === undefined) return undefined
  const expr = unwrapExpr(ts, n)
  if (!ts.isObjectLiteralExpression(expr)) return undefined
  for (const p of [...expr.properties].reverse()) {
    if (ts.isSpreadAssignment(p) || (p.name && ts.isComputedPropertyName(p.name))) return undefined
    if (!p.name || !(ts.isStringLiteral(p.name) || ts.isIdentifier(p.name) || ts.isNumericLiteral(p.name)) || p.name.text !== key) continue
    return ts.isPropertyAssignment(p) ? p.initializer : ts.isShorthandPropertyAssignment(p) ? p.name : undefined
  }
  return undefined
}

const bindingKey = async (bindings: ReactiveBindings, expr: TsExpression): Promise<string | undefined> => {
  if (bindings.ts.isShorthandPropertyAssignment(expr.parent) && expr.parent.name === expr) {
    const name = (await bindings.program.checker.getShorthandAssignmentValueSymbol(expr.parent))?.valueDeclaration
    if (name && bindings.ts.isVariableDeclaration(name)) return await bindings.key(name.name)
  }
  return await bindings.key(expr)
}

const findBound = async <T>(bindings: ReactiveBindings, expr: TsExpression, table: ReadonlyMap<string, T>): Promise<T | undefined> => {
  const seen = new Set<TsNode>()
  for (let n: TsExpression | undefined = expr; n !== undefined && !seen.has(n); n = await bindings.constant(n)) {
    const u = unwrapExpr(bindings.ts, n)
    seen.add(n)
    const key = await bindingKey(bindings, u)
    if (key === undefined) return undefined
    const found = table.get(key)
    if (found !== undefined) return found
  }
  return undefined
}

const watchSource = async (
  ctx: ReactiveBindings,
  source: TsExpression | undefined,
  slots: ReadonlyMap<string, ReadSlot>,
  derivedIds: ReadonlyMap<string, string>,
  linkedRef: (expr: TsExpression) => string | undefined | Promise<string | undefined>,
  lower: ReturnType<typeof makeReactiveLowerer>
): Promise<Term> => {
  const { ts } = ctx
  if (!source) return opaque("Missing Vue watch source")
  const n = unwrapExpr(ts, source)
  if (ts.isArrayLiteralExpression(n))
    return {
      kind: "record",
      array: true,
      fields: await mapAsync(n.elements, async (el, i) => ({ key: String(i), value: await watchSource(ctx, el, slots, derivedIds, linkedRef, lower) })),
    }
  const linked = await linkedRef(n)
  if (linked !== undefined) return { kind: "signal", id: linked }
  const item = await findBound(ctx, n, slots)
  if (item?.access === "value") return { kind: "signal", id: item.id }
  const id = await findBound(ctx, n, derivedIds)
  if (id !== undefined) return { kind: "derive", id }
  const callback = await ctx.callback(n)
  return callback !== undefined ? { kind: "call", fn: await lower.lowerFunction(callback), args: [] } : opaque("Dynamic Vue watch source")
}

export const lowerReactiveProgram = async (
  ts: TsModule,
  sf: TsSourceFile,
  framework: ReactiveFramework,
  sfcAuto = false,
  implicitApis: ReadonlySet<string> = new Set(),
  reusable?: DataflowProgram
): Promise<ReactiveProgram> => {
  const ctx = await createReactiveBindings(ts, sf, framework, framework === "svelte" ? SVELTE_MACROS : framework === "vue" && sfcAuto ? VUE_MACROS : implicitApis, reusable)
  const spec = OPTIONS[framework]
  const slots = new Map<string, ReadSlot>()
  const setters = new Map<string, string>()
  const derivedIds = new Map<string, string>()
  const derivedCalls = new Map<Call, string>()
  const derivedNames = new Map<string, string>()
  const aliases = new Map<string, { readonly base: TsExpression; readonly fields: readonly string[] }>()
  const cells = new Map<string, ReactiveCell>()
  const derived = new Map<string, ReactiveFunction>()
  const outsideWrites = new Set<string>()
  const props = new Set<string>()
  const reactivityRefs = new Map<string, { readonly source: TsExpression; readonly prop: string }>()
  const shared = new Map<string, Term>()
  const sharedInitializers = new Map<string, TsExpression | undefined>()
  const external = new Map<string, "boolean" | "number" | "string" | "unknown">()
  const onPushField = async (node: Decl): Promise<boolean> => {
    if (framework !== "angular" || !ts.isPropertyDeclaration(node) || !ts.isClassDeclaration(node.parent)) return false
    for (const dec of ts.getDecorators(node.parent) ?? []) {
      const expr = unwrapExpr(ts, dec.expression)
      if (!ts.isCallExpression(expr) || (await ctx.api(expr.expression)) !== "Component") continue
      const method = propertyValue(ts, expr.arguments[0], "changeDetection")
      if (method && ts.isPropertyAccessExpression(method) && method.name.text === "OnPush" && (await ctx.api(method.expression)) === "ChangeDetectionStrategy") return true
      if (method && ts.isPropertyAccessExpression(method) && (await ctx.api(method)) === "OnPush") return true
    }
    return false
  }
  const record = async (n: Decl): Promise<void> => {
    const onPush = await onPushField(n)
    if (onPush && ts.isPropertyDeclaration(n)) {
      const input = await someAsync(ts.getDecorators(n) ?? [], async (d) => ts.isCallExpression(d.expression) && (await ctx.api(d.expression.expression)) === "Input")
      const id = await ctx.key(n.name)
      if (input && id !== undefined) {
        slots.set(id, { id, subject: n.name.getText(), access: "direct", initial: n.initializer, mode: "object-is", referenceRule: "angular-input" })
      }
    }
    if (!n.initializer) return
    const init = unwrapExpr(ts, n.initializer)
    if (!ts.isCallExpression(init)) {
      if (ts.isVariableDeclaration(n) && ts.isObjectBindingPattern(n.name) && ts.isVariableDeclarationList(n.parent) && (n.parent.flags & ts.NodeFlags.Const) !== 0) {
        for (const el of n.name.elements) {
          const key = await ctx.key(el.name!)
          const prop = el.propertyName ?? el.name!
          if (key !== undefined && (ts.isIdentifier(prop) || ts.isStringLiteral(prop)) && !el.dotDotDotToken && !el.initializer)
            aliases.set(key, { base: init, fields: [prop.text] })
        }
      }
      return
    }
    const api = await ctx.api(init.expression)
    if (!api) return
    const access = (spec.cells as ReadonlyMap<string, ReadSlot["access"]>).get(api)
    const bind = ts.isArrayBindingPattern(n.name) && framework === "solid" ? n.name.elements[0] : undefined
    const binding = bind && ts.isBindingElement(bind) ? bind.name! : n.name
    const id = await ctx.key(binding)
    if (id && access !== undefined) {
      const eq = propertyValue(ts, init.arguments[1], "equals") ?? propertyValue(ts, init.arguments[1], "equal")
      const mode =
        framework === "solid" && eq?.kind === ts.SyntaxKind.FalseKeyword
          ? "always"
          : framework === "solid" || framework === "svelte" || framework === "preact"
            ? "strict"
            : "object-is"
      const referenceRule = api === "$state.raw" ? "svelte-raw" : onPush ? "angular-signal" : undefined
      const argType = init.typeArguments?.[0]
      const type = argType && (await ctx.program.checker.getTypeFromTypeNode(argType))
      const stringInputs =
        framework === "vue" &&
        (type ? (type.isUnion() ? type.types : [type]).some((t) => (t.flags & ts.TypeFlags.String) !== 0) : !!init.arguments[0] && ts.isStringLiteralLike(init.arguments[0]))
      slots.set(id, { id, subject: binding.getText(), access, initial: init.arguments[0], mode, stringInputs, ...(referenceRule !== undefined ? { referenceRule } : {}) })
      if (init.arguments[1] !== undefined && (framework === "angular" || framework === "solid") && !(framework === "solid" && eq?.kind === ts.SyntaxKind.FalseKeyword)) {
        const opt = unwrapExpr(ts, init.arguments[1])
        if (eq !== undefined || !ts.isObjectLiteralExpression(opt) || opt.properties.some((p) => ts.isSpreadAssignment(p) || (!!p.name && ts.isComputedPropertyName(p.name)))) {
          external.set(`comparator:${id}`, "unknown")
        }
      }
      if (ts.isArrayBindingPattern(n.name)) {
        const setter = n.name.elements[1]
        const setterId = setter && ts.isBindingElement(setter) ? await ctx.key(setter.name!) : undefined
        if (setterId !== undefined) setters.set(setterId, id)
      }
    }
    if (id && spec.computed.has(api)) {
      derivedIds.set(id, id)
      derivedNames.set(id, binding.getText())
      derivedCalls.set(init, id)
    }
    if (framework === "vue" && api === "toRefs" && init.arguments[0] !== undefined && ts.isObjectBindingPattern(n.name)) {
      for (const el of n.name.elements) {
        const k = await ctx.key(el.name!)
        const property = el.propertyName ?? el.name!
        if (k !== undefined && (ts.isIdentifier(property) || ts.isStringLiteral(property)) && !el.dotDotDotToken && !el.initializer) {
          reactivityRefs.set(k, { source: init.arguments[0], prop: property.text })
        }
      }
    }
    if (api === "defineProps" || api === "$props") {
      if (id !== undefined) props.add(id)
      if (ts.isObjectBindingPattern(n.name))
        for (const element of n.name.elements) {
          const k = await ctx.key(element.name!)
          if (k !== undefined) props.add(k)
        }
    }
  }
  await walkReactiveAst(ts, ctx.sf, async (n) => {
    if (ts.isVariableDeclaration(n) || ts.isPropertyDeclaration(n)) await record(n)
    if (
      (ts.isPropertyDeclaration(n) && framework === "angular") ||
      (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && ts.isVariableDeclarationList(n.parent) && (n.parent.flags & ts.NodeFlags.Const) === 0)
    ) {
      const id = await ctx.key(n.name)
      if (id !== undefined && !slots.has(id) && !derivedIds.has(id)) sharedInitializers.set(id, n.initializer)
    }
    if (ts.isParameter(n) && ts.isIdentifier(n.name)) {
      const key = await ctx.key(n.name)
      if (key !== undefined && n.name.text === "props") props.add(key)
      if (framework === "angular" && key !== undefined && ts.isParameterPropertyDeclaration(n, n.parent)) sharedInitializers.set(key, undefined)
    }
  })
  const resolvedPath = async (expr: TsExpression): Promise<ReturnType<typeof valuePath>> => {
    const origin = valuePath(ts, expr)
    let base = origin.base
    let fields = [...origin.fields]
    const seen = new Set<TsNode>()
    while (!seen.has(base)) {
      seen.add(base)
      const key = await ctx.key(base)
      const alias = key === undefined ? undefined : aliases.get(key)
      const next = alias?.base ?? (framework !== "svelte" ? await ctx.constant(base) : undefined)
      if (next === undefined || (key !== undefined && slots.has(key))) break
      const unpacked = valuePath(ts, next)
      if (!ts.isIdentifier(unpacked.base) && !ts.isPropertyAccessExpression(unpacked.base)) break
      base = unpacked.base
      fields = [...unpacked.fields, ...(alias?.fields ?? []), ...fields]
    }
    return { base, fields }
  }
  const externalSlot = async (expr: TsExpression): Promise<string | undefined> => {
    const { base, fields } = valuePath(ts, expr)
    const key = await ctx.key(base)
    if (key === undefined) return undefined
    const id = [key, ...fields].join(".")
    const type = await ctx.program.checker.getTypeAtLocation(expr)
    const flags = type.flags
    external.set(id, flags & ts.TypeFlags.BooleanLike ? "boolean" : flags & ts.TypeFlags.NumberLike ? "number" : flags & ts.TypeFlags.StringLike ? "string" : "unknown")
    return id
  }
  const proxyFields = new Map<string, { readonly slot: ReadSlot; readonly fields: readonly string[] }>()
  const slotFor = async (expression: TsExpression): Promise<ReadSlot | undefined> => {
    const n = unwrapExpr(ts, expression)
    if (ts.isCallExpression(n) && n.arguments.length === 0 && !n.questionDotToken) {
      const slot = await findBound(ctx, n.expression, slots)
      return slot?.access === "invoke" ? slot : undefined
    }
    const { base, fields } = await resolvedPath(n)
    const binding = await ctx.key(base)
    const linked = binding !== undefined ? reactivityRefs.get(binding) : undefined
    if (linked !== undefined && fields.length === 1 && fields[0] === "value") {
      const source = await findBound(ctx, linked.source, slots)
      if (source?.access === "proxy") {
        const id = `${source.id}.${linked.prop}`
        proxyFields.set(id, { slot: source, fields: [linked.prop] })
        return { ...source, id, subject: `${source.subject}.${linked.prop}`, access: "value", initial: undefined }
      }
    }
    const slot = await findBound(ctx, base, slots)
    if (!slot && binding !== undefined && props.has(binding) && fields.length > 0 && framework === "vue") {
      const id = [binding, ...fields].join(".")
      if (!cells.has(id)) {
        const origin = await externalSlot(n)
        cells.set(id, { id, subject: n.getText(), initial: origin !== undefined ? { kind: "slot", id: origin } : opaque("Unknown prop initial state"), mode: "object-is" })
      }
      return { id, subject: n.getText(), access: "proxy", initial: undefined, mode: "object-is" }
    }
    if (!slot) return undefined
    if (slot.access === "value" && fields.length === 1 && fields[0] === "value") return slot
    if (slot.access === "direct" && fields.length === 0) return slot
    if (slot.access === "proxy" && fields.length > 0) {
      const id = `${slot.id}.${fields.join(".")}`
      proxyFields.set(id, { slot, fields })
      return { ...slot, id, subject: n.getText(), initial: undefined }
    }
    return undefined
  }
  const read = async (expr: TsExpression): Promise<{ id: string; kind: "signal" | "derive" } | undefined> => {
    const cell = await slotFor(expr)
    if (cell) return { id: cell.id, kind: "signal" }
    if (ts.isCallExpression(expr) && expr.arguments.length === 0 && !expr.questionDotToken && (framework === "solid" || framework === "angular")) {
      const id = await findBound(ctx, expr.expression, derivedIds)
      return id !== undefined ? { id, kind: "derive" } : undefined
    }
    const { base, fields } = await resolvedPath(expr)
    const direct = framework === "svelte" && fields.length === 0
    const ref = (framework === "vue" || framework === "preact" || framework === "effect") && fields.length === 1 && fields[0] === "value"
    const id = direct || ref ? await findBound(ctx, base, derivedIds) : undefined
    return id !== undefined ? { id, kind: "derive" } : undefined
  }
  const write = async (expr: TsExpression): Promise<string | undefined> => (ts.isCallExpression(expr) ? undefined : (await slotFor(expr))?.id)
  const signalCall = async (call: Call): Promise<{ id: string; fnArg: boolean } | undefined> => {
    const e = unwrapExpr(ts, call.expression)
    const setter = await findBound(ctx, e, setters)
    if (setter !== undefined) return { id: setter, fnArg: true }
    if (framework !== "angular" || !ts.isPropertyAccessExpression(e) || (e.name.text !== "set" && e.name.text !== "update")) return undefined
    const slot = await findBound(ctx, e.expression, slots)
    return slot?.access === "invoke" ? { id: slot.id, fnArg: e.name.text === "update" } : undefined
  }
  const lower = makeReactiveLowerer({
    bindings: ctx,
    read,
    write,
    signalCall,
    external: externalSlot,
    shared: async (expr) => {
      if (!ts.isIdentifier(expr) && !(framework === "angular" && ts.isPropertyAccessExpression(expr) && expr.expression.kind === ts.SyntaxKind.ThisKeyword)) return undefined
      const id = await bindingKey(ctx, expr)
      return id !== undefined && sharedInitializers.has(id) ? id : undefined
    },
  })
  for (const [id, init] of sharedInitializers) shared.set(id, init === undefined ? atom(undefined) : await lower.expression(init))
  const callbacks: ReactiveCallback[] = []
  const memoOf = async (call: Call, method: string): Promise<ReactiveFunction> => {
    const argument = call.arguments[0]
    const fn = await ctx.callback(argument)
    if (fn !== undefined) return await lower.lowerFunction(fn)
    if (framework === "vue" && argument !== undefined && ts.isObjectLiteralExpression(argument)) {
      const getter = argument.properties.find((p) => p.name?.getText() === "get")
      const getFn = getter && ts.isMethodDeclaration(getter) ? getter : getter && ts.isPropertyAssignment(getter) ? await ctx.callback(getter.initializer) : undefined
      if (getFn !== undefined) return await lower.lowerFunction(getFn)
    }
    if (method === "$derived" && argument !== undefined) return { params: [], body: [{ kind: "return", value: await lower.expression(argument) }] }
    return { params: [], body: [{ kind: "expr", value: opaque("Unresolved reactive callback") }] }
  }
  await walkReactiveAst(ts, ctx.sf, async (n) => {
    if (!ts.isCallExpression(n)) return
    const api = await ctx.api(n.expression)
    if (api === undefined) return
    if (!spec.effects.has(api) && !spec.computed.has(api)) return
    const isMemo = spec.computed.has(api)
    const explicitWatch = framework === "vue" && api === "watch"
    const nodeName = isMemo ? (derivedCalls.get(n) ?? api) : api
    const watchOptions = explicitWatch ? n.arguments[2] : undefined
    const arg = n.arguments[explicitWatch ? 1 : 0]
    const fn = explicitWatch ? await ctx.callback(arg) : undefined
    let body = explicitWatch
      ? fn !== undefined
        ? await lower.lowerFunction(fn)
        : ({ params: [], body: [{ kind: "expr", value: opaque("Unresolved Vue watch callback") }] } as ReactiveFunction)
      : await memoOf(n, api)
    if (
      watchOptions !== undefined &&
      (!ts.isObjectLiteralExpression(watchOptions) || watchOptions.properties.some((p) => !ts.isPropertyAssignment(p) || p.name.getText() !== "immediate"))
    ) {
      body = { ...body, body: [{ kind: "expr", value: opaque("Vue watch options alter the modeled scheduler") }, ...body.body] }
    }
    if (isMemo) {
      const id = derivedCalls.get(n)
      if (id !== undefined) derived.set(id, body)
    }
    const linkedRef = async (expr: TsExpression): Promise<string | undefined> => {
      const key = await ctx.key(expr)
      const linked = key !== undefined ? reactivityRefs.get(key) : undefined
      if (linked === undefined) return undefined
      const source = await findBound(ctx, linked.source, slots)
      if (source?.access !== "proxy") return undefined
      const id = `${source.id}.${linked.prop}`
      proxyFields.set(id, { slot: source, fields: [linked.prop] })
      return id
    }
    const watchedSource = explicitWatch ? await watchSource(ctx, n.arguments[0], slots, derivedIds, linkedRef, lower) : undefined
    callbacks.push({
      node: n,
      fn: body,
      kind: explicitWatch ? "watch" : isMemo ? "derived" : "effect",
      nodeName,
      scope: nearestScope(ts, n),
      selfTriggers: framework !== "vue" || explicitWatch,
      ...(watchedSource !== undefined
        ? {
            source: { params: [], body: [{ kind: "return", value: watchedSource }] },
            immediate: propertyValue(ts, watchOptions, "immediate")?.kind === ts.SyntaxKind.TrueKeyword,
            arraySource: n.arguments[0] !== undefined && ts.isArrayLiteralExpression(n.arguments[0]),
          }
        : {}),
    })
  })
  for (const slot of slots.values()) {
    if (slot.access === "proxy") continue
    const initial = external.has(`comparator:${slot.id}`)
      ? opaque(`Custom equality for ${slot.subject}`)
      : slot.initial === undefined
        ? atom(undefined)
        : await lower.expression(slot.initial)
    cells.set(slot.id, { ...slot, initial })
  }
  for (const [id, { slot, fields }] of proxyFields) {
    const init = fields.reduce((current, key) => propertyValue(ts, current, key), slot.initial)
    cells.set(id, {
      id,
      subject: `${slot.subject}.${fields.join(".")}`,
      mode: slot.mode,
      initial: init !== undefined ? await lower.expression(init) : opaque("Dynamic reactive property initializer"),
    })
  }
  const insideCallback = async (node: TsNode): Promise<boolean> => {
    for (const cb of callbacks) {
      const arg = cb.node.arguments[cb.kind === "watch" ? 1 : 0]
      const fn = await ctx.callback(arg)
      if (fn && node.pos >= fn.pos && node.end <= fn.end) return true
    }
    return false
  }
  await walkReactiveAst(ts, ctx.sf, async (node) => {
    let id: string | undefined
    if (ts.isCallExpression(node)) id = (await signalCall(node))?.id
    else if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment)
      id = await write(node.left)
    else if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
    )
      id = await write(node.operand)
    if (id !== undefined && !(await insideCallback(node))) outsideWrites.add(id)
  })
  return { bindings: ctx, cells, setters, derived, derivedNames, callbacks, outsideWrites, shared, external, readId: async (e) => (await read(e))?.id, writeId: write, lower }
}
