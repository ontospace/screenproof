import { filterAsync, findAsync, findIndexAsync, forEachAsync, mapAsync, someAsync } from "../../lang/ts/async"
import type { Node, Statement } from "../../lang/ts"
import { bind, identifier, moduleMember } from "./bindings"
import { evaluateValue, intIndex, missingMember } from "./expressions"
import { readDomMember, readGlobal } from "./dom"
import {
  checked,
  equal,
  Environment,
  FocusUnsupported,
  frozenRecords,
  is,
  isArray,
  native,
  record,
  scalar,
  siteOf,
  stored,
  truth,
  unknown,
  type Closure,
  type DialogState,
  type Listener,
  type PackageValue,
  type Runtime,
  type Store,
  type Value,
  type View,
} from "./runtime"
import type { DataflowProgram } from "../../verify/ts-dataflow"

type Completion = { readonly kind: "return"; readonly value: Value } | { readonly kind: "break" | "continue" }
export interface Memo {
  readonly deps: readonly Value[]
  readonly value: Value
}
interface EnvironmentOptions {
  readonly view: View
  readonly program: DataflowProgram
  readonly state: Store
  readonly phase: Runtime["phase"]
  readonly budget: Runtime["budget"]
  readonly memos: Map<string, Memo>
  readonly pending: Map<string, Value>
  readonly globals: Runtime["globals"]
  readonly scheduleState?: () => Promise<unknown>
  readonly queueMicrotask?: Runtime["queueMicrotask"]
  readonly focus?: (id: string) => Promise<unknown>
  readonly blur?: Runtime["blur"]
  readonly open?: (id: string, mode: DialogState["mode"], at: Node) => Promise<unknown>
  readonly close?: (id: string, request: boolean, at: Node) => Promise<unknown>
  readonly listen?: (listener: Listener, add: boolean, at: Node) => Promise<unknown>
}

const noAction = async (): Promise<never> => {
  throw new FocusUnsupported(undefined, "Cannot change focus or dialog state during render.")
}
export const makeRuntime = (opts: EnvironmentOptions): Runtime => {
  const rt: Runtime = {
    ...opts,
    evaluate: async (expr, env) => await evaluateValue(rt, expr, env),
    moduleBinding: async (node, env) => await identifier(rt, node, env),
    member: async (receiver, key, at) => await member(rt, receiver, key, at),
    call: async (value, args, at, instance, method) => await call(rt, opts, value, args, at, instance, method),
    initializing: new Set(),
    queueState: async (id, update, at) => {
      if (rt.phase === "render") throw new FocusUnsupported(at, "A render-phase state update can change this dialog flow.")
      const value =
        is(update, "closure") || is(update, "call")
          ? await makeRuntime({ ...opts, phase: "render", focus: undefined, open: undefined, close: undefined, listen: undefined }).call(
              update,
              [opts.pending.has(id) ? opts.pending.get(id) : opts.state.hooks.get(id)],
              at
            )
          : update
      if (opts.pending.size === 0) await opts.scheduleState?.()
      opts.pending.set(id, scalar(value, at))
    },
    queueMicrotask: opts.phase === "render" ? noAction : (opts.queueMicrotask ?? noAction),
    focus: opts.focus ?? noAction,
    blur: opts.phase === "render" ? noAction : (opts.blur ?? noAction),
    open: opts.open ?? noAction,
    close: opts.close ?? noAction,
    listen: opts.listen ?? noAction,
  }
  return rt
}

export const executeStatements = async (rt: Runtime, list: readonly Statement[], env: Environment): Promise<Completion | undefined> => {
  for (const stmt of list) {
    const result = await statement(rt, stmt, env)
    if (result) return result
  }
  return undefined
}

const statement = async (rt: Runtime, stmt: Statement, env: Environment): Promise<Completion | undefined> => {
  rt.budget.tick()
  const { ts } = rt.program
  if (ts.isBlock(stmt)) return await executeStatements(rt, stmt.statements, env.block())
  if (ts.isReturnStatement(stmt)) return { kind: "return", value: stmt.expression && (await rt.evaluate(stmt.expression, env)) }
  if (ts.isExpressionStatement(stmt)) {
    await rt.evaluate(stmt.expression, env)
    return
  }
  if (ts.isIfStatement(stmt)) {
    const block = truth(await rt.evaluate(stmt.expression, env), stmt.expression) ? stmt.thenStatement : stmt.elseStatement
    return block && (await statement(rt, block, env))
  }
  if (ts.isVariableStatement(stmt)) {
    if ((stmt.declarationList.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let)) === 0)
      throw new FocusUnsupported(stmt, "Function-scoped var bindings are outside this focus lowering.")
    for (const decl of stmt.declarationList.declarations) await bind(rt, decl.name, decl.initializer && (await rt.evaluate(decl.initializer, env)), env)
    return
  }
  if (ts.isFunctionDeclaration(stmt) || ts.isEmptyStatement(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt)) return
  if (ts.isBreakStatement(stmt) && !stmt.label) return { kind: "break" }
  if (ts.isContinueStatement(stmt) && !stmt.label) return { kind: "continue" }
  if (ts.isSwitchStatement(stmt)) {
    const value = await rt.evaluate(stmt.expression, env)
    const clauses = stmt.caseBlock.clauses
    const matching = await findIndexAsync(clauses, async (clause) => ts.isCaseClause(clause) && equal(value, await rt.evaluate(clause.expression, env), clause))
    const start = matching === -1 ? clauses.findIndex(ts.isDefaultClause) : matching
    if (start === -1) return
    const block = env.block()
    for (const clause of clauses.slice(start)) {
      const result = await executeStatements(rt, clause.statements, block)
      if (result) return result.kind === "break" ? undefined : result
    }
    return
  }
  if (
    ts.isForOfStatement(stmt) &&
    !stmt.awaitModifier &&
    ts.isVariableDeclarationList(stmt.initializer) &&
    stmt.initializer.declarations.length === 1 &&
    (stmt.initializer.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let)) !== 0
  ) {
    const values = await rt.evaluate(stmt.expression, env)
    if (!isArray(values)) throw new FocusUnsupported(stmt.expression, "Cannot enumerate a loop on a focus path.")
    for (const value of values) {
      const scope = env.block()
      await bind(rt, stmt.initializer.declarations[0]!.name, value, scope)
      const result = await statement(rt, stmt.statement, scope)
      if (result?.kind === "return") return result
      if (result?.kind === "break") break
    }
    return
  }
  throw new FocusUnsupported(stmt, `Cannot execute ${ts.SyntaxKind[stmt.kind]} on a focus path.`)
}

const invoke = async (rt: Runtime, closure: Closure, args: readonly Value[], at: Node, instance?: string): Promise<Value> => {
  const { ts } = rt.program
  const { fn } = closure
  if (!fn.body || fn.asteriskToken || (ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) !== 0) {
    throw new FocusUnsupported(at, "The focus callback is opaque, asynchronous, or a generator.")
  }
  const env = new Environment(closure.env, instance ?? closure.env.instance)
  if (fn.name && ts.isIdentifier(fn.name)) await bind(rt, fn.name, closure, env)
  await forEachAsync(fn.parameters, async (parameter, index) => {
    const arg = parameter.dotDotDotToken ? args.slice(index) : args[index]
    await bind(rt, parameter.name, arg === undefined && parameter.initializer ? await rt.evaluate(parameter.initializer, env) : arg, env)
  })
  if (!ts.isBlock(fn.body)) return await rt.evaluate(fn.body, env)
  const next = await executeStatements(rt, fn.body.statements, env)
  if (!next || next.kind === "return") return next?.value
  throw new FocusUnsupported(at, "An unhandled loop exit occurred on a focus path.")
}

export const sameValue = (left: Value, right: Value): boolean => {
  if (is(left, "ref") && is(right, "ref")) return left.id === right.id
  if (is(left, "host") && is(right, "host")) return left.id === right.id
  if (is(left, "call") && is(right, "call") && left.signature?.startsWith("setter:")) return left.signature === right.signature
  // React's dependency comparison uses Object.is, including NaN and signed zero.
  return Object.is(left, right)
}
export const sameDeps = (old: readonly Value[] | undefined, deps: readonly Value[] | undefined): boolean =>
  old !== undefined && deps !== undefined && old.length === deps.length && deps.every((value, index) => sameValue(value, old[index]))

const hook = async (rt: Runtime, opts: EnvironmentOptions, name: string, args: readonly Value[], at: Node, instance: string | undefined): Promise<Value> => {
  if (name === "memo") return args[0]
  if (name === "forwardRef" && is(args[0], "closure")) return { ...args[0], forwardRef: true }
  if (rt.phase !== "render" || instance === undefined) throw new FocusUnsupported(at, "A React hook ran outside a supported render path.")
  const id = `${instance}::hook:${siteOf(at).id}`
  const order = rt.view.hookOrder.get(instance) ?? []
  if (order.includes(id)) throw new FocusUnsupported(at, "One hook call site ran several times in the same focus render.")
  order.push(id)
  rt.view.hookOrder.set(instance, order)
  const first = args[0]
  switch (name) {
    case "useState": {
      if (!rt.state.hooks.has(id)) rt.state.hooks.set(id, scalar(is(first, "closure") ? await rt.call(first, [], at, instance) : first, at))
      return [
        rt.state.hooks.get(id),
        native(async (next, callAt, caller) => {
          await caller.queueState(id, next[0], callAt)
          return undefined
        }, `setter:${id}`),
      ]
    }
    case "useRef":
      if (!rt.state.refs.has(id)) rt.state.refs.set(id, stored(first, at))
      return { kind: "ref", id }
    case "useId":
      return id
    case "useLayoutEffect":
    case "useEffect": {
      const deps = args[1]
      if (deps !== undefined && !isArray(deps)) throw new FocusUnsupported(at, "Cannot determine focus effect dependencies.")
      rt.view.effects.set(id, { id, callback: first, deps, at, phase: name === "useLayoutEffect" ? "layout" : "passive" })
      return undefined
    }
    case "useMemo":
    case "useCallback": {
      const deps = args[1]
      if (!isArray(deps)) throw new FocusUnsupported(at, "Cannot determine dependencies of this memoized focus value.")
      const previous = opts.memos.get(id)
      if (previous && sameDeps(previous.deps, deps)) return previous.value
      const value = name === "useMemo" ? await rt.call(first, [], at, instance) : first
      opts.memos.set(id, { deps, value })
      return value
    }
    default:
      throw new FocusUnsupported(at, `React.${name} is outside the supported focus hooks.`)
  }
}

const callPackage = async (rt: Runtime, opts: EnvironmentOptions, fn: PackageValue, args: readonly Value[], at: Node, instance: string | undefined): Promise<Value> => {
  const names = fn.names.filter((name) => name !== "default")
  if (fn.from === "react" && names.length === 1) return await hook(rt, opts, names[0]!, args, at, instance)
  if (fn.from === "react-dom/client" && names.join(".") === "createRoot" && rt.phase === "module") {
    return record(new Map([["$focusRoot", true]]))
  }
  if (fn.from === "react-dom" && names.join(".") === "createPortal") {
    // The portal is a render value. Its DOM target and logical event ancestry are resolved when mounted.
    return record(
      new Map<string, Value>([
        ["$focusPortal", args[1]],
        ["children", args[0]],
      ])
    )
  }
  if (fn.from === "global") {
    const key = names.join(".")
    if (key === "Array.from") {
      const source = checked(args[0], at)
      const array = typeof source === "string" ? Array.from(source) : isArray(source) ? [...source] : undefined
      if (!array) throw new FocusUnsupported(at, "Cannot determine the iterable passed to Array.from.")
      return args[1] === undefined ? array : await mapAsync(array, async (value, index) => await rt.call(args[1], [value, index], at))
    }
    if (key === "queueMicrotask" || key === "window.queueMicrotask") {
      await rt.queueMicrotask(args[0], at)
      return undefined
    }
    if (key === "Boolean") return truth(args[0], at)
    if (key === "Number") return Number(scalar(args[0], at))
    if (key === "String") return String(scalar(args[0], at))
    if (key === "Object.freeze") {
      const value = checked(args[0], at)
      if (is(value, "record") || isArray(value)) frozenRecords.add(value)
      return value
    }
    if (key === "Object.is") return sameValue(checked(args[0], at), checked(args[1], at))
    if (names[0] === "console") return undefined
  }
  throw new FocusUnsupported(at, `The call to ${fn.from}/${fn.names.join(".")} can change focus behavior outside the model.`)
}

const call = async (rt: Runtime, opts: EnvironmentOptions, value: Value, args: readonly Value[], at: Node, instance?: string, method = false): Promise<Value> => {
  rt.budget.tick()
  checked(value, at)
  if (is(value, "closure")) return await invoke(rt, value, args, at, instance)
  if (is(value, "call")) {
    if (value.requiresReceiver && !method) throw new FocusUnsupported(at, "A detached host or event method has no required receiver.")
    return await value.invoke(args, at, rt)
  }
  if (is(value, "package")) return await callPackage(rt, opts, value, args, at, instance)
  throw new FocusUnsupported(at, "The invoked focus callback cannot be resolved.")
}

const arrayMember = (rt: Runtime, array: readonly Value[], key: string): Value => {
  if (key === "length") return array.length
  if (key === "at") return native(async ([index], at) => array[intIndex(scalar(index, at), array.length)])
  if (key === "indexOf") return native(async ([item], at) => array.findIndex((value) => equal(value, item, at)))
  if (key === "includes") return native(async ([item], at) => array.some((value) => sameValue(checked(value, at), checked(item, at)) || value === item))
  if (key === "map") return native(async ([fn], at) => await mapAsync(array, async (value, index) => await rt.call(fn, [value, index, array], at)))
  if (key === "filter") return native(async ([fn], at) => await filterAsync(array, async (value, index) => truth(await rt.call(fn, [value, index, array], at), at)))
  if (key === "find") return native(async ([fn], at) => await findAsync(array, async (value, index) => truth(await rt.call(fn, [value, index, array], at), at)))
  if (key === "some") return native(async ([fn], at) => await someAsync(array, async (value, index) => truth(await rt.call(fn, [value, index, array], at), at)))
  if (key === "forEach")
    return native(async ([fn], at) => {
      await forEachAsync(array, async (value, index) => await rt.call(fn, [value, index, array], at))
      return undefined
    })
  const index = Number(key)
  return Number.isSafeInteger(index) && String(index) === key ? array[index] : missingMember(key)
}

const withReceiver = (value: Value): Value => (is(value, "call") ? { ...value, requiresReceiver: true } : value)

const member = async (rt: Runtime, receiver: Value, key: string, at: Node): Promise<Value> => {
  if (is(receiver, "unknown")) return receiver
  if (is(receiver, "record")) return receiver.fields.get(key)
  if (is(receiver, "ref")) return key === "current" ? rt.state.refs.get(receiver.id) : undefined
  if (is(receiver, "event")) {
    switch (key) {
      case "key":
        return receiver.key
      case "code":
        return receiver.key === " " ? "Space" : receiver.key
      case "keyCode":
      case "which":
        return (
          ({ Escape: 27, Tab: 9, Enter: 13, " ": 32, ArrowLeft: 37, ArrowUp: 38, ArrowRight: 39, ArrowDown: 40, Home: 36, End: 35 } as Readonly<Record<string, number>>)[
            receiver.key ?? ""
          ] ?? 0
        )
      case "shiftKey":
        return receiver.shiftKey ?? false
      case "ctrlKey":
      case "altKey":
      case "metaKey":
      case "repeat":
        return false
      case "target":
        return receiver.target
      case "currentTarget":
        return receiver.currentTarget
      case "relatedTarget":
        return receiver.relatedTarget ?? null
      case "defaultPrevented":
        return receiver.prevented
      case "preventDefault":
        return withReceiver(
          native(async () => {
            receiver.prevented = true
            return undefined
          })
        )
      case "stopPropagation":
        return withReceiver(
          native(async () => {
            receiver.stopped = true
            return undefined
          })
        )
      case "stopImmediatePropagation":
        return withReceiver(
          native(async () => {
            receiver.stopped = receiver.immediate = true
            return undefined
          })
        )
      default:
        return missingMember(key)
    }
  }
  if (is(receiver, "host")) return withReceiver(readDomMember(rt, receiver.id, key, at))
  if (isArray(receiver)) return withReceiver(arrayMember(rt, receiver, key))
  if (is(receiver, "package")) return receiver.from === "global" ? withReceiver(readGlobal(rt, receiver, key, at)) : await moduleMember(rt, receiver, key, at)
  if (typeof receiver === "string") {
    if (key === "length") return receiver.length
    if (key === "toLowerCase") return native(async () => receiver.toLowerCase())
    if (key === "toUpperCase") return native(async () => receiver.toUpperCase())
    if (key === "trim") return native(async () => receiver.trim())
  }
  if (receiver == null) return unknown(`The '${key}' access has no receiver on this focus path.`)
  return missingMember(key)
}
