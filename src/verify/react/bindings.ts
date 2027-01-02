import { mapAsync } from "../../lang/ts/async"
import { sampleRef } from "./ref-presence"
import type * as TypeScript from "../../lang/ts"
import { unwrapExpr, type TsNode, type TsSourceFile } from "../ast-utils"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import { api, atom, fresh, gap, literal, UNDEFINED, type Atom, type Primitive, type Fn, type FnValue, type Frame, type RunState, type Runtime, type Value } from "./model"
import { calc, concrete, literalString, valueKey } from "./values"

export const REACT_FAMILY = new Set(["react", "react-dom", "react-native", "preact", "preact/hooks", "preact/compat"])
export const JSX_RUNTIMES = new Set(["react/jsx-runtime", "react/jsx-dev-runtime"])
const jsxBinding = (source: string, name: string): Value | undefined => {
  if (name === "Fragment") return api("react:Fragment")
  if (source === "react/jsx-runtime" ? name === "jsx" || name === "jsxs" : name === "jsxDEV") return api("jsx:" + name)
  return
}
export const HOOKS = new Set([
  "useState",
  "useReducer",
  "useEffect",
  "useLayoutEffect",
  "useInsertionEffect",
  "useRef",
  "useContext",
  "useMemo",
  "useCallback",
  "useSyncExternalStore",
  "useImperativeHandle",
  "useId",
  "useTransition",
  "useDeferredValue",
  "useDebugValue",
  "useOptimistic",
  "useActionState",
  "useEffectEvent",
  "use",
])
const GLOBALS = new Set([
  "AbortController",
  "Array",
  "Boolean",
  "crypto",
  "Date",
  "Math",
  "Number",
  "Object",
  "Promise",
  "String",
  "Symbol",
  "Set",
  "Map",
  "setTimeout",
  "setInterval",
  "clearTimeout",
  "clearInterval",
  "requestAnimationFrame",
  "cancelAnimationFrame",
  "queueMicrotask",
  "fetch",
  "console",
  "window",
  "document",
  "globalThis",
])
const REACT_EXPORTS = new Set([...HOOKS, "createContext", "memo", "forwardRef", "lazy", "Fragment", "Suspense", "StrictMode", "createElement"])
export const isHookName = (name: string): boolean => /^use[A-Z][\w$]*$/.test(name)

export const importInfo = (rt: Runtime, decl: TsNode): { readonly from: string; readonly name: string } | undefined => {
  const { ts } = rt.program
  let node: TsNode = decl
  while (node.parent !== undefined && !ts.isSourceFile(node.parent) && !ts.isImportDeclaration(node)) node = node.parent
  if (!ts.isImportDeclaration(node) || !ts.isStringLiteralLike(node.moduleSpecifier)) return undefined
  const from = node.moduleSpecifier.text
  if (ts.isImportSpecifier(decl)) return { from, name: (decl.propertyName ?? decl.name).text }
  if (ts.isImportClause(decl) || ts.isNamespaceImport(decl)) return { from, name: "*" }
  return undefined
}

const classify = async (rt: Runtime, t: TypeScript.Type): Promise<Atom["type"]> => {
  const { ts, checker } = rt.program
  if (t.isUnion()) {
    const cases = new Set(await mapAsync(t.types, async (x) => await classify(rt, x)))
    return cases.size === 1 ? [...cases][0]! : "unknown"
  }
  const flags = ts.TypeFlags
  if ((t.flags & flags.BooleanLike) !== 0) return "boolean"
  if ((t.flags & flags.NumberLike) !== 0) return "number"
  if ((t.flags & flags.StringLike) !== 0) return "string"
  if ((t.flags & (flags.Object | flags.NonPrimitive)) !== 0) {
    if ((await checker.getSignaturesOfType(t, ts.SignatureKind.Call)).length > 0) return "function"
    if (
      (t.flags & flags.NonPrimitive) !== 0 ||
      (await checker.isTupleType(t)) ||
      (await checker.isArrayType(t)) ||
      (await t.getProperties()).some((p) => (p.flags & ts.SymbolFlags.Optional) === 0)
    )
      return "object"
  }
  return "unknown"
}
export const inputType = async (rt: Runtime, n: TsNode): Promise<Atom["type"]> => await classify(rt, await rt.program.checker.getTypeAtLocation(n))

const scalarDomain = (rt: Runtime, t: TypeScript.Type): readonly Primitive[] | undefined => {
  const result: Primitive[] = []
  const f = rt.program.ts.TypeFlags
  for (const branch of t.isUnion() ? t.types : [t]) {
    if (branch.isNumberLiteral() || branch.isStringLiteral()) result.push(branch.value)
    else if (branch.flags & f.BooleanLiteral) result.push(branch.intrinsicName === "true")
    else if (branch.flags & f.Undefined) result.push(undefined)
    else if (branch.flags & f.Null) result.push(null)
    else return undefined
  }
  return result.length ? result : undefined
}
export const typedInput = async (rt: Runtime, n: TsNode, id: string, label: string, origin: Atom["origin"], root?: string): Promise<Atom> => {
  const t = await rt.program.checker.getTypeAtLocation(n)
  const domain = scalarDomain(rt, t)
  const value = atom(id, label, origin, await classify(rt, t), root)
  const f = rt.program.ts.TypeFlags
  if (t.isUnion() && value.type === "unknown") {
    const absent = t.types.flatMap((u): (null | undefined)[] => (u.flags & f.Null ? [null] : u.flags & f.Undefined ? [undefined] : []))
    const base = await rt.program.checker.getNonNullableType(t)
    let present = await classify(rt, base)
    if (present === "unknown" && (base.flags & f.Object) !== 0 && (await base.getProperties()).length > 0) present = "object"
    if (absent.length && present !== "unknown") return { ...value, nullable: { present, absent }, ...(domain ? { domain } : {}) }
  }
  return domain ? { ...value, domain } : value
}

const scope = (rt: Runtime, decl: TsNode): Fn | undefined => {
  const known = rt.scopeIds.get(decl)
  if (known !== undefined) return known ?? undefined
  let cursor = decl.parent
  while (cursor !== undefined && !rt.program.ts.isFunctionLike(cursor)) cursor = cursor.parent
  rt.scopeIds.set(decl, (cursor as Fn | undefined) ?? null)
  return cursor as Fn | undefined
}

export const address = async (rt: Runtime, frame: Frame, n: TsNode): Promise<string | undefined> => {
  const id = await rt.program.symbolId(n)
  if (id === undefined) return undefined
  const symbol = await rt.program.symbolOf(n)
  const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  if (decl === undefined) return `0:${id}`
  const owner = scope(rt, decl)
  let cursor: Frame | undefined = frame
  while (cursor !== undefined) {
    if (cursor.lexical?.has(id) === true || (cursor.lexical === undefined && cursor.fn === owner)) break
    cursor = cursor.outer
  }
  return `${cursor?.id ?? 0}:${id}`
}

export const functionValue = (s: RunState, node: Fn, outer: Frame, named?: string): FnValue => ({ kind: "function", id: named ?? fresh(s, "function"), node, outer })

export const readName = async (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.Identifier): Promise<Value> => {
  const { ts } = rt.program
  const sym =
    ts.isShorthandPropertyAssignment(n.parent) && n.parent.name === n
      ? ((await rt.program.checker.getShorthandAssignmentValueSymbol(n.parent)) ?? (await rt.program.symbolOf(n)))
      : await rt.program.symbolOf(n)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  const ref = ts.isShorthandPropertyAssignment(n.parent) && decl !== undefined && "name" in decl && decl.name !== undefined ? (decl.name as TsNode) : n
  const addr = await address(rt, frame, ref)
  if (addr !== undefined && s.env.has(addr)) {
    const value = s.env.get(addr)!
    s.events?.push({ kind: "read", address: addr, value, node: n, phase: s.phase })
    return value
  }
  if (decl === undefined || decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH) {
    const name = n.text
    const adapted = rt.adapter?.globalValue?.(rt, s, name, n)
    if (adapted !== undefined) return adapted
    if (name === "undefined") return UNDEFINED
    if (name === "NaN") return literal(NaN)
    if (name === "Infinity") return literal(Infinity)
    if (name === "React") return api("react:*")
    if (REACT_EXPORTS.has(name) || isHookName(name)) return api(`react:${name}`)
    if (GLOBALS.has(name)) return api(`global:${name}`)
    return atom(`global:${name}`, name, "global", await inputType(rt, n))
  }
  const imported = importInfo(rt, decl)
  if (imported !== undefined) {
    if (JSX_RUNTIMES.has(imported.from)) {
      if (ts.isNamespaceImport(decl)) return api(imported.from)
      const value = jsxBinding(imported.from, imported.name)
      if (value) return value
    }
    if (imported.from === "react/compiler-runtime") {
      if (imported.name === "c") return api("compiler:c")
      if (ts.isNamespaceImport(decl)) return api("compiler:*")
    }
    if (rt.adapter?.importValue !== undefined)
      return rt.adapter.importValue(imported.from, imported.name) ?? atom(`import:${imported.from}:${imported.name}`, n.text, "global", await inputType(rt, n))
    if (REACT_FAMILY.has(imported.from) && imported.from !== "react-native") return api(`react:${imported.name}`)
    return atom(`import:${imported.from}:${imported.name}`, n.text, "global", await inputType(rt, n))
  }
  if (ts.isFunctionDeclaration(decl) && decl.body !== undefined) {
    let outer: Frame | undefined = frame
    const owner = scope(rt, decl)
    while (outer !== undefined && outer.fn !== owner) outer = outer.outer
    return functionValue(s, decl, outer ?? rt.global, addr)
  }
  return atom(addr ?? n.text, n.text, "opaque", await inputType(rt, n))
}

export const nameCanAssign = async (rt: Runtime, n: TypeScript.Identifier): Promise<boolean> => {
  const { ts } = rt.program
  const symbol = await rt.program.symbolOf(n)
  let decl: TsNode | undefined = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  if (decl !== undefined && (ts.isImportClause(decl) || ts.isImportSpecifier(decl) || ts.isNamespaceImport(decl))) return false
  while (decl !== undefined && !ts.isVariableDeclaration(decl) && !ts.isParameter(decl) && !ts.isSourceFile(decl)) decl = decl.parent
  return decl === undefined || !ts.isVariableDeclaration(decl) || !ts.isVariableDeclarationList(decl.parent) || (decl.parent.flags & ts.NodeFlags.Const) === 0
}

export const lexicalFrame = async (rt: Runtime, s: RunState, parent: Frame, names: readonly TypeScript.BindingName[]): Promise<Frame> => {
  if (names.length === 0) return parent
  const ids = new Set<string>()
  const { ts } = rt.program
  const collect = async (pattern: TypeScript.BindingName): Promise<void> => {
    if (ts.isIdentifier(pattern)) {
      const id = await rt.program.symbolId(pattern)
      if (id !== undefined) ids.add(id)
      return
    }
    for (const element of pattern.elements) if (ts.isBindingElement(element)) await collect(element.name!)
  }
  for (const name of names) await collect(name)
  return {
    id: s.nextId++,
    lexical: ids,
    outer: parent,
    ...(parent.fn !== undefined ? { fn: parent.fn } : {}),
    ...(parent.depth !== undefined ? { depth: parent.depth } : {}),
  }
}

export const nextLexical = (s: RunState, frame: Frame): Frame => {
  if (frame.lexical === undefined) return frame
  const next = { ...frame, id: s.nextId++ }
  for (const id of frame.lexical) {
    const value = s.env.get(`${frame.id}:${id}`)
    if (value !== undefined) s.env.set(`${next.id}:${id}`, value)
  }
  return next
}

export const writeName = async (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.Identifier, value: Value): Promise<void> => {
  const addr = await address(rt, frame, n)
  if (addr !== undefined) {
    const before = s.events === undefined ? UNDEFINED : (s.env.get(addr) ?? UNDEFINED)
    s.env.set(addr, value)
    s.events?.push({ kind: "write", address: addr, value, before, node: n, phase: s.phase })
  } else gap(s, n, "write to an unresolved binding")
}

export const heapKey = (id: string, name: string): string => JSON.stringify([id, name])
export const heapAlloc = (
  s: RunState,
  type: Extract<Value, { kind: "heap" }>["type"],
  properties: readonly (readonly [string, Value])[] = []
): Extract<Value, { kind: "heap" }> => {
  const id = fresh(s, type)
  for (const [key, value] of properties) s.heap.set(heapKey(id, key), value)
  return { kind: "heap", id, type }
}

export const arrayValue = (s: RunState, values: readonly Value[]): Extract<Value, { kind: "heap" }> =>
  heapAlloc(s, "array", [...values.map((v, i) => [String(i), v] as const), ["length", literal(values.length)]])

export const knownArray = (s: RunState, src: Value): Value[] | undefined => {
  const v = concrete(src)
  if (v.kind === "list") return v.materialized === undefined ? undefined : [...v.materialized]
  if (v.kind !== "heap" || v.type !== "array") return undefined
  const size = s.heap.get(heapKey(v.id, "length"))
  if (size?.kind !== "literal" || typeof size.value !== "number" || !Number.isSafeInteger(size.value) || size.value < 0 || size.value > 32) return undefined
  return Array.from({ length: size.value }, (_, index) => s.heap.get(heapKey(v.id, String(index))) ?? UNDEFINED)
}

export const readMember = async (rt: Runtime, s: RunState, src: Value, key: string, node: TsNode): Promise<Value> => {
  const v = concrete(src)
  const adapted = rt.adapter?.member?.(rt, s, v, key, node)
  if (adapted !== undefined) return adapted
  if (v.kind === "heap") {
    if (v.type === "ref" && key === "current") s.refReads.add(v.id)
    const stored = s.heap.get(heapKey(v.id, key))
    const own = v.type === "ref" && key === "current" ? sampleRef(s, stored ?? UNDEFINED) : stored
    s.events?.push({ kind: "read", address: heapKey(v.id, key), value: own ?? UNDEFINED, node, phase: s.phase })
    if (own !== undefined) return own
    if (v.intrinsic === "SyntheticEvent" || v.intrinsic === "HostElement") return await typedInput(rt, node, v.id + "." + key, key, "input")
    if (v.type === "controller") {
      if (key === "signal") return api("AbortSignal", v)
      if (key === "abort") return api("member:abort", v)
    }
    if (v.type === "context" && key === "Provider") return api("React.Provider", v)
    if (v.type === "array" && ARRAY_METHODS.has(key)) return api(`member:${key}`, v)
    return UNDEFINED
  }
  if (v.kind === "api") {
    if (JSX_RUNTIMES.has(v.name)) return jsxBinding(v.name, key) ?? UNDEFINED
    if (v.name === "compiler:*" && key === "c") return api("compiler:c")
    if (v.name === "react:*" && REACT_EXPORTS.has(key)) return api(`react:${key}`)
    if (v.name === "react:*" && isHookName(key)) return api(`react:${key}`)
    if (v.name === "AbortSignal" && v.receiver?.kind === "heap") {
      if (key === "aborted") return s.heap.get(heapKey(v.receiver.id, "aborted")) ?? literal(false)
      if (key === "throwIfAborted") return api("member:throwIfAborted", v)
    }
    if (v.name.startsWith("global:")) {
      const tail = v.name.slice("global:".length)
      if ((tail === "window" || tail === "globalThis") && GLOBALS.has(key)) return api(`global:${key}`)
      return api(`${v.name}.${key}`, v)
    }
  }
  if (v.kind === "list") {
    if (ARRAY_METHODS.has(key)) return api(`member:${key}`, v)
    if (key === "length" && v.materialized !== undefined) return literal(v.materialized.length)
    if (v.materialized !== undefined && /^\d+$/.test(key)) return v.materialized[Number(key)] ?? UNDEFINED
  }
  if (v.kind === "promise" || v.kind === "resource") return api(`member:${key}`, v)
  if (v.kind === "atom") return s.heap.get(heapKey(v.id, key)) ?? (await typedInput(rt, node, `${v.id}.${key}`, `${v.label}.${key}`, v.origin, v.root ?? v.id))
  if (v.kind === "literal" && typeof v.value === "string") {
    if (key === "length") return literal(v.value.length)
    if (/^(0|[1-9][0-9]*)$/.test(key)) return literal(v.value[Number(key)])
  }
  return atom(`${valueKey(v)}.${key}`, key, "opaque", await inputType(rt, node))
}

const ARRAY_METHODS = new Set(["map", "flatMap", "filter", "forEach", "push", "pop", "reverse", "sort", "slice", "concat", "at", "includes", "join", "some", "every", "find"])
export const readCalleeMember = async (rt: Runtime, s: RunState, recv: Value, key: string, n: TsNode): Promise<Value> => {
  const direct = await readMember(rt, s, recv, key, n)
  if (direct.kind === "atom" && (key !== "current" || direct.origin === "opaque")) return api(`member:${key}`, recv)
  if (direct.kind === "api" && /^global:(?:window|document|globalThis)\./.test(direct.name)) return api(`member:${key}`, recv)
  return direct
}

const refPaths = (s: RunState, target: string): readonly { readonly id: string; readonly path: string }[] => {
  const found: { readonly id: string; readonly path: string }[] = []
  const stack = new Set<string>()
  const find = (id: string, owner: string, path: string): void => {
    if (id === target) found.push({ id: owner, path })
    if (stack.has(id)) return
    stack.add(id)
    for (const [encoded, item] of s.heap) {
      if (item.kind !== "heap") continue
      const [parent, key] = JSON.parse(encoded) as [string, string]
      if (parent === id) find(item.id, owner, path === "" ? key : `${path}.${key}`)
    }
    stack.delete(id)
  }
  for (const { ref } of s.refs) if (ref.kind === "heap") find(ref.id, ref.id, "")
  return found
}

export const writeMember = (s: RunState, raw: Value, key: string, value: Value, n: TsNode): void => {
  const v = concrete(raw)
  if (v.kind !== "heap") {
    for (const rule of ["react/ref-purity", "react/effect-termination", "react/async-unmount-race", "react/strict-mode-idempotency"] as const)
      gap(s, n, "write through an opaque receiver", rule)
    // Preserve aliases of a known symbolic object in the current execution.
    if (v.kind === "atom") s.heap.set(heapKey(v.id, key), value)
    return
  }
  const address = heapKey(v.id, key)
  if (v.intrinsic === "HostElement") s.writtenHostTargets = new Set(s.writtenHostTargets).add(v.id)
  if (v.intrinsic === "CompilerCache" && (key === "length" || !s.heap.has(address))) gap(s, n, "A write changes the shape of a React Compiler cache row.")
  const before = s.heap.get(address) ?? UNDEFINED
  s.heap.set(address, value)
  s.events?.push({ kind: "write", address, value, before, node: n, phase: s.phase })
  if (s.phase === "render" || s.phase === "memo") {
    for (const path of refPaths(s, v.id)) s.refWrites.push({ node: n, id: path.id, before, after: value, path: path.path === "" ? key : `${path.path}.${key}` })
  }
}

export const memberKey = (rt: Runtime, n: TypeScript.PropertyName): string | undefined => {
  const { ts } = rt.program
  if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n) || ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) return n.text
  if (ts.isComputedPropertyName(n)) {
    const v = unwrapExpr(ts, n.expression)
    if (ts.isStringLiteralLike(v) || ts.isNumericLiteral(v)) return v.text
  }
  return undefined
}

export { findComponents } from "./entries"

export const isNonReact = (rt: Runtime["program"], file: TsSourceFile): boolean => {
  const { ts } = rt
  const imports = file.statements.flatMap((n) => (ts.isImportDeclaration(n) && ts.isStringLiteralLike(n.moduleSpecifier) ? [n.moduleSpecifier.text] : []))
  return imports.some((m) => m === "solid-js" || m.startsWith("solid-js/")) && imports.every((m) => !REACT_FAMILY.has(m))
}

export const keyValue = (v: Value): Value => {
  const text = literalString(v)
  return text === undefined ? calc("string", v) : literal(text)
}
