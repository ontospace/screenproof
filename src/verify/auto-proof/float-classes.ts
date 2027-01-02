import { heritageExpression } from "../../lang/ts"
import { flatMapAsync } from "../../lang/ts/async"
import type { ClassLikeDeclaration, ClassStaticBlockDeclaration, ConstructorDeclaration, ParameterDeclaration, PropertyDeclaration } from "../../lang/ts"
import type { TsNode } from "../ast-utils"
import { classScope, inferredClassName, type ClassScope } from "./float-class-scope"
import { errorInitializer } from "./float-error"
import { choosePath, evaluate, one, step, type ExprHost } from "./float-expr"
import { parameters, type Callable } from "./float-functions"
import type { StoredObject } from "./float-heap-store"
import {
  cloneFlow,
  OBJECT,
  UNDEF,
  nullish,
  num,
  symbolCell,
  textValue,
  value,
  type CallNode,
  type ExprFlow,
  type FloatModel,
  type FlowState,
  type Frame,
  type Value,
} from "./float-model"
import { namesOf, type KeyDomain } from "./float-class-keys"
import { symbolReceiver, type JsPropertyKey } from "./float-symbols"
import { constOf } from "./float-terms"

export interface ClassField {
  readonly name: JsPropertyKey
  readonly declaration: PropertyDeclaration | ParameterDeclaration
}

export type ClassMember = { readonly kind: "method"; readonly method: Callable } | { readonly kind: "accessor"; readonly get?: Callable; readonly set?: Callable }

export interface ClassDefinition {
  readonly node: ClassLikeDeclaration
  readonly base?: ClassDefinition
  readonly id: number
  readonly prototype: number
  readonly scope: ClassScope
  readonly ctor?: ConstructorDeclaration
  readonly errorInit?: import("../../lang/ts").CallExpression
  readonly instanceFields: readonly ClassField[]
  readonly instanceInit: readonly FieldInit[]
  readonly staticFields: readonly ClassField[]
  readonly unknownKeys: readonly UnknownMemberKey[]
  readonly reason?: string
}

export interface ClassObject {
  readonly role: "constructor" | "prototype" | "instance"
  readonly definition: ClassDefinition
}

type Ref = Extract<Value, { kind: "ref" }>
type UnknownMemberKey = { readonly role: ClassObject["role"]; readonly domain: KeyDomain; readonly accessor?: "get" | "set"; readonly callable?: Callable; readonly value?: Value }
export const unresolvedClassKey = "class has an unresolved computed member key"
export const classAt = (s: FlowState, v: Value): ClassObject | undefined => (v.kind === "ref" ? s.heap.get(v.id)?.classObject : undefined)
const isPrivateKey = (name: JsPropertyKey) => typeof name === "string" && name.startsWith("\0")
const privateKey = (name: string, id: number) => `\0${id}:${name}`
export const publicClassKey = (name: JsPropertyKey) => !isPrivateKey(name)
export const enumerableClassFields = (o: StoredObject): Map<JsPropertyKey, Value> => {
  if (!o.classObject) return new Map(o.fields)
  const role = o.classObject.role
  return new Map(
    [...o.fields].filter(
      ([key]) =>
        publicClassKey(key) &&
        !(role === "instance" && o.classObject?.definition.errorInit && key === "message") &&
        !(role === "prototype" && (key === "constructor" || o.classMembers?.has(key))) &&
        !(
          role === "constructor" &&
          (o.classMembers?.has(key) || key === "name" || key === "length" || key === "prototype") &&
          !o.classObject!.definition.staticFields.some((p) => p.name === key)
        )
    )
  )
}
export const propertyKey = async (m: FloatModel, name: import("../../lang/ts").MemberName, scope?: ClassScope) =>
  m.ts.isPrivateIdentifier(name) ? privateKey(name.text, scope?.privateBrands.get((await m.prog.symbolId(name)) ?? "") ?? scope?.brand ?? -1) : name.text

export const hasClassModifier = (m: FloatModel, n: TsNode, kind: import("../../lang/ts").ModifierFlags): boolean =>
  (m.ts.getCombinedModifierFlags(n as import("../../lang/ts").Declaration) & kind) !== 0

export const publiclyCallable = (m: FloatModel, n: TsNode): boolean => {
  const { ts } = m
  return !hasClassModifier(m, n, ts.ModifierFlags.Private | ts.ModifierFlags.Protected)
}

export const classCell = async (m: FloatModel, node: ClassLikeDeclaration): Promise<string | undefined> => (node.name ? await symbolCell(m, node.name) : moduleDefaultCell(node))

export const moduleDefaultCell = (n: TsNode): string => `@default:${n.getSourceFile().fileName}`

const unresolvedMembers = (s: FlowState, recv: Ref, key: JsPropertyKey): readonly UnknownMemberKey[] => {
  if (!publicClassKey(key)) return []
  const cls = classAt(s, recv)
  return (
    cls?.definition.unknownKeys.filter(
      ({ role, domain }) => (role === cls.role || (role === "prototype" && cls.role === "instance")) && (domain === "unknown" || domain === typeof key)
    ) ?? []
  )
}
export const classKeyGap = (s: FlowState, recv: Ref, key: JsPropertyKey): boolean => unresolvedMembers(s, recv, key).length > 0

const localMethod = (fn: Callable["fn"], scope: ClassScope): Callable => ({ kind: "fn", fn, allocation: {}, scope })
const storedClassMember = (s: FlowState, v: Ref, name: JsPropertyKey): ClassMember | undefined => {
  const obj = s.heap.get(v.id)
  if (!obj?.classObject || obj.classInvalidated || obj.classObject.definition.reason || obj.fields.has(name)) return
  const { role, definition } = obj.classObject
  if (role === "instance") {
    const proto = s.heap.get(definition.prototype)
    if (proto?.classInvalidated || proto?.fields.has(name)) return
    return proto?.classMembers?.get(name)
  }
  return obj.classMembers?.get(name)
}
const classMember = (s: FlowState, v: Ref, name: JsPropertyKey): ClassMember | undefined => (classKeyGap(s, v, name) ? undefined : storedClassMember(s, v, name))
export { classMember }

const possibleAccessors = (s: FlowState, recv: Ref, key: JsPropertyKey, entry: "get" | "set"): Value[] => {
  const known = storedClassMember(s, recv, key)
  const exact = known?.kind === "accessor" ? known[entry] : undefined
  const methods = unresolvedMembers(s, recv, key).flatMap(({ accessor, callable }) => (accessor === entry && callable ? [value(callable)] : []))
  return exact ? [value(exact), ...methods] : methods
}

export const incompleteClassExports = (s: FlowState, root: Ref): readonly Value[] => {
  const cls = classAt(s, root)
  if (!cls) return []
  const methods = cls.definition.unknownKeys.flatMap(({ callable }) => (callable ? [value(callable)] : []))
  for (const id of [cls.definition.id, cls.definition.prototype])
    for (const member of s.heap.get(id)?.classMembers?.values() ?? []) {
      for (const fn of member.kind === "method" ? [member.method] : [member.get, member.set]) if (fn) methods.push(value(fn))
    }
  return [root, ...methods]
}

const virtualRead = (m: FloatModel, s: FlowState, v: Ref, name: JsPropertyKey): boolean => {
  if (!s.heap.get(v.id)?.classOpenDispatch || !publicClassKey(name)) return false
  const member = classMember(s, v, name)
  const method = member?.kind === "method" ? member.method : (member?.get ?? member?.set)
  return method !== undefined && !hasClassModifier(m, method.fn, m.ts.ModifierFlags.Private)
}

export const classData = (m: FloatModel, s: FlowState, v: Ref, name: JsPropertyKey): Value | undefined => {
  const state = s.heap.get(v.id)
  if (state?.classObject === undefined) return
  if (state.classInvalidated || state.classObject.definition.reason || classKeyGap(s, v, name)) {
    s.gaps.add(state.classObject.definition.reason ?? (state.classInvalidated ? "class member may have changed outside the modeled heap" : unresolvedClassKey))
    return m.unknown(`class property .${String(name)}`)
  }
  const own = state.fields.get(name)
  if (own !== undefined) return own
  const member = classMember(s, v, name)
  if (member?.kind === "method") return value(member.method)
  if (member?.kind === "accessor") {
    if (member.get === undefined) return UNDEF
    s.gaps.add("class accessor requires ordered property evaluation")
    return m.unknown("class accessor")
  }
  if (state.classObject.role === "instance" && publicClassKey(name)) {
    const proto = s.heap.get(state.classObject.definition.prototype)
    if (proto?.classInvalidated) {
      s.gaps.add("class prototype may have changed outside the modeled heap")
      return m.unknown("class prototype lookup")
    }
    const inherited = proto?.fields.get(name)
    if (inherited !== undefined) return inherited
  }
  if (state.classObject.role === "constructor" && state.classOpenDispatch && v.id !== state.classObject.definition.id) {
    if (name === "name" || name === "length" || name === "prototype") return m.unknown("subclass constructor metadata")
    const base = s.heap.get(state.classObject.definition.id)
    if (base?.classInvalidated) {
      s.gaps.add("inherited static property may have changed outside the modeled heap")
      return m.unknown("inherited static property")
    }
    if (publicClassKey(name) && base?.fields.has(name)) return base.fields.get(name)
  }
  if (state.classObject.definition.errorInit) {
    if (state.classObject.role !== "constructor" && name === "name") return textValue("Error")
    if (state.classObject.role !== "constructor" && name === "message") return textValue("")
    if (name === "stack" || state.classObject.role === "constructor") return m.unknown("host Error property")
  }
  if (name === Symbol.hasInstance && state.classObject.role === "constructor") return value({ kind: "known-object", callable: true, defaultHasInstance: true })
  // Object and Function prototype properties can be supplied by the runtime.
  if (typeof name === "string" && ["__proto__", "toString", "toLocaleString", "valueOf", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable"].includes(name))
    return m.unknown("intrinsic prototype property")
  return UNDEF
}

export const privateAccessValid = (s: FlowState, v: Value, key: JsPropertyKey): boolean | undefined => {
  if (publicClassKey(key)) return true
  if (v.kind === "opaque") return undefined
  if (v.kind !== "ref") return false
  const obj = s.heap.get(v.id)
  if (obj?.classInvalidated || obj?.external || obj?.classObject?.definition.reason) return undefined
  if (!obj?.classObject) return false
  if (obj.classObject.role === "constructor" && obj.classObject.definition.id !== v.id) return false
  return obj?.fields.has(key) === true || (obj?.classObject?.role !== "prototype" && classMember(s, v, key) !== undefined)
}

export const classRead = async (
  host: ExprHost,
  s: FlowState,
  v: Value,
  key: JsPropertyKey,
  node: CallNode,
  frame?: Frame,
  privateName = false
): Promise<ExprFlow[] | undefined> => {
  if (!privateName && !publicClassKey(key)) {
    if (!classAt(s, v)) return
    s.gaps.add("class property key uses the private field encoding")
    return await one(s, host.model.unknown("class property"))
  }
  const valid = privateAccessValid(s, v, key)
  if (valid === false) return [{ state: s, value: OBJECT, thrown: true }]
  if (valid === undefined) {
    s.gaps.add("unresolved private class brand")
    return await one(s, host.model.unknown("private member"))
  }
  if (v.kind !== "ref" || !s.heap.get(v.id)?.classObject) return
  if (classKeyGap(s, v, key)) {
    s.gaps.add(unresolvedClassKey)
    const gets = possibleAccessors(s, v, key, "get")
    if (gets.length) await host.model.opaqueEffects(s, unresolvedClassKey, [v, ...gets], false, true)
    const read = await one(s, host.model.unknown("unresolved class property"))
    return gets.length ? [...read, { state: cloneFlow(s), value: OBJECT, thrown: true }] : read
  }
  if (virtualRead(host.model, s, v, key)) {
    s.gaps.add("member can dispatch to an unresolved subclass override")
    await host.model.opaqueEffects(s, "subclass override", [v], false)
    return await one(s, host.model.unknown("subclass member"))
  }
  const member = classMember(s, v, key)
  if (member?.kind === "accessor") {
    const get = member.get
    return get ? [...(await host.invoke(get.fn, node, [], s, frame, v, false, get.scope))] : await one(s, UNDEF)
  }
  return await one(s, classData(host.model, s, v, key) ?? UNDEF)
}

export const classWrite = async (
  host: ExprHost,
  s: FlowState,
  v: Value,
  key: JsPropertyKey,
  rhs: Value,
  node: CallNode,
  frame?: Frame,
  privateName = false
): Promise<ExprFlow[] | undefined> => {
  if (!privateName && !publicClassKey(key)) {
    if (!classAt(s, v)) return
    s.gaps.add("class property key uses the private field encoding")
    return await one(s, rhs)
  }
  const valid = privateAccessValid(s, v, key)
  if (valid === false) return [{ state: s, value: OBJECT, thrown: true }]
  if (valid === undefined || (v.kind === "ref" && s.heap.get(v.id)?.classInvalidated)) {
    s.gaps.add("class write has an unresolved receiver or private brand")
    return await one(s, rhs)
  }
  if (v.kind !== "ref") return
  const obj = s.heap.get(v.id)
  if (!obj?.classObject) return
  if (classKeyGap(s, v, key)) {
    s.gaps.add(unresolvedClassKey)
    const sets = possibleAccessors(s, v, key, "set")
    if (sets.length) await host.model.opaqueEffects(s, unresolvedClassKey, [v, rhs, ...sets], false, true)
    return [...(await one(s, rhs)), { state: cloneFlow(s), value: OBJECT, thrown: true }]
  }
  if (obj.classObject.definition.reason) {
    s.gaps.add(obj.classObject.definition.reason)
    return await one(s, rhs)
  }
  if (virtualRead(host.model, s, v, key)) {
    s.gaps.add("write can dispatch to an unresolved subclass override")
    await host.model.opaqueEffects(s, "subclass setter", [v], false)
    return await one(s, rhs)
  }
  const member = classMember(s, v, key)
  if (member?.kind === "accessor") {
    const set = member.set
    return set ? await step(await host.invoke(set.fn, node, [rhs], s, frame, v, false, set.scope), async (at) => await one(at, rhs)) : [{ state: s, value: OBJECT, thrown: true }]
  }
  const intrinsic =
    obj.classObject.role === "constructor" &&
    (key === "prototype" ||
      (key === Symbol.hasInstance && !member && !obj.fields.has(key)) ||
      ((key === "length" || key === "name") && !obj.classMembers?.has(key) && !obj.classObject.definition.staticFields.some((field) => field.name === key)))
  if ((!publicClassKey(key) && member?.kind === "method") || intrinsic) return [{ state: s, value: OBJECT, thrown: true }]
  if (key === "__proto__" && !obj.fields.has(key)) {
    s.gaps.add("class prototype replacement is unmodelled")
    s.heap.edit(v.id).classInvalidated = true
    return await one(s, rhs)
  }
}

type FieldInit = ClassField | ClassStaticBlockDeclaration | { readonly unresolved: import("../../lang/ts").Expression }
const fieldInit = async (host: ExprHost, previous: readonly ExprFlow[], fields: readonly FieldInit[], scope: ClassScope, frame?: Frame): Promise<ExprFlow[]> => {
  let paths = [...previous]
  const { ts } = host.model
  for (const entry of fields) {
    paths = await step(paths, async (s, self) => {
      if (self.kind !== "ref") return await one(s, self)
      const lexical = { receiver: self, scope }
      if ("unresolved" in entry)
        return await step(await evaluate({ ...host, lexical }, entry.unresolved, s, frame), async (at, item) => {
          const own = at.heap.edit(self.id)
          own.classUnknownFields = [...(own.classUnknownFields ?? []), item]
          return await one(at, self)
        })
      if (!("declaration" in entry)) return (await host.staticBlock?.(entry, s, lexical, frame)) ?? (await one(s, self))
      const p = entry.declaration
      const initial = ts.isPropertyDeclaration(p) ? p.initializer : undefined
      const results = initial ? await evaluate({ ...host, lexical }, initial, s, frame) : await one(s, UNDEF)
      return await step(results, async (at, item) => {
        // Class fields are own data properties: initialization does not invoke
        // a same-named setter or treat __proto__ as a prototype mutation.
        at.heap.edit(self.id).fields.set(entry.name, item)
        return await one(at, self)
      })
    })
  }
  return paths
}

export const parameterProperty = (m: FloatModel, p: ParameterDeclaration): boolean =>
  hasClassModifier(m, p, m.ts.ModifierFlags.ParameterPropertyModifier) && m.ts.isIdentifier(p.name)

export const defineClass = async (host: ExprHost, node: ClassLikeDeclaration, s: FlowState, frame?: Frame): Promise<ExprFlow[]> => {
  const { model: m } = host
  const { ts } = m
  const parentClass = node.heritageClauses?.find((clause) => clause.token === ts.SyntaxKind.ExtendsKeyword)?.types[0]
  const base = parentClass && (heritageExpression(parentClass) as import("../../lang/ts").Expression)
  const inherited = base ? await evaluate(host, base, s, frame) : await one(s, UNDEF)
  return await step(inherited, async (at, parent) => {
    if (
      base &&
      constOf(parent.nil) !== true &&
      constOf(nullish(parent)) !== undefined &&
      (parent.kind === "nil" ||
        parent.kind === "number" ||
        parent.kind === "bool" ||
        parent.kind === "symbol" ||
        parent.kind === "string" ||
        (parent.kind === "known-object" && !parent.callable) ||
        (parent.kind === "ref" && !at.heap.get(parent.id)?.external && (symbolReceiver(at, parent.id) || classAt(at, parent)?.role !== "constructor")))
    )
      return [{ state: at, value: OBJECT, thrown: true }]
    return await flatMapAsync(await namesOf(host, node, at, frame), async (plan): Promise<ExprFlow[]> => {
      if (plan.thrown) return [{ state: plan.state, value: plan.thrown, thrown: true }]
      const state = plan.state
      const name = inferredClassName(m, node)
      const label = name || "anonymous class"
      const ctor = node.members.find((n): n is ConstructorDeclaration => ts.isConstructorDeclaration(n) && !!n.body)
      const self = m.allocate(state, "record", label) as Ref
      const prototype = m.allocate(state, "record", label + ".prototype") as Ref
      const scope = await classScope(m, state, node, self, self.id, host.lexical?.scope ?? frame?.scope)
      const instanceFields: ClassField[] = [],
        staticFields: ClassField[] = [],
        instanceInit: FieldInit[] = [],
        staticInit: FieldInit[] = []
      const members = new Map<JsPropertyKey, ClassMember>(),
        statics = new Map<JsPropertyKey, ClassMember>()
      const keys = new Map(plan.keys.map((key) => [key.element, key.name]))
      const errorInit = base && (await errorInitializer(m, base, node, ctor))
      let reason = base && !errorInit ? "class inheritance is unmodelled" : undefined
      const unknownKeys = plan.unknown.map(({ element, domain, value }): UnknownMemberKey => ({
        role: hasClassModifier(m, element, ts.ModifierFlags.Static) ? "constructor" : ts.isPropertyDeclaration(element) ? "instance" : "prototype",
        domain,
        value,
        ...(ts.isGetAccessorDeclaration(element) ? { accessor: "get" } : ts.isSetAccessorDeclaration(element) ? { accessor: "set" } : {}),
        ...((ts.isMethodDeclaration(element) || ts.isGetAccessorDeclaration(element) || ts.isSetAccessorDeclaration(element)) && element.body
          ? { callable: localMethod(element, scope) }
          : {}),
      }))
      if ((ts.canHaveDecorators(node) && ts.getDecorators(node)?.length) || node.members.some((member) => ts.canHaveDecorators(member) && ts.getDecorators(member)?.length)) {
        reason = "decorated class execution is unmodelled"
        state.gaps.add(reason)
      }
      for (const element of node.members) {
        if (element === ctor) {
          for (const p of ctor.parameters)
            if (parameterProperty(m, p) && ts.isIdentifier(p.name)) {
              const field = { name: p.name.text, declaration: p }
              instanceFields.push(field)
              instanceInit.push(field)
            }
        }
        if (ts.isClassStaticBlockDeclaration(element)) {
          staticInit.push(element)
          continue
        }
        const rawKey = keys.get(element)
        if (ts.isPropertyDeclaration(element) && hasClassModifier(m, element, ts.ModifierFlags.Accessor)) reason = "class auto-accessors are unmodelled"
        if (rawKey === undefined) {
          if (ts.isPropertyDeclaration(element) && element.initializer && plan.unknown.some((key) => key.element === element))
            (hasClassModifier(m, element, ts.ModifierFlags.Static) ? staticInit : instanceInit).push({ unresolved: element.initializer })
          continue
        }
        const key = element.name && ts.isPrivateIdentifier(element.name) ? privateKey(element.name.text, self.id) : rawKey
        if (key === rawKey && isPrivateKey(key)) reason = "class property key uses the private field encoding"
        const isStatic = hasClassModifier(m, element, ts.ModifierFlags.Static)
        if (isStatic && key === "prototype") return [{ state, value: OBJECT, thrown: true }]
        if (ts.isPropertyDeclaration(element)) {
          const field = { name: key, declaration: element }
          if (isStatic) {
            staticFields.push(field)
            staticInit.push(field)
          } else {
            instanceFields.push(field)
            instanceInit.push(field)
          }
        } else if (ts.isMethodDeclaration(element) || ts.isGetAccessorDeclaration(element) || ts.isSetAccessorDeclaration(element)) {
          if (!element.body) continue
          const table = isStatic ? statics : members
          const before = table.get(key)
          const fn = localMethod(element, scope)
          if (ts.isMethodDeclaration(element)) table.set(key, { kind: "method", method: fn })
          else table.set(key, { ...(before?.kind === "accessor" ? before : { kind: "accessor" }), ...(ts.isGetAccessorDeclaration(element) ? { get: fn } : { set: fn }) })
        }
      }
      const definition: ClassDefinition = {
        node,
        id: self.id,
        prototype: prototype.id,
        scope,
        ctor,
        errorInit,
        instanceFields,
        instanceInit,
        staticFields,
        unknownKeys,
        reason,
        base: classAt(state, parent)?.definition,
      }
      m.hasClasses = true
      const info = (role: ClassObject["role"], classMembers: ReadonlyMap<JsPropertyKey, ClassMember>) => ({ classObject: { role, definition }, classMembers })
      state.heap.set(self.id, { ...state.heap.get(self.id)!, ...info("constructor", statics), classInitializing: true })
      state.heap.set(prototype.id, { ...state.heap.get(prototype.id)!, ...info("prototype", members) })
      const params = ctor ? parameters(ts, ctor) : []
      const argumentsBeforeDefault = params.findIndex((p) => p.initializer !== undefined || p.dotDotDotToken !== undefined)
      const staticObject = state.heap.edit(self.id)
      if (!statics.has("name")) staticObject.fields.set("name", name === undefined ? m.unknown("computed class name") : textValue(name))
      if (!statics.has("length")) staticObject.fields.set("length", num(argumentsBeforeDefault < 0 ? params.length : argumentsBeforeDefault))
      staticObject.fields.set("prototype", prototype)
      state.heap.edit(prototype.id).fields.set("constructor", self)
      return await step(await fieldInit(host, await one(state, self), staticInit, scope, frame), async (initialized) => {
        delete initialized.heap.edit(self.id).classInitializing
        return await one(initialized, self)
      })
    })
  })
}

type InitializeConstructor = (fn: ConstructorDeclaration, args: readonly Value[], s: FlowState, receiver: Value, scope: ClassScope) => Promise<readonly ExprFlow[]>
export const constructClass = async (
  host: ExprHost,
  s: FlowState,
  call: CallNode | undefined,
  definition: ClassDefinition,
  args: readonly Value[],
  options: { frame?: Frame; enter?: InitializeConstructor; subclass?: boolean; packed?: boolean } = {}
): Promise<ExprFlow[]> => {
  const { model: m } = host
  if (definition.reason) {
    s.gaps.add(definition.reason)
    m.classGaps.set(definition.node, definition.reason)
    await m.opaqueEffects(s, definition.reason, args, false)
    return [...(await one(s, m.unknown("class construction"))), { state: cloneFlow(s), value: OBJECT, thrown: true }]
  }
  const label = definition.node.name?.text ?? "class instance"
  const instance = m.allocate(s, "record", label, { classObject: { role: "instance", definition }, ...(options.subclass ? { classOpenDispatch: true } : {}) })
  return await step(await fieldInit(host, await one(s, instance), definition.errorInit ? [] : definition.instanceInit, definition.scope, options.frame), async (at) => {
    const ctor = definition.ctor
    if (!ctor) return await one(at, instance)
    const paths = options.enter
      ? await options.enter(ctor, args, at, instance, definition.scope)
      : await host.invoke(ctor, call!, args, at, options.frame, instance, options.packed, definition.scope)
    return await step(paths, async (done, returned) => {
      if (returned.kind === "opaque") {
        done.gaps.add("constructor may replace its instance with an unresolved object")
        return await one(done, m.unknown("constructor replacement"))
      }
      if (["ref", "fn", "promise", "regex", "known-object", "settler"].includes(returned.kind))
        return await choosePath(
          done,
          nullish(returned),
          async (none) => await one(none, instance),
          async (some) => await one(some, returned)
        )
      return await one(done, instance)
    })
  })
}
