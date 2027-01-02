import { flatMapAsync } from "../../lang/ts/async"
import type { ClassLikeDeclaration } from "../../lang/ts"
import {
  classAt,
  constructClass,
  hasClassModifier,
  incompleteClassExports,
  publicClassKey,
  publiclyCallable,
  unresolvedClassKey,
  type ClassDefinition,
  type ClassField,
} from "./float-classes"
import { ClassHistory, replayableExit } from "./float-class-history"
import type { ClassScope } from "./float-class-scope"
import type { Callable } from "./float-functions"
import { cloneFlow, fork, nullish, num, UNDEF, type ExprFlow, type FloatModel, type Flow, type FlowState, type Fn, type Value } from "./float-model"
import { summarizeMissing, type StatementHost } from "./float-stmt"
import { constOf, not } from "./float-terms"
import { setProperty } from "./float-collections"

type Ref = Extract<Value, { kind: "ref" }>
type Inputs = (m: FloatModel, fn: Fn, state: FlowState, head?: readonly Value[]) => Promise<{ state: FlowState; args: Value[] }[]>
type Execute = (fn: Fn, args: readonly Value[], state: FlowState, receiver: Value, scope?: ClassScope) => Promise<Flow[]>
type Returns = (paths: readonly Flow[], stack: readonly Fn[]) => Promise<readonly Flow[]>
type Entry = { readonly fn: Callable; readonly self: Value }

const classDecl = (m: FloatModel, type: import("../../lang/ts").Type): ClassLikeDeclaration | undefined =>
  type.getSymbol()?.declarations?.find((decl): decl is ClassLikeDeclaration => m.ts.isClassLike(decl))

export const classOwnerOf = (m: FloatModel, fn: Fn): ClassLikeDeclaration | undefined => {
  for (let parent: import("../ast-utils").TsNode | undefined = fn.parent; parent; parent = parent.parent) if (m.ts.isClassLike(parent)) return parent
}

export const classInputNeedsHistory = async (m: FloatModel, state: FlowState, argument: Value): Promise<boolean> => {
  if (argument.kind !== "ref") return false
  const type = state.heap.get(argument.id)?.type
  if (type === undefined || classAt(state, argument) || !classDecl(m, type)) return false
  return (await type.getProperties()).some((p) => {
    const decl = p.valueDeclaration
    if (!decl) return false
    const name = "name" in decl ? (decl.name as import("../ast-utils").TsNode | undefined) : undefined
    return !publiclyCallable(m, decl) || (name !== undefined && m.ts.isPrivateIdentifier(name))
  })
}

export const classResultPermitsAbsence = async (m: FloatModel, fn: Fn): Promise<boolean> => {
  if (!fn.type || !classOwnerOf(m, fn)) return false
  const { checker } = m.prog
  return await checker.isTypeAssignableTo(await checker.getUndefinedType(), await checker.getTypeFromTypeNode(fn.type))
}

const entryArguments = async (m: FloatModel, state: FlowState, self: Value, f: Callable, inputs: Inputs) => {
  const out = await inputs(m, f.fn, state, f.binding?.head)
  const cls = classAt(state, self)
  if (!cls || self.kind !== "ref") return out
  const { checker } = m.prog
  const t = await checker.getTypeAtLocation(cls.definition.node)
  const selfType = cls.role === "constructor" ? t : ((await (await t.getConstructSignatures())[0]?.getReturnType()) ?? t)
  for (const path of out.slice()) {
    for (const [i, arg] of path.args.entries()) {
      if (arg.kind !== "ref" || constOf(nullish(arg)) === true) continue
      const argType = path.state.heap.get(arg.id)?.type
      if (argType === undefined) continue
      if (await checker.isTypeAssignableTo(selfType, argType)) {
        const alias = cloneFlow(path.state)
        alias.notes.push(`${f.fn.parameters[i]?.name.getText() ?? "argument"} === this`)
        out.push({ state: alias, args: path.args.map((v) => (v.kind === "ref" && v.id === arg.id ? self : v)) })
      }
      if (await classInputNeedsHistory(m, path.state, arg)) {
        // Another caller-owned class instance need not have the receiver's
        // initialization or history. Keep its typed store as an overapproximation.
        path.state.concrete = false
      }
    }
  }
  return out
}

const declaredFields = (s: FlowState, self: Ref): readonly ClassField[] => {
  const cls = classAt(s, self)
  return cls?.role === "constructor" ? cls.definition.staticFields : cls?.role === "instance" ? cls.definition.instanceFields : []
}

const accessible = (m: FloatModel, fn: Fn, subclasses: boolean): boolean => publiclyCallable(m, fn) || (subclasses && hasClassModifier(m, fn, m.ts.ModifierFlags.Protected))

const entriesOf = (m: FloatModel, state: FlowState, self: Ref, subclasses: boolean): Entry[] => {
  const obj = state.heap.get(self.id)
  const cls = obj?.classObject
  if (!cls) return []
  const proto = cls.role === "instance" ? state.heap.get(cls.definition.prototype) : obj
  const out: Entry[] = []
  const add = (f?: Callable) => {
    if (f && accessible(m, f.fn, subclasses)) out.push({ fn: f, self: f.binding?.receiver ?? self })
  }
  for (const [key, slot] of proto?.classMembers ?? []) {
    if (!publicClassKey(key)) continue
    const replaced = obj.fields.get(key) ?? proto?.fields.get(key)
    if (replaced !== undefined) {
      if (replaced.kind === "fn") add(replaced)
      else if (replaced.kind === "opaque") state.gaps.add("public member has an unresolved replacement")
      continue
    }
    if (slot.kind === "method") add(slot.method)
    else {
      add(slot.get)
      add(slot.set)
    }
  }
  for (const field of declaredFields(state, self)) {
    if (!publicClassKey(field.name) || !publiclyCallable(m, field.declaration)) continue
    const item = obj.fields.get(field.name)
    if (item?.kind === "fn") add(item)
  }
  return out
}

const markClassMissing = (host: StatementHost, state: FlowState, cls: ClassDefinition, reason: string): void => {
  const { model: m } = host
  const { ts } = m
  m.classGaps.set(cls.node, reason)
  if (cls.base && !m.classGaps.has(cls.base.node)) m.classGaps.set(cls.base.node, "accessible inherited class member could not be composed with its receiver")
  for (const el of cls.node.members) {
    if (ts.isPropertyDeclaration(el) && el.initializer) summarizeMissing(host, el.initializer, state, reason)
    else if (ts.isClassStaticBlockDeclaration(el)) summarizeMissing(host, el.body, state, reason)
    else if ((ts.isMethodDeclaration(el) || ts.isGetAccessorDeclaration(el) || ts.isSetAccessorDeclaration(el) || ts.isConstructorDeclaration(el)) && el.body)
      summarizeMissing(host, el.body, state, reason)
  }
}
export { markClassMissing }

const visibleFields = (m: FloatModel, s: FlowState, self: Ref, subclasses: boolean) =>
  declaredFields(s, self).filter(
    (field) => publicClassKey(field.name) && (publiclyCallable(m, field.declaration) || (subclasses && hasClassModifier(m, field.declaration, m.ts.ModifierFlags.Protected)))
  )

const typeOfField = async (m: FloatModel, s: FlowState, { declaration, name }: ClassField) =>
  await m.fromAnnotation(s, await m.prog.checker.getTypeAtLocation(declaration), declaration.type, `this.${String(name)} assigned by caller`, true)

const readonlyArrayType = async (m: FloatModel, t: import("../../lang/ts").Type | undefined): Promise<boolean> =>
  t?.getSymbol()?.getName() === "ReadonlyArray" || t?.tuple?.readonly === true

const arrayAlias = async (m: FloatModel, state: FlowState, ref: Value, type: import("../../lang/ts").Type | undefined, label: string): Promise<Flow[]> => {
  if (ref.kind !== "ref" || constOf(nullish(ref)) !== false || !type) return []
  const { checker } = m.prog
  if (!(await checker.isArrayType(type)) || type.getSymbol()?.getName() === "ReadonlyArray") return []
  const obj = state.heap.get(ref.id)
  if (obj?.kind !== "array" || obj.frozen || obj.typedArrayLimit !== undefined || constOf(obj.length) === 0) return []
  const next = cloneFlow(state)
  if (constOf(await setProperty(m, next, ref, "length", num(0))) !== true) return []
  next.notes.push(`caller set ${label}.length = 0`)
  return [{ state: next, completion: "next" }]
}

const asFlows = (paths: readonly ExprFlow[]): Flow[] => paths.map(({ state, value, thrown }) => ({ state, value, completion: thrown ? "throw" : "return" }))

/** Check definite witnesses on a finite sequence of public calls. For the
 * remaining histories, close the same transfers under a widened heap. */
export const visitClass = async (
  host: StatementHost,
  initial: FlowState,
  root: Value,
  inputs: Inputs,
  execute: Execute,
  returned: Returns,
  stack: readonly Fn[],
  runtimeRoot?: Fn,
  active: ReadonlySet<number> = new Set()
): Promise<readonly Flow[]> => {
  const { model: m } = host
  const { ts } = m
  if (root.kind !== "ref" || constOf(nullish(root)) === true || active.has(root.id) || m.opts.signal?.aborted) return []
  const cls = classAt(initial, root)
  if (!cls) return []
  if (cls.role === "prototype") {
    markClassMissing(host, initial, cls.definition, "class prototype escapes to external mutation")
    return []
  }
  const def = cls.definition
  const canConstruct = cls.role === "constructor" && (!def.ctor || publiclyCallable(m, def.ctor)) && !hasClassModifier(m, def.node, ts.ModifierFlags.Abstract)
  const entered = new Set([...active, root.id])
  if (stack.length > 12) {
    markClassMissing(host, initial, def, "public class entry depth exhausted")
    return []
  }
  if (def.reason || def.unknownKeys.length || initial.heap.get(root.id)?.classInvalidated) {
    markClassMissing(host, initial, def, def.reason ?? (def.unknownKeys.length ? unresolvedClassKey : "class escaped to an unresolved caller"))
    if (def.unknownKeys.length) {
      const escaped = cloneFlow(initial)
      escaped.concrete = false
      escaped.gaps.add(unresolvedClassKey)
      await m.opaqueEffects(escaped, unresolvedClassKey, incompleteClassExports(escaped, root), false, true)
      const outcomes: Flow[] = [{ state: escaped, completion: "next" }]
      if (canConstruct && !def.reason && !initial.heap.get(root.id)?.classInvalidated) {
        const source = cloneFlow(initial)
        source.concrete = false
        const constructors = def.ctor ? await inputs(m, def.ctor, source) : [{ state: source, args: [] }]
        for (const input of constructors) {
          const paths = await constructClass(host, input.state, undefined, def, input.args, {
            enter: async (fn, values, at, receiver, scope) => asExpr(await execute(fn, values, at, receiver, scope)),
          })
          for (const path of paths) {
            if (!path.thrown && path.value.kind === "ref") await m.opaqueEffects(path.state, unresolvedClassKey, incompleteClassExports(path.state, path.value), false, true)
            outcomes.push({ state: path.state, completion: path.thrown ? "throw" : "next" })
          }
        }
      }
      return outcomes
    }
    return []
  }
  const canSubclass = cls.role === "constructor" && (!def.ctor || !hasClassModifier(m, def.ctor, ts.ModifierFlags.Private))
  const drive = async (self: Ref, start: FlowState, subclasses: boolean, allowConstruction = false, staticPeer?: Ref): Promise<Flow[]> => {
    if (m.opts.signal?.aborted) return []
    const history = await ClassHistory.create(start, self)
    const fields = visibleFields(m, start, self, subclasses)
    const writes: ClassField[] = []
    for (const field of fields) {
      const item = start.heap.get(self.id)?.fields.get(field.name)
      if (item !== undefined && publiclyCallable(m, field.declaration))
        await history.expose(start, item, await readonlyArrayType(m, await m.prog.checker.getTypeAtLocation(field.declaration)))
      if (!hasClassModifier(m, field.declaration, ts.ModifierFlags.Readonly) || start.heap.get(self.id)?.classOpenDispatch) {
        writes.push(field)
        history.mutable(field, self, await typeOfField(m, cloneFlow(start), field))
      }
    }
    history.externalAliases()
    const transitions = async (state: FlowState, forward: boolean): Promise<Flow[]> => {
      const all: Flow[] = []
      const memberEntries = entriesOf(m, state, self, subclasses)
      if (staticPeer) memberEntries.push(...entriesOf(m, state, staticPeer, false))
      for (const entry of memberEntries) {
        const { fn } = entry.fn
        if (stack.includes(fn) || (runtimeRoot && fn !== runtimeRoot)) continue
        const next = cloneFlow(state)
        if ("asteriskToken" in fn && fn.asteriskToken) {
          if (fn.body) summarizeMissing(host, fn.body, next, "class generator requires an explicit iterator model")
          continue
        }
        if (!m.canStep(next)) {
          markClassMissing(host, next, def, "public class state budget exhausted")
          break
        }
        const outcomes = await flatMapAsync(
          await entryArguments(m, next, entry.self, entry.fn, inputs),
          async (p) => await execute(fn, p.args, p.state, entry.self, entry.fn.scope)
        )
        for (const out of outcomes) {
          if (replayableExit(next, out.state) && history.differs(next, out.state)) out.state.notes.push(`caller previously called ${fn.name?.getText() ?? "the class member"}`)
          if (out.value && out.completion === "return" && !ts.isSetAccessorDeclaration(fn)) {
            const type = await (await m.prog.checker.getSignatureFromDeclaration(fn))?.getReturnType()
            await history.expose(out.state, out.value, await readonlyArrayType(m, type))
            if (forward && !classAt(out.state, out.value)) {
              all.push(...(await arrayAlias(m, out.state, out.value, type, `${fn.name?.getText() ?? "call"}()`)))
            }
          }
          if (!ts.isSetAccessorDeclaration(fn) && out.value?.kind === "ref" && classAt(out.state, out.value) && out.value.id !== self.id)
            all.push(...(await visitClass(host, out.state, out.value, inputs, execute, returned, [...stack, fn], runtimeRoot, entered)))
        }
        if (!ts.isSetAccessorDeclaration(fn))
          all.push(
            ...(await returned(
              outcomes.filter((p) => !p.value || !classAt(p.state, p.value)),
              [...stack, fn]
            ))
          )
        all.push(...outcomes)
      }
      if (allowConstruction) {
        for (const subclass of [false, true]) {
          if (subclass ? !canSubclass : !canConstruct) continue
          const source = cloneFlow(state)
          if (subclass) source.concrete = false
          const args = def.ctor ? await inputs(m, def.ctor, source) : [{ state: source, args: [] }]
          for (const input of args) {
            const outcomes = await constructClass(host, input.state, undefined, def, input.args, {
              enter: async (fn, values, at, receiver, scope) => asExpr(await execute(fn, values, at, receiver, scope)),
              subclass,
            })
            all.push(...asFlows(outcomes))
            for (const result of outcomes) {
              if (result.thrown) continue
              if (result.value.kind === "ref" && classAt(result.state, result.value)?.role === "instance") {
                if (!runtimeRoot || runtimeRoot !== def.ctor) all.push(...(await drive(result.value, result.state, subclass, false, root)))
              } else all.push(...(await returned(asFlows([result]), stack)))
            }
          }
        }
      }
      if (forward) {
        for (const field of fields) {
          const item = state.heap.get(self.id)?.fields.get(field.name)
          if (item !== undefined && publiclyCallable(m, field.declaration))
            all.push(...(await arrayAlias(m, state, item, await m.prog.checker.getTypeAtLocation(field.declaration), `this.${String(field.name)}`)))
        }
        for (const field of writes) {
          const next = cloneFlow(state)
          const obj = next.heap.edit(self.id)
          if (obj.frozen) continue
          obj.fields.set(field.name, await typeOfField(m, next, field))
          next.notes.push(`caller assigned this.${String(field.name)}`)
          all.push({ state: next, completion: "next" })
        }
      }
      return all
    }
    const frontier = [start]
    const visited: Flow[] = []
    let i = 0
    const limit = 20
    for (; i < frontier.length && i < limit; i++) {
      const current = frontier[i]!
      for (const next of await transitions(current, i === 0)) {
        history.transfer(current, next.state)
        visited.push(next)
        if (i === 0 && frontier.length < limit && replayableExit(current, next.state) && history.differs(current, next.state)) frontier.push(next.state)
      }
    }
    if (!history.widened) return visited
    for (let pass = 0; pass < 4; pass++) {
      const revision = history.revision
      for (const head of history.heads(m))
        for (const next of await transitions(head, false)) {
          history.transfer(head, next.state)
          visited.push(next)
        }
      if (history.revision === revision) return visited
    }
    markClassMissing(host, start, def, "public class heap did not converge within four widening passes")
    return visited
  }
  const present = constOf(nullish(root)) === false ? initial : fork(initial, not(nullish(root)))
  const main = await drive(root, present, false, cls.role === "constructor")
  if (!canSubclass) return main
  const abstract = cloneFlow(present)
  abstract.concrete = false
  const stub = m.allocate(abstract, "record", "subclass constructor", {
    classObject: { role: "constructor", definition: def },
    classOpenDispatch: true,
    classMembers: initial.heap.get(root.id)?.classMembers,
  })
  if (stub.kind !== "ref") return main
  // A subclass may call an inherited static implementation with its own
  // constructor as this. The base constructor still owns its private brand.
  return [...main, ...(await drive(stub, abstract, true))]
}

const asExpr = (paths: readonly Flow[]): ExprFlow[] =>
  paths.map(({ state, value, completion }) => ({ state, value: value ?? UNDEF, ...(completion === "throw" ? { thrown: true as const } : {}) }))
