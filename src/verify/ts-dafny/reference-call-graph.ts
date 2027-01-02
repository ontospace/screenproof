import { mapAsync } from "../../lang/ts/async"
import { lowerExpressionMethods } from "./expression-methods"
import { projectKeyInputs } from "./key-input-projection"
import type { ExprLowerCtx } from "./lower-expr"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import { expandReferenceCalls } from "./reference-calls"
import { lowerReferenceIdentity } from "./reference-identity"
import { withRecursiveFrame } from "./recursive-map-frame"
import { createReferenceShapes } from "./reference-shapes"
import { proveScalarCongruence } from "./scalar-congruence"
import type { IrFunction, TrustBoundaryNote } from "./types"

/** Once lexical module resolution has found the bodies, close the set of
 * callers whose source needs to preserve identities across a boundary. */
export const lowerReferenceCalls = async (
  input: readonly IrFunction[],
  contexts: ReadonlyMap<string, ExprLowerCtx>,
  trustNotes: TrustBoundaryNote[],
  inputRefinements: ReadonlyMap<string, number>,
  helpers: readonly IrFunction[]
): Promise<IrFunction[]> => {
  const functions = input.map((fn) => withRecursiveFrame(fn, contexts.get(fn.dafnyName)!))
  const originals = new Map(functions.map((fn) => [fn.dafnyName, fn]))
  const shapes = createReferenceShapes(functions[0] ? contexts.get(functions[0].dafnyName)?.typeDecls : undefined)
  const used = new Set(originals.keys())
  const referenceInstantiations = new Set<string>()
  const localArrayEdits = new Set<string>()
  const callers = new Map<string, Set<string>>()
  const calls = new Map<string, Set<string>>()
  const markCall = (from: string, target: string): void => {
    const parents = callers.get(target) ?? new Set<string>()
    const edges = calls.get(from) ?? new Set<string>()
    parents.add(from)
    edges.add(target)
    callers.set(target, parents)
    calls.set(from, edges)
  }
  for (const fn of functions) {
    const ctx = contexts.get(fn.dafnyName)!
    for (const key of ctx.constTypes?.keys() ?? []) used.add(key)
    for (const key of ctx.typeDecls?.keys() ?? []) used.add(key)
    for (const param of fn.params) used.add(param.name)
    visitStatements(fn.body, (stmt) => {
      if (stmt.kind === "varDecl" || stmt.kind === "ghost") used.add(stmt.name)
      if (stmt.kind === "havoc" || stmt.kind === "assign") used.add(stmt.target)
    })
    for (const expression of functionExpressions(fn))
      visitDistinctExpressions(expression, (part) => {
        if (part.kind === "call" && originals.has(part.name)) markCall(fn.dafnyName, part.name)
        if (part.kind === "call" && part.arrayEdit) localArrayEdits.add(fn.dafnyName)
        if (part.kind === "call" && part.typeArguments?.some((type) => shapes.shapeOf(type) !== undefined)) referenceInstantiations.add(part.name)
        if (part.kind === "var" || part.kind === "let" || part.kind === "seqInit" || part.kind === "call") used.add(part.name)
        if (part.kind === "quant") for (const binding of part.vars) used.add(binding.name)
      })
  }
  const referenced = new Set(callers.keys())
  for (const helper of helpers)
    for (const expr of functionExpressions(helper))
      visitDistinctExpressions(expr, (e) => {
        if (e.kind === "call") referenced.add(e.name)
      })
  let sequence = 0
  const fresh = (prefix: string): string => {
    let name: string
    do {
      name = `${prefix}_${++sequence}`
    } while (used.has(name))
    used.add(name)
    return name
  }
  const returnTypes = new Map(functions.map((fn) => [fn.dafnyName, fn.returnType]))
  const context = (fn: IrFunction): ExprLowerCtx => ({ ...contexts.get(fn.dafnyName)!, freshTemp: fresh, fnReturnTypes: returnTypes })
  const previews = new Map(await mapAsync(functions, async (fn) => [fn.dafnyName, await lowerReferenceIdentity(fn, context(fn))]))
  const pending = functions
    .filter((fn) => {
      const preview = previews.get(fn.dafnyName)!
      return (
        localArrayEdits.has(fn.dafnyName) ||
        referenceInstantiations.has(fn.dafnyName) ||
        preview.fn.hasReferenceModel ||
        preview.reason !== undefined ||
        shapes.shapeOf(fn.returnType) !== undefined ||
        (fn.isMethod && fn.params.some((p) => shapes.shapeOf(p.type) !== undefined))
      )
    })
    .map((fn) => fn.dafnyName)
  const selected = new Set(pending)
  for (const name of pending) {
    for (const parent of callers.get(name) ?? []) {
      if (selected.has(parent)) continue
      selected.add(parent)
      pending.push(parent)
    }
  }

  const find = (name: string): IrFunction | undefined => originals.get(name)
  const expand = (name: string): IrFunction | undefined => (selected.has(name) ? find(name) : undefined)
  const finish = (lowered: { readonly fn: IrFunction; readonly reason?: string }, kind: TrustBoundaryNote["kind"]): IrFunction => {
    if (!lowered.reason) return lowered.fn
    const fn = lowered.fn
    const note: TrustBoundaryNote = { name: fn.name, reason: lowered.reason, line: fn.line, filePath: fn.filePath, kind }
    trustNotes.push(note)
    return { ...fn, trustNotes: [...fn.trustNotes, note] }
  }
  const composedFunctions = await mapAsync(functions, async (fn) => {
    const ctx = context(fn)
    const preview = previews.get(fn.dafnyName)!
    const lower = async (candidate: IrFunction): Promise<IrFunction> => {
      const root = referenced.has(fn.dafnyName) ? candidate : await projectKeyInputs(candidate, ctx, inputRefinements.get(fn.dafnyName), fresh)
      return finish(root === fn ? preview : await lowerReferenceIdentity(root, ctx), "unsupported-stmt")
    }
    if (!localArrayEdits.has(fn.dafnyName) && ![...(calls.get(fn.dafnyName) ?? [])].some((name) => selected.has(name))) return await lower(fn)
    const composed = await expandReferenceCalls(proveScalarCongruence(fn, ctx, find), ctx, find, expand, fresh)
    if (composed.reason !== undefined) return finish(composed, "unlowerable-call")
    for (const note of composed.fn.trustNotes) if (!fn.trustNotes.includes(note)) trustNotes.push(note)
    return await lower(composed.fn)
  })
  return lowerExpressionMethods(composedFunctions, fresh, functions[0] && contexts.get(functions[0].dafnyName)?.typeDecls)
}
