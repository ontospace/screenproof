import { childrenOf } from "./ir-children"
import { bindScope, type Scope } from "./reference-expressions"
import { variable, type Snapshot } from "./reference-shapes"
import type { IrExpr, IrFunction, IrParam, IrStmt, IrType } from "./types"

const usesOutsideOld = (e: IrExpr, name: string): boolean => (e.kind === "var" ? e.name === name : e.kind !== "old" && childrenOf(e).some((child) => usesOutsideOld(child, name)))

const local = (name: string, type: IrType, init: IrExpr, mutable = false): IrStmt => ({ kind: "varDecl", name, type, init, mutable })
const assign = (target: string, value: IrExpr): IrStmt => ({ kind: "assign", target, value })

// Keep the source parameter, local rebindings and the caller's view of
// the post-state separate. Primitive-map recursion quantifies over every
// possible shadow ID without needing a structural rank for cyclic values.
export const prepareReferenceViews = (
  fn: IrFunction,
  extraParams: readonly IrParam[],
  entry: Scope,
  rebindings: ReadonlySet<string>,
  tracksMutation: boolean,
  entryPristine: boolean,
  fresh: () => string
) => {
  const bodyPrelude: IrStmt[] = []
  if (fn.recursiveMap) for (const p of extraParams) bodyPrelude.push({ kind: "havoc", target: p.name, type: p.type, referenceMetadata: true })
  const postStateOutputs: IrParam[] = []
  const postAssignments: IrStmt[] = []
  const frames = new Map<string, IrExpr>()
  const immutableEntryShadows = new Set(extraParams.map((param) => param.name))
  let bodyEntry: Scope = { ...entry, entryOnly: false }
  let postEntry: Scope = { ...entry, entryOnly: false }

  const copyView = (ref: Snapshot, type: IrType): Snapshot => {
    const data = fresh()
    const metadata = fresh()
    bodyPrelude.push(local(data, type, ref.value, true), local(metadata, ref.shape.metadata, ref.metadata, true))
    return { ...ref, value: variable(data), metadata: variable(metadata) }
  }
  for (const [source, ref] of entry.refs) {
    if ((!tracksMutation || entryPristine) && !rebindings.has(source)) continue
    const type = entry.types.get(source)!
    const rebound = rebindings.has(source)
    const copy = copyView(ref, type)
    const { origin: _origin, ...unknownOrigin } = copy
    bodyEntry = bindScope(bodyEntry, source, type, rebound ? unknownOrigin : copy)
    if (!tracksMutation || entryPristine || (!fn.recursiveMap && !fn.ensures.some((e) => usesOutsideOld(e, source)))) continue
    // A parameter rebind changes the local slot. The caller still owns the
    // object supplied at entry, whose later heap updates a contract can see.
    const observer = rebound ? copyView(ref, type) : copy
    if (rebound) bodyEntry = bindScope(bodyEntry, fresh(), type, observer)
    const dataOut = fresh()
    const metaOut = fresh()
    postStateOutputs.push({ name: dataOut, type, sourceParameter: source }, { name: metaOut, type: ref.shape.metadata })
    postAssignments.push(assign(dataOut, observer.value), assign(metaOut, observer.metadata))
    if (observer.value.kind === "var") frames.set(observer.value.name, { kind: "binop", op: "==", left: variable(dataOut), right: ref.value, snapshotEquality: true })
    postEntry = bindScope(postEntry, source, type, { ...ref, value: variable(dataOut), metadata: variable(metaOut) })
  }

  return { bodyPrelude, postStateOutputs, postAssignments, frames, immutableEntryShadows, bodyEntry, postEntry }
}
