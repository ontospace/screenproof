import { functionExpressions, visitDistinctExpressions } from "./reference-call-ir"
import { enumerateKeys, keySequence } from "./record-key-order"
import { sameView, metadataOf, seq, slotOf, tagOf, type ReferenceShape, type Snapshot } from "./reference-shapes"
import type { IrExpr, IrFunction } from "./types"

type Read = (e: IrExpr) => IrExpr
type Own = (e: IrExpr) => Snapshot | undefined

/** Track each consumed order, including the source of a shallow Map copy
 * or Object.fromEntries. A key read does not observe other dictionaries. */
export const observeOrder =
  (own: Own, reads: Set<string>): Own =>
  (expr) => {
    const snapshot = own(expr)
    if (snapshot?.shape.orderSlot) reads.add(snapshot.shape.key)
    return snapshot
  }

/** Comparing fresh identities still evaluates both operands. In particular,
 * Object.keys(x!) can throw before the reference comparison is reached. */
export const checkKeyOperands = (left: IrExpr, right: IrExpr, comparison: IrExpr, fresh: () => string): IrExpr =>
  [left, right].reduceRight<IrExpr>((body, value) => {
    let readsKeys = false
    visitDistinctExpressions(value, (e) => {
      if (e.kind === "call" && ["SpObjectKeys", "SpLiteralKeys", "SpFromEntries"].includes(e.name)) readsKeys = true
    })
    return readsKeys ? { kind: "let", name: fresh(), value, body } : body
  }, comparison)

/** Ordinary string-keyed Map storage projects into the same enumeration
 * as Object.fromEntries. The projection is maintained on the live heap only
 * when a source operation observes it. Recompute after inlining callees. */
export const observesKeyOrder = (fn: IrFunction): boolean => {
  let found = false
  for (const expr of functionExpressions(fn)) {
    visitDistinctExpressions(expr, (e) => {
      if (e.kind === "call" && e.name === "SpObjectKeys") found = true
    })
    if (found) return true
  }
  return false
}

const change = (name: "SpInsertKey" | "SpDeleteKey", keys: IrExpr, key: IrExpr): IrExpr => ({ kind: "call", name, args: [keys, key], returnType: keySequence })
const snapshotKeys = (ref: Snapshot | undefined): IrExpr | undefined =>
  ref && !ref.shape.option && ref.shape.orderSlot ? slotOf(ref.shape, ref.metadata, ref.shape.orderSlot) : undefined

export const readKeySnapshot = (expr: Extract<IrExpr, { kind: "call" }>, own: Own, read: Read, fail: (reason: string) => void): IrExpr => {
  const arg = expr.args[0]!
  const keys = snapshotKeys(own(arg))
  if (!keys) {
    fail("Object.keys needs a known enumerable string-key domain for this receiver.")
    return expr
  }
  // Keep the payload operand. Reading only the shadow would silently drop a
  // required optional selector, map domain check or source-call precondition.
  return { ...expr, args: [read(arg), keys] }
}

const initialOrder = (expr: IrExpr, own: Own, read: Read): IrExpr | undefined => {
  if (expr.kind === "map") return enumerateKeys(expr.entries.map((pair) => read(pair.key)))
  if (expr.kind === "call" && (expr.name === "MapCopy" || expr.name === "SpFromEntries") && expr.args[0]) return snapshotKeys(own(expr.args[0]))
  return
}

export const updateMapMetadata = (shape: ReferenceShape, metadata: IrExpr, payload: IrExpr, children: IrExpr[], fail: (reason: string) => void): IrExpr => {
  if (shape.orderSlot) {
    const keys = slotOf(shape, metadata, shape.orderSlot)
    if (payload.kind === "indexUpdate") children.push(change("SpInsertKey", keys, payload.index))
    else if (payload.kind === "map" && !payload.entries.length) children.push(seq([]))
    else if (payload.kind === "binop" && payload.op === "-" && payload.right.kind === "set" && payload.right.elems.length === 1)
      children.push(change("SpDeleteKey", keys, payload.right.elems[0]!))
    else fail("The Map edit cannot preserve the enumerable key sequence.")
  }
  return children.length ? metadataOf(shape, tagOf(shape, metadata), children) : metadata
}

export const mapMetadataSlots = (
  expr: IrExpr,
  expected: ReferenceShape,
  own: Own,
  read: Read,
  meta: (value: IrExpr, shape: ReferenceShape) => IrExpr | undefined
): IrExpr[] | undefined => {
  const slots: IrExpr[] = []
  const edge = expected.form.kind === "map" && expected.form.edge
  if (edge) {
    if (expr.kind === "call" && (expr.name === "MapCopy" || expr.name === "SpFromEntries") && expr.args[0]) {
      const base = own(expr.args[0])
      if (!base || base.shape.option || base.shape.form.kind !== "map" || !base.shape.form.edge || !sameView(base.shape.form.edge.shape, edge.shape)) return undefined
      if (expr.name === "MapCopy" && !sameView(base.shape, expected)) return undefined
      slots.push(slotOf(base.shape, base.metadata, base.shape.form.edge.slot))
    } else if (expr.kind === "map") {
      const entries: { key: IrExpr; value: IrExpr }[] = []
      for (const pair of expr.entries) {
        const identity = meta(pair.value, edge.shape)
        if (!identity) return undefined
        entries.push({ key: read(pair.key), value: identity })
      }
      slots.push({ kind: "map", entries })
    } else return undefined
  }
  if (expected.orderSlot) {
    const order = initialOrder(expr, own, read)
    if (!order) return undefined
    slots.push(order)
  }
  return slots
}
