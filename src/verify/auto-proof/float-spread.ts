// Each spread exhausts its iterator before the next operand is evaluated.
// Freeze the sequence, preserving item identity, holes as undefined, and
// live length changes before (but never after) the spread.
import { choosePath, evaluate, one, step, type ExprHost } from "./float-expr"
import { snapshotArray } from "./float-array"
import { effectiveLength, loopSource, typedIterator } from "./float-enumeration"
import { lengthsOf, nullish, UNDEF, OBJECT, type ExprFlow, type FloatModel, type FlowState, type Frame, type Value } from "./float-model"
import { constOf, all, literal, term, validLength, ZERO } from "./float-terms"
import { demand } from "./float-demand"

const copied = (m: FloatModel, s: FlowState, operand: import("typescript").Expression, v: Value): Value => {
  if (v.kind === "iterator" && !v.snapshot) return m.allocate(s, "array", operand.getText(), { length: v.length, sample: v.sample })
  const src = loopSource(m, s, typedIterator(m, s, operand, v), false, operand.getText())
  const obj = src.kind === "ref" ? s.heap.get(src.id) : undefined
  const length = effectiveLength(s, src)
  if (!obj || !length) {
    s.gaps.add("spread source has no resolved built-in iterator")
    return m.unknown("spread result")
  }
  const snapshot = snapshotArray(m, s, obj)
  if (snapshot.kind === "ref") {
    const copy = s.heap.edit(snapshot.id)
    delete copy.live
    copy.length = length
    const en = copy.enumeration
    if (en?.domain === "array" && en.source?.kind === "ref") {
      const raw = s.heap.get(en.source.id)
      if (raw) copy.enumeration = { ...en, source: snapshotArray(m, s, raw) }
    }
  }
  return m.allocate(s, "array", "spread copy", { length, view: { kind: "slice", source: snapshot, start: ZERO } })
}
export const spreadLiteral = (host: ExprHost, s: FlowState, expr: import("typescript").ArrayLiteralExpression, frame?: Frame): ExprFlow[] =>
  spreadSequence(host, s, expr.elements, expr.getText(), frame)
export const spreadSequence = (host: ExprHost, s: FlowState, items: readonly import("typescript").Expression[], name: string, frame?: Frame): ExprFlow[] => {
  const m = host.model
  const { ts } = m
  let paths = one(s, UNDEF)
  for (const el of items) {
    const operand = ts.isSpreadElement(el) ? el.expression : el
    paths = step(paths, (prior, left) =>
      step(evaluate(host, operand, prior, frame), (st, v) => {
        const add = (state: FlowState): ExprFlow[] => {
          const cut = left === UNDEF ? ZERO : lengthsOf(left, state)
          const right = ts.isSpreadElement(el)
            ? copied(m, state, operand, v)
            : m.allocate(state, "array", "array item", {
                length: literal(1),
                fields: new Map([["0", v]]),
                ...(ts.isOmittedExpression(el) ? { holes: [0], dense: literal(false) } : {}),
              })
          const n = lengthsOf(right, state)
          if (!cut || !n) return one(state, m.unknown("unresolved concatenation"))
          // Concatenating a zero-length prefix is an identity, also for a
          // symbolic suffix. Preserve the original iteration shape and terms.
          if (constOf(cut) === 0)
            return choosePath(
              state,
              validLength(n),
              (ok) => one(ok, right),
              (err) => [{ state: err, thrown: true, value: OBJECT }]
            )
          const length = term("plus", cut, n)
          const dense = (a: Value) => (a.kind === "ref" ? (state.heap.get(a.id)?.dense ?? literal(false)) : literal(false))
          return choosePath(
            state,
            validLength(length),
            (ok) => one(ok, m.allocate(ok, "array", name, { length, dense: all([dense(left), dense(right)]), view: { kind: "concat", source: left, cut, right } })),
            (err) => [{ state: err, thrown: true, value: OBJECT }]
          )
        }
        return ts.isSpreadElement(el) ? choosePath(st, nullish(demand(st, v)), (err) => [{ state: err, thrown: true, value: OBJECT }], add) : add(st)
      })
    )
  }
  return paths
}
