// Evaluate a reference once. A read-modify-write obtains the old value before
// the RHS. A plain store only needs the base and the converted property key.
import { flatMapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { declaredAccessor } from "./float-class-projection"
import { capturedValue } from "./float-class-scope"
import { classAt, classWrite, propertyKey } from "./float-classes"
import { readElement, writeIndex, setProperty } from "./float-collections"
import { demand } from "./float-demand"
import { commonJsBinding } from "./float-commonjs"
import { choosePath, evaluate, one, readProperty, step, type ExprHost } from "./float-expr"
import { cloneFlow, fork, nullish, num, OBJECT, symbolCell, UNDEF, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { dynamicProperty, fieldHistory, literalKey } from "./float-records"
import { missingStartupBinding } from "./float-startup"
import type { JsPropertyKey } from "./float-symbols"
import { constOf, knownGuard, literal, not, type Term } from "./float-terms"

interface RefFlow {
  readonly state: FlowState
  readonly thrown?: true
  readonly target: Value
  readonly put: (state: FlowState, rhs: Value) => Promise<readonly ExprFlow[]>
}
export const reference = async (host: ExprHost, s: FlowState, expr: TsExpression, frame?: Frame, read = true): Promise<RefFlow[]> => {
  const m = host.model
  const { ts } = m
  const n = unwrapExpr(ts, expr)
  if (ts.isIdentifier(n)) {
    const key = await symbolCell(m, n)
    const scope = host.lexical?.scope ?? frame?.scope
    const old = read && key !== undefined ? (capturedValue(m, s, scope, key) ?? s.cells.get(key) ?? (await commonJsBinding(m, s, n))) : undefined
    return [
      {
        state: s,
        target: old ?? (read && s.startupProjection ? missingStartupBinding(m, s, n.text) : UNDEF),
        put: async (out, rhs) => {
          if (key === undefined) out.gaps.add(`unresolved assignment ${n.getText()}`)
          else if (scope?.bindings.has(key)) {
            if (scope.bindings.get(key) !== null) return [{ state: out, value: OBJECT, thrown: true }]
            out.gaps.add("write to a captured class binding")
          } else {
            if (out.startupProjection && !out.cells.has(key)) missingStartupBinding(m, out, n.text)
            out.cells.set(key, rhs)
          }
          return await one(out, rhs)
        },
      },
    ]
  }
  if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) {
    const failed = (st: FlowState, err: Value = OBJECT): RefFlow => ({ state: st, target: err, thrown: true, put: async () => [] })
    return await flatMapAsync(await evaluate(host, n.expression, s, frame), async (out): Promise<RefFlow[]> => {
      if (out.thrown) return [failed(out.state, out.value)]
      const receiver = demand(out.state, out.value),
        absent = nullish(receiver)
      const property = async (st: FlowState, key?: JsPropertyKey, index?: Term, dynamic?: Value, privateName = false): Promise<RefFlow[]> => {
        // A compound assignment obtains the old value before the RHS.
        // Simple assignment evaluates the RHS before PutValue can throw.
        const empty = knownGuard(st.facts, absent)
        if (read && empty === true) return [failed(st)]
        const recorded = read && empty === undefined ? fork(st, not(absent)) : st
        const branches: RefFlow[] = read && empty === undefined ? [failed(fork(st, absent))] : []
        const prior = !read
          ? await one(recorded, UNDEF)
          : dynamic && receiver.kind === "opaque" && ts.isElementAccessExpression(n)
            ? await one(recorded, await readElement(m, recorded, n, receiver, dynamic, frame))
            : key === undefined
              ? await one(
                  recorded,
                  index === undefined
                    ? dynamic && receiver.kind === "ref" && recorded.heap.has(receiver.id) && !classAt(recorded, receiver)
                      ? fieldHistory(m, recorded.heap.get(receiver.id)!, dynamic)
                      : m.unknown("computed assignment target")
                    : ts.isElementAccessExpression(n)
                      ? await readElement(m, recorded, n, receiver, num(index), frame)
                      : m.unknown("numeric assignment target")
                )
              : await readProperty(host, recorded, receiver, key, n, frame, privateName)
        for (const path of prior) {
          if (path.thrown) {
            branches.push(failed(path.state, path.value))
            continue
          }
          branches.push({
            state: path.state,
            target: path.value,
            put: async (result, rhs) => {
              const update = async (end: FlowState) => {
                end.heap.invalidateObservations()
                const object = receiver.kind === "ref" ? end.heap.get(receiver.id) : undefined
                if (object?.namespace) return [{ state: end, value: OBJECT, thrown: true as const }]
                if (key !== undefined) {
                  const accessor = await classWrite(host, end, receiver, key, rhs, n, frame, privateName)
                  if (accessor) return accessor
                  const member = await declaredAccessor(m, end, receiver, key)
                  if (member?.unknown) return await one(end, rhs)
                  if (member)
                    return member.set
                      ? await step(await host.invoke(member.set, n, [rhs], end, frame, receiver), async (at) => await one(at, rhs))
                      : [{ state: end, value: OBJECT, thrown: true as const }]
                }
                if (receiver.kind === "ref" && (object?.kind === "record" || object?.kind === "array") && key === "__proto__" && !object.fields.has(key)) {
                  end.gaps.add(object.kind + " prototype replacement is unmodelled")
                  end.heap.edit(receiver.id).openFields = true
                  return await one(end, rhs)
                }
                const before = cloneFlow(end)
                const valid =
                  index !== undefined && receiver.kind === "ref" && object?.kind === "array"
                    ? await writeIndex(m, end, end.heap.edit(receiver.id), index, rhs)
                    : key !== undefined
                      ? await setProperty(m, end, receiver, key, rhs)
                      : dynamic
                        ? await dynamicProperty(m, end, receiver, dynamic, rhs)
                        : undefined
                if (valid === undefined) {
                  await m.opaqueEffects(end, "unknown property assignment", [receiver], false)
                  if (key !== undefined) end.gaps.add("property write target is unmodelled")
                }
                return await checkedWrite(before, end, valid, rhs)
              }
              return read ? await update(result) : await choosePath(result, absent, async (none) => [{ state: none, value: OBJECT, thrown: true }], update)
            },
          })
        }
        return branches
      }
      if (ts.isPropertyAccessExpression(n))
        return await property(out.state, await propertyKey(m, n.name, host.lexical?.scope ?? frame?.scope), undefined, undefined, ts.isPrivateIdentifier(n.name))
      return await flatMapAsync(await evaluate(host, n.argumentExpression, out.state, frame), async (key) => {
        if (key.thrown) return [failed(key.state, key.value)]
        if (key.value.kind === "number" && constOf(nullish(key.value)) === false && receiver.kind === "ref" && key.state.heap.get(receiver.id)?.kind === "array")
          return await property(key.state, undefined, key.value.scalar)
        const name = literalKey(key.value)
        if (typeof name === "string" && /^(?:0|[1-9]\d*)$/.test(name) && Number(name) < 0xffff_ffff && receiver.kind === "ref" && key.state.heap.get(receiver.id)?.kind === "array")
          return await property(key.state, undefined, literal(Number(name)))
        return await property(key.state, name, undefined, key.value)
      })
    })
  }
  s.gaps.add(`assignment target ${n.getText()} is unmodelled`)
  return [{ state: s, target: m.unknown("assignment target"), put: one }]
}

const checkedWrite = async (before: FlowState, after: FlowState, guard: Term | undefined, rhs: Value): Promise<ExprFlow[]> => {
  if (guard === undefined || constOf(guard) === true) return await one(after, rhs)
  const failed: ExprFlow = { state: fork(before, not(guard)), value: OBJECT, thrown: true }
  return constOf(guard) === false ? [failed] : [...(await one(fork(after, guard), rhs)), failed]
}
