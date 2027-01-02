import { flatMapAsync } from "../../lang/ts/async"
import { constructPattern } from "./float-templates"
// Evaluate the constructor and its arguments before entering the allocated instance.
import type { NewExpression } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { cardinality, fromIteration } from "./float-cardinality"
import { readIndexed, seedMapEntry } from "./float-collections"
import { argumentsOf, choosePath, evaluate, one, step, type ExprHost } from "./float-expr"
import { lengthsOf, nullish, OBJECT, UNDEF, type ExprFlow, type FlowState, type Frame } from "./float-model"
import { allocateArray, isAllocationName, liveBuiltin } from "./float-primitives"
import { newPromise } from "./float-promises"
import { classAt, constructClass } from "./float-classes"
import { constOf, literal, ONE, ZERO } from "./float-terms"
import { parameterValues } from "./float-arguments"
import { symbolReceiver } from "./float-symbols"

export const lowerNew = async (host: ExprHost, node: NewExpression, s: FlowState, frame?: Frame): Promise<ExprFlow[]> => {
  const { model: m } = host
  const { ts } = m
  const callee = unwrapExpr(ts, node.expression)
  return await step(
    await evaluate(host, node.expression, s, frame),
    async (at, target) =>
      await flatMapAsync(await argumentsOf(host, node.arguments ?? [], at, frame), async (out) => {
        if (out.thrown) return [{ state: out.state, value: out.values.at(-1) ?? UNDEF, thrown: true as const }]
        const cls = classAt(out.state, target)
        if (out.tail) {
          const receiver = target.kind === "ref" ? out.state.heap.get(target.id) : undefined
          if (cls?.role === "constructor" && !receiver?.classInvalidated && !receiver?.classOpenDispatch && constOf(nullish(target)) === false) {
            const ctor = cls.definition.ctor
            const args = ctor !== undefined ? await parameterValues(m, out.state, ctor, out.values, out.tail) : out.values
            if (args !== undefined) return await constructClass(host, out.state, node, cls.definition, args, { frame, packed: true })
          }
          out.state.gaps.add("unresolved variadic constructor")
          await m.opaqueEffects(out.state, "variadic constructor", [...out.values, out.tail], false)
          return await one(out.state, m.unknown("constructor result"))
        }
        if (cls?.role === "constructor") {
          if (target.kind === "ref" && (out.state.heap.get(target.id)?.classInvalidated || out.state.heap.get(target.id)?.classOpenDispatch)) {
            out.state.gaps.add("class constructor identity is unresolved")
            return await one(out.state, m.unknown("constructor result"))
          }
          return await choosePath(
            out.state,
            nullish(target),
            async (bad) => [{ state: bad, value: OBJECT, thrown: true }],
            async (ok) => await constructClass(host, ok, node, cls.definition, out.values, { frame })
          )
        }
        if (cls || (target.kind === "ref" && symbolReceiver(out.state, target.id))) return [{ state: out.state, value: OBJECT, thrown: true }]
        if (constOf(nullish(target)) === true || target.kind === "bool" || target.kind === "number" || target.kind === "string" || target.kind === "symbol")
          return [{ state: out.state, value: OBJECT, thrown: true }]
        if (ts.isIdentifier(callee) && (await liveBuiltin(m, callee, callee.text))) {
          // With no arguments the standard decoder allocates a fresh UTF-8
          // decoder. Its internal slots are not enumerable record fields.
          // Leave its prototype operations opaque pending a stream model.
          if (m.replayingInput && callee.text === "TextDecoder" && !out.values.length && !(await m.prog.symbolOf(callee)))
            return await one(out.state, m.allocate(out.state, "record", node.getText(), { openFields: true }))
          if (callee.text === "RegExp") {
            const binding = await m.prog.symbolId(callee)
            if (!binding || (!at.cells.has(binding) && !at.startupProjection?.has(binding))) {
              const pattern = await constructPattern(out.state, out.values)
              if (pattern) return pattern
            }
          }
          // The one-number constructor clips a time value without consulting
          // the system clock, parser or local time zone. Other overloads
          // remain on the opaque constructor path.
          if (m.replayingInput && callee.text === "Date" && out.values.length === 1) {
            const first = out.values[0]!
            const epoch = first.kind === "number" && constOf(nullish(first)) === false ? constOf(first.scalar) : undefined
            if (typeof epoch === "number") return await one(out.state, m.allocate(out.state, "record", node.getText(), { dateValue: new Date(epoch).getTime(), openFields: true }))
          }
          if (callee.text === "Promise") return await newPromise(host, out.state, node, out.values[0] ?? UNDEF, frame)
          if (isAllocationName(callee.text)) {
            const allocated = allocateArray(m, out.state, node, callee.text, out.values, frame)
            return await choosePath(
              out.state,
              allocated.valid,
              async (s) => await one(s, allocated.result),
              async (s) => [{ state: s, value: OBJECT, thrown: true }]
            )
          }
          if (callee.text === "Map" || callee.text === "Set") {
            const isSet = callee.text === "Set",
              init = out.values[0] ?? UNDEF
            const empty = constOf(nullish(init)) === true
            const store = m.allocate(out.state, "map", node.getText(), { isSet, mapCleared: empty, ...(empty ? { cardinality: ZERO } : {}) })
            if (store.kind === "ref" && init.kind === "ref" && constOf(nullish(init)) === false) {
              const object = out.state.heap.edit(store.id)
              const source = out.state.heap.get(init.id)
              const length = source?.kind === "array" ? lengthsOf(init, out.state) : undefined
              const n = constOf(length)
              if (source?.kind === "map" && (source.isSet === isSet || isSet)) {
                const prior = out.state.heap.edit(init.id)
                object.cardinality = cardinality(m, out.state, prior)
                if (source.isSet === isSet) {
                  object.mapCleared = prior.mapCleared
                  if (prior.mapOrderKnown !== undefined) object.mapOrderKnown = prior.mapOrderKnown
                  for (const [k, entry] of prior.entries) object.entries.set(k, entry)
                }
              } else if (length !== undefined && typeof n === "number" && n <= 128) {
                object.mapCleared = true
                object.cardinality = ZERO
                for (let i = 0; i < n; i++) {
                  const item = await readIndexed(m, out.state, init, literal(i))
                  if (!isSet && item.kind !== "ref") {
                    object.mapCleared = false
                    object.entries.clear()
                    fromIteration(m, out.state, object, length)
                    break
                  }
                  await seedMapEntry(
                    m,
                    out.state,
                    object,
                    isSet ? item : await readIndexed(m, out.state, item, literal(0)),
                    isSet ? item : await readIndexed(m, out.state, item, ONE)
                  )
                }
              } else if (length !== undefined) fromIteration(m, out.state, object, length)
            }
            return await one(out.state, store)
          }
          if (callee.text === "Error") return await one(out.state, OBJECT)
        }
        await m.opaqueEffects(out.state, "constructor", out.values, false)
        return await one(out.state, m.unknown(`constructor ${node.getText()}`))
      })
  )
}
