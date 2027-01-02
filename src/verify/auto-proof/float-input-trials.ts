import { questionTokenOf } from "../../lang/ts/compat"
import { parameters } from "./float-functions"
import { TextInputs } from "./float-input-search"
import { concreteValue, nullish, num, STEP_LIMIT, textValue, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"
import { constOf, literal, term, type Term } from "./float-terms"
import { typedArrayAnnotation } from "./float-types"
import type { TsNode } from "../ast-utils"

export interface InputTrial {
  readonly library?: import("./float-input-library").TrialLibrary
  readonly call: string
  readonly prepare: (m: FloatModel, s: FlowState) => Promise<Value[] | undefined>
  readonly observe: NonNullable<FloatModel["compareInput"]>
  readonly expand?: (model: FloatModel) => void
}

// Try the boundary in each executed numeric comparison, including the
// nearest integer on either side. The candidate is only a proposal for
// the next fresh replay. No interval or integrality assumption is made.
const numbers = function* (name: string, singleton = false): Generator<InputTrial> {
  const seeds = new Set([0])
  const seen = new Map<TsNode, Set<TsNode>>()
  for (const seed of seeds) {
    yield {
      call: name + "(" + JSON.stringify(singleton ? [seed] : seed) + ")",
      async prepare(m, s) {
        if (!singleton) return [num(seed)]
        const vector = m.allocate(s, "array", "input array", { length: literal(1) })
        if (vector.kind !== "ref") return
        s.heap.edit(vector.id).fields.set("0", num(seed))
        return [vector]
      },
      observe(node, _op, a, b, _result, invocation) {
        const caller = invocation ?? node
        const x = concreteValue(a),
          y = concreteValue(b)
        const target = x === seed ? y : y === seed ? x : undefined
        if (typeof target !== "number" || !Number.isFinite(target)) return
        const contexts = seen.get(node) ?? new Set()
        if (contexts.has(caller)) return
        contexts.add(caller)
        seen.set(node, contexts)
        for (const n of [target, target + 1, target - 1]) if (Number.isFinite(n)) seeds.add(n)
      },
    }
  }
}

type Parameter = import("../../lang/ts").ParameterDeclaration

// Keep the declared object and its aliasing semantics. Fix only one
// mandatory Uint8Array field or the input array itself. Demand the same
// length constraint and initial byte values on the ordinary typed heap.
const buffers = function* (name: string, head: Parameter, field?: string): Generator<InputTrial> {
  const cases = new Map<string, number[]>([["", []]])
  const visited = new Map<TsNode, Set<string>>()
  const add = (data: number[]) => cases.set(data.join(","), data)
  for (const data of cases.values()) {
    const origin = new WeakMap<Term, number>()
    const argument = "new Uint8Array(" + JSON.stringify(data) + ")"
    yield {
      call: field === undefined ? name + "(" + argument + ")" : name + " with " + head.name.getText() + "." + field + " = " + argument,
      async prepare(m, s) {
        const arg = await m.fromAnnotation(s, await m.prog.checker.getTypeAtLocation(head), head.type, head.name.getText(), true)
        if (arg.kind !== "ref" || constOf(nullish(arg)) !== false) return
        const target = field === undefined ? arg : await m.getField(s, arg.id, field)
        if (target.kind !== "ref" || constOf(nullish(target)) !== false) return
        const o = s.heap.edit(target.id)
        if (!o.input || o.epoch || !o.length || o.typedArrayKind !== "Uint8Array" || constOf(o.dense) !== true) return
        const length = literal(data.length)
        s.facts.push(term("eq", o.length, length))
        o.length = length
        for (const [i, n] of data.entries()) {
          // An indexed read wraps its payload with fresh presence bits.
          // Give each byte its own literal identity so provenance survives
          // that read without tagging the interned constant for every 0.
          const scalar = { ...literal(n) }
          origin.set(scalar, i)
          o.fields.set(String(i), num(scalar))
        }
        return [arg]
      },
      observe(node, op, a, b, result) {
        const edit = (left: Value, right: Value) => {
          const n = concreteValue(right)
          if (typeof n !== "number" || !Number.isSafeInteger(n) || n < 0) return
          const index = left.kind === "number" ? origin.get(left.scalar) : undefined
          if (index === undefined && concreteValue(left) !== data.length) return
          const role = (index === undefined ? "length" : "element") + String(concreteValue(result))
          const contexts = visited.get(node) ?? new Set()
          if (contexts.has(role)) return
          contexts.add(role)
          visited.set(node, contexts)
          if (index === undefined) {
            for (const length of [n, n + 1])
              if (length <= STEP_LIMIT && length !== data.length) {
                const other = data.slice(0, length)
                while (other.length < length) other.push(0)
                add(other)
              }
          } else if (n <= 255 && op.includes("=") && n !== data[index]) {
            // A uniform suffix can cross a run of repeated comparisons.
            add(data.slice().fill(n, index))
            add(data.with(index, n))
          }
        }
        edit(a, b)
        edit(b, a)
      },
    }
  }
}

export const inputTrials = async function* (m: FloatModel, fn: Fn, name: string): AsyncGenerator<InputTrial> {
  const { ts, prog } = m
  const { checker } = prog
  const [head, ...rest] = parameters(ts, fn)
  if (!head || head.dotDotDotToken) return
  const body = await checker.getTypeAtLocation(head)
  const required = (p: Parameter) => !p.initializer && !p.questionToken && !p.dotDotDotToken
  const cursor = rest[0] && required(rest[0]) && (await checker.getTypeAtLocation(rest[0])).flags === ts.TypeFlags.Number
  if (rest.slice(cursor ? 1 : 0).some(required)) return
  // For unknown iterables, a real array can witness a concrete arm even
  // when no summary exists for a user-defined iteration protocol. Use
  // the element's comparisons to generate new values in later trials.
  const open =
    (!head.type || head.type.kind === ts.SyntaxKind.AnyKeyword || head.type.kind === ts.SyntaxKind.UnknownKeyword) && body.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)
  const element = (await checker.isArrayType(body)) ? await checker.getIndexTypeOfType(body, ts.IndexKind.Number) : undefined
  if (!cursor && (open || (element && (await checker.isTypeAssignableTo(await checker.getNumberType(), element))))) yield* numbers(name, true)
  if (await checker.isTypeAssignableTo(await checker.getStringType(), body)) {
    const search = new TextInputs()
    for (const text of search.cases) {
      for (const i of cursor ? new Set([text.length, 0]) : [undefined]) {
        yield {
          call: name + "(" + JSON.stringify(text) + (i === undefined ? "" : ", " + i) + ")",
          prepare: async () => (i === undefined ? [textValue(text)] : [textValue(text), num(i)]),
          ...search.trace(text),
        }
      }
    }
  }
  if (cursor) return
  if (body.flags === ts.TypeFlags.Number) yield* numbers(name)
  if (head.type && (await typedArrayAnnotation(prog, head.type)) === "Uint8Array") yield* buffers(name, head)
  if (!ts.isIdentifier(head.name) || !(body.flags & ts.TypeFlags.Object)) return
  for (const property of await body.getProperties()) {
    const d = property.valueDeclaration
    if (!d || (!ts.isPropertySignature(d) && !ts.isPropertyDeclaration(d)) || !d.type || questionTokenOf(d) || !ts.isIdentifier(d.name)) continue
    if ((await typedArrayAnnotation(prog, d.type)) === "Uint8Array") yield* buffers(name, head, d.name.text)
  }
}
