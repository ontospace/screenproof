// Tagged templates evaluate every substitution before the tag starts
// coercing them. The token's cooked text loses backslashes and invalid
// escape sequences. The raw template value only normalizes CR and CRLF.
import { flatMapAsync } from "../../lang/ts/async"
import type { NoSubstitutionTemplateLiteral, PropertyAccessExpression, TaggedTemplateExpression, TemplateLiteralLikeNode } from "../../lang/ts"
import { RegExpParser } from "@eslint-community/regexpp"
import { unwrapExpr } from "../ast-utils"
import { argumentsOf, one, step, type ExprHost } from "./float-expr"
import { applyFunction } from "./float-functions"
import { concreteValue, nullish, OBJECT, symbolCell, textValue, value, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { liveBuiltin } from "./float-primitives"
import { nonNullSymbol } from "./float-symbols"
import { constOf } from "./float-terms"

const raw = (part: TemplateLiteralLikeNode | NoSubstitutionTemplateLiteral) =>
  (part.rawText ?? part.getText().slice(1, part.getText().endsWith("${") ? -2 : -1)).replace(/\r\n?/g, "\n")
const failure = (state: FlowState): ExprFlow[] => [{ state, value: OBJECT, thrown: true }]
const primitiveText = (item: Value) => {
  const primitive = concreteValue(item)
  return primitive !== undefined || constOf(item.undef) === true ? String(primitive) : undefined
}

const stringify = async (host: ExprHost, tag: PropertyAccessExpression, s: FlowState, item: Value, frame?: Frame): Promise<ExprFlow[]> => {
  const convert = async (state: FlowState, result: Value) => {
    if (nonNullSymbol(result)) return failure(state)
    const text = primitiveText(result)
    if (text !== undefined) return await one(state, textValue(text))
    state.gaps.add("unresolved String.raw substitution conversion")
    await host.model.opaqueEffects(state, "String.raw ToString", [result], false)
    return await one(state, host.model.unknown("String.raw substitution"))
  }
  // Only dispatch a known, concrete conversion on a closed ordinary
  // object. A receiver with getters, a class or an unresolved prototype
  // can run additional user code during GetMethod.
  const store = item.kind === "ref" && constOf(nullish(item)) === false ? s.heap.get(item.id) : undefined
  if (store?.kind === "record" && !store.classObject && !store.external && !store.computed && !store.openFields && !store.getters?.size) {
    const exotic = store.fields.get(Symbol.toPrimitive)
    const hook = exotic ?? store.fields.get("toString")
    if (hook?.kind === "fn" && constOf(nullish(hook)) === false)
      return await step(await applyFunction(host, hook, tag, exotic ? [textValue("string")] : [], s, frame, item), async (st, result) => {
        if (exotic && result.kind === "ref" && constOf(nullish(result)) === false) return failure(st)
        return await convert(st, result)
      })
  }
  return await convert(s, item)
}

export const rawTemplate = async (host: ExprHost, node: TaggedTemplateExpression, s: FlowState, frame?: Frame): Promise<ExprFlow[] | undefined> => {
  const { model: m } = host
  const tag = unwrapExpr(m.ts, node.tag)
  if (!m.ts.isPropertyAccessExpression(tag) || tag.name.text !== "raw" || !(await liveBuiltin(m, tag.expression, "String"))) return
  const cell = await symbolCell(m, unwrapExpr(m.ts, tag.expression))
  if (cell && (s.cells.has(cell) || s.startupProjection?.has(cell))) return
  const { template } = node
  if (m.ts.isNoSubstitutionTemplateLiteral(template)) return await one(s, textValue(raw(template)))
  const spans = template.templateSpans
  return await flatMapAsync(
    await argumentsOf(
      host,
      spans.map((span) => span.expression),
      s,
      frame
    ),
    async (r): Promise<ExprFlow[]> => {
      if (r.thrown) return [{ state: r.state, value: r.values.at(-1) ?? OBJECT, thrown: true }]
      let paths = await one(r.state, textValue(raw(template.head)))
      for (const [i, span] of spans.entries()) {
        paths = await step(
          paths,
          async (st, prefix) =>
            await step(await stringify(host, tag, st, r.values[i]!, frame), async (next, text) => {
              if (prefix.kind === "string" && prefix.text !== undefined && text.kind === "string" && text.text !== undefined)
                return await one(next, textValue(prefix.text + text.text + raw(span.literal)))
              return await one(next, m.unknown("String.raw result"))
            })
        )
      }
      return paths
    }
  )
}

const parser = new RegExpParser({ ecmaVersion: 2025 })

// Parse the constructor's pattern text directly. It need not be a legal
// slash-delimited literal. Do not run an arbitrary regular expression.
export const constructPattern = async (s: FlowState, args: readonly Value[]): Promise<ExprFlow[] | undefined> => {
  const [pattern, options] = args
  const source = !pattern || constOf(pattern.undef) === true ? "" : primitiveText(pattern)
  if (pattern && nonNullSymbol(pattern)) return failure(s)
  if (source === undefined) return
  const flags = !options || constOf(options.undef) === true ? "" : primitiveText(options)
  if (options && nonNullSymbol(options)) return failure(s)
  if (flags === undefined) return
  try {
    const parsed = parser.parseFlags(flags)
    parser.parsePattern(source, 0, source.length, parsed)
    return await one(s, value({ kind: "regex", source, flags }))
  } catch (error) {
    if (error instanceof SyntaxError) return failure(s)
    return undefined
  }
}
