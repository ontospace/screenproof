import type { Expression, FunctionLikeDeclaration } from "../../lang/ts"
import type { EffectBindings } from "./bindings"
import type { QueryKeyModel } from "./query-model"
import type { EffectUiDefinition } from "./ui-extract"

interface PageTrace {
  readonly trace: readonly string[]
  readonly witness?: Readonly<{ readonly field: readonly string[]; readonly first: "undefined"; readonly next: "null" }>
}

interface PageState {
  readonly active: readonly number[]
  readonly entries: ReadonlyMap<string, readonly (readonly number[])[]>
}

const encode = (model: QueryKeyModel, input: readonly number[]): string =>
  JSON.stringify(input.map((value, i) => (model.fields[i]?.encoding === "nullish" && value === 0 ? 1 : value)))

/** Explore every terminal ordering of filter selection and a page requested under the previous input. */
export const checkPageRace = (model: QueryKeyModel): { readonly states: number; readonly failure?: PageTrace } => {
  const first = model.fields.map(() => 0)
  let states = 0
  // With independent field equality, every collision has a witness differing
  // on a single field. 0 and 1 represent undefined and null on nullish fields.
  for (const [field, dimension] of model.fields.entries()) {
    for (const value of [1, 2]) {
      const next = first.map((item, i) => (i === field ? value : item))
      const initiatingKey = encode(model, first)
      const select = (state: PageState): PageState => ({ ...state, active: next })
      const settle = (state: PageState): PageState => ({
        ...state,
        entries: new Map([...state.entries, [initiatingKey, [...(state.entries.get(initiatingKey) ?? []), first]]]),
      })
      for (const actions of [
        [select, settle],
        [settle, select],
      ]) {
        let state: PageState = { active: first, entries: new Map() }
        for (const action of actions) {
          state = action(state)
          states += 1
          if (state.entries.get(encode(model, state.active))?.some((row) => row.some((item, i) => item !== state.active[i]))) {
            return {
              states,
              failure: {
                trace: ["request old page", ...actions.map((step) => (step === select ? "select changed filter" : "settle old page")), "read the selected entry"],
                ...(dimension.encoding === "nullish" && value === 1 ? { witness: { field: dimension.path, first: "undefined", next: "null" } } : {}),
              },
            }
          }
        }
      }
    }
  }
  return { states }
}

type KeyTerm =
  | { readonly kind: "value"; readonly value: string | number }
  | { readonly kind: "increment"; readonly key: string; readonly initial: number; readonly before: boolean }
  | { readonly kind: "concat"; readonly parts: readonly KeyTerm[] }
  | { readonly kind: "string"; readonly value: KeyTerm }

const keyTerm = async (bindings: EffectBindings, expression: Expression): Promise<KeyTerm | undefined> => {
  const { ts } = bindings.program
  const expr = await bindings.constValue(expression)
  if (ts.isStringLiteralLike(expr)) return { kind: "value", value: expr.text }
  if (ts.isNumericLiteral(expr)) {
    const value = Number(expr.text)
    return Number.isSafeInteger(value) ? { kind: "value", value } : undefined
  }
  if (ts.isTemplateExpression(expr)) {
    const parts: KeyTerm[] = [{ kind: "value", value: expr.head.text }]
    for (const span of expr.templateSpans) {
      const part = await keyTerm(bindings, span.expression)
      if (part === undefined) return undefined
      parts.push(part, { kind: "value", value: span.literal.text })
    }
    return { kind: "concat", parts }
  }
  if (
    ts.isCallExpression(expr) &&
    ts.isIdentifier(expr.expression) &&
    expr.expression.text === "String" &&
    ((await bindings.program.symbolOf(expr.expression))?.declarations?.every((decl) => decl.getSourceFile().isDeclarationFile) ?? true) &&
    expr.arguments.length === 1 &&
    expr.arguments[0] !== undefined
  ) {
    const value = await keyTerm(bindings, expr.arguments[0])
    return value === undefined ? undefined : { kind: "string", value }
  }
  if ((ts.isPostfixUnaryExpression(expr) || ts.isPrefixUnaryExpression(expr)) && expr.operator === ts.SyntaxKind.PlusPlusToken && ts.isIdentifier(expr.operand)) {
    const d = (await bindings.program.symbolOf(expr.operand))?.valueDeclaration
    if (
      d === undefined ||
      !ts.isVariableDeclaration(d) ||
      d.initializer === undefined ||
      !ts.isNumericLiteral(d.initializer) ||
      !ts.isVariableDeclarationList(d.parent) ||
      (d.parent.flags & ts.NodeFlags.Let) === 0
    )
      return undefined
    if (!ts.isVariableStatement(d.parent.parent) || !ts.isSourceFile(d.parent.parent.parent)) return undefined
    const initial = Number(d.initializer.text)
    const key = await bindings.identity(expr.operand)
    return key === undefined || !Number.isSafeInteger(initial) || !Number.isSafeInteger(initial + 2)
      ? undefined
      : { kind: "increment", initial, key, before: ts.isPrefixUnaryExpression(expr) }
  }
  return undefined
}

const evaluate = (term: KeyTerm, store: Map<string, number>): number | string => {
  switch (term.kind) {
    case "value":
      return term.value
    case "concat":
      return term.parts.map((part) => String(evaluate(part, store))).join("")
    case "string":
      return String(evaluate(term.value, store))
    case "increment": {
      const current = store.get(term.key) ?? term.initial
      store.set(term.key, current + 1)
      return term.before ? current + 1 : current
    }
  }
}

/** Replay two appearances of the same item against supported stateful key callbacks. */
export const repeatedPageWitness = async (bindings: EffectBindings, def: EffectUiDefinition): Promise<readonly string[] | undefined> => {
  const raw = def.options?.get("key")
  const { ts } = bindings.program
  const fn: FunctionLikeDeclaration | undefined = raw === undefined ? undefined : ts.isMethodDeclaration(raw) ? raw : await bindings.functionOf(raw as Expression)
  if (fn?.body === undefined) return undefined
  const returned =
    ts.isBlock(fn.body) && fn.body.statements.length === 1 && fn.body.statements[0] !== undefined && ts.isReturnStatement(fn.body.statements[0])
      ? fn.body.statements[0].expression
      : ts.isBlock(fn.body)
        ? undefined
        : fn.body
  if (returned === undefined) return undefined
  const term = await keyTerm(bindings, returned)
  if (term === undefined) return undefined
  const store = new Map<string, number>()
  const seen = new Set<string>()
  const output: string[] = []
  for (const occurrence of [1, 2]) {
    const key = evaluate(term, store)
    if (typeof key !== "string") return undefined
    if (!seen.has(key)) {
      seen.add(key)
      output.push(`item from page ${occurrence}: key ${JSON.stringify(key)}`)
    }
  }
  return output.length === 2 ? output : undefined
}
