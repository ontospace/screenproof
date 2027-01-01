import type { Expression, FunctionLikeDeclaration, Node } from "../../lang/ts"
import type { EffectBindings } from "./bindings"
import { expressionProp } from "./bindings"
import { safeDafnyIdent } from "../compose-helpers"
import type { EffectUiDefinition } from "./ui-extract"
import { uiOption } from "./ui-extract"

export interface KeyField {
  readonly path: readonly string[]
  readonly encoding: "scalar" | "nullish"
}
export interface QueryKeyModel {
  readonly fields: readonly KeyField[]
}
export interface PageKeyModel {
  readonly identityPath: readonly string[]
}

const BASIC_SCHEMA = new Set([
  "Schema.String",
  "Schema.NonEmptyString",
  "Schema.Boolean",
  "Schema.Number",
  "Schema.Finite",
  "Schema.Int",
  "Schema.Null",
  "Schema.Literal",
  "Schema.Literals",
])

const schemaFields = async (
  bindings: EffectBindings,
  expression: Expression,
  prefix: readonly string[],
  seen = new Set<Expression>(),
  normalizeTop = true
): Promise<readonly KeyField[] | undefined> => {
  const { ts } = bindings.program
  const value = await bindings.constValue(expression)
  if (seen.has(value)) return undefined
  seen.add(value)
  const p = await bindings.path(ts.isCallExpression(value) ? value.expression : value)
  if (p !== undefined && BASIC_SCHEMA.has(p)) return [{ path: prefix, encoding: "scalar" }]
  if (!ts.isCallExpression(value)) return undefined
  const arg = value.arguments[0]
  if (p === "Schema.Struct" && arg !== undefined) return await recordFields(bindings, arg, prefix, seen, normalizeTop)
  if ((p === "Schema.optional" || p === "Schema.optionalKey") && arg !== undefined) {
    const inner = await bindings.constValue(arg)
    if (ts.isCallExpression(inner) && (await bindings.path(inner.expression)) === "Schema.NullOr" && inner.arguments[0] !== undefined) {
      const nested = await schemaFields(bindings, inner.arguments[0], prefix, new Set(seen), normalizeTop)
      return nested !== undefined && nested.length === 1
        ? [{ path: prefix, encoding: p === "Schema.optional" && (!normalizeTop || prefix.length > 1) ? "nullish" : "scalar" }]
        : undefined
    }
    const nested = await schemaFields(bindings, arg, prefix, new Set(seen), normalizeTop)
    return nested?.length === 1 && nested[0]?.encoding === "scalar" ? nested : undefined
  }
  if (p === "Schema.NullOr" && arg !== undefined) {
    const nested = await schemaFields(bindings, arg, prefix, new Set(seen), normalizeTop)
    return nested !== undefined && nested.length === 1 && nested[0]?.encoding === "scalar" ? nested : undefined
  }
  return undefined
}

const recordFields = async (
  b: EffectBindings,
  expression: Expression,
  prefix: readonly string[],
  seen: ReadonlySet<Expression>,
  normalizeTop: boolean
): Promise<readonly KeyField[] | undefined> => {
  const props = await b.props(expression)
  if (props === undefined) return undefined
  const fields: KeyField[] = []
  for (const name of [...props.keys()].sort()) {
    const value = expressionProp(b, props, name)
    if (value === undefined) return undefined
    const inner = await schemaFields(b, value, [...prefix, name], new Set(seen), normalizeTop)
    if (inner === undefined) return undefined
    fields.push(...inner)
  }
  return fields
}

export const extractQueryKey = async (bindings: EffectBindings, def: EffectUiDefinition, normalizeTop = true): Promise<QueryKeyModel | undefined> => {
  if (def.options === undefined) return undefined
  const args = uiOption(bindings, def, "args")
  if (args === undefined) return { fields: [] }
  const fields = (await recordFields(bindings, args, [], new Set(), normalizeTop)) ?? (await schemaFields(bindings, args, [], new Set(), normalizeTop))
  return fields !== undefined && fields.length <= 32 ? { fields } : undefined
}

const terminalValue = (bindings: EffectBindings, fn: FunctionLikeDeclaration): Expression | undefined => {
  const { ts } = bindings.program
  if (fn.body === undefined) return undefined
  if (!ts.isBlock(fn.body)) return fn.body
  const last = fn.body.statements.at(-1)
  if (last === undefined || !ts.isReturnStatement(last)) return undefined
  if (!fn.body.statements.slice(0, -1).every((statement) => ts.isVariableStatement(statement) && (statement.declarationList.flags & ts.NodeFlags.Const) !== 0)) return undefined
  return last.expression
}

const propertyPath = async (bindings: EffectBindings, expression: Expression, parameter: Node): Promise<readonly string[] | undefined> => {
  const { ts } = bindings.program
  const node = await bindings.constValue(expression)
  if (ts.isIdentifier(node)) {
    if ((await bindings.identity(node)) === (await bindings.identity(parameter))) return []
    const decl = (await bindings.program.symbolOf(node))?.declarations?.[0]
    if (
      decl !== undefined &&
      ts.isBindingElement(decl) &&
      !decl.dotDotDotToken &&
      decl.initializer === undefined &&
      ts.isParameter(decl.parent.parent) &&
      decl.parent.parent.name === parameter
    ) {
      const n = decl.propertyName ?? decl.name!
      return ts.isIdentifier(n) || ts.isStringLiteral(n) ? [n.text] : undefined
    }
    return undefined
  }
  if (ts.isPropertyAccessExpression(node) && node.questionDotToken === undefined) {
    const base = await propertyPath(bindings, node.expression, parameter)
    return base !== undefined ? [...base, node.name.text] : undefined
  }
  if (ts.isElementAccessExpression(node) && node.questionDotToken === undefined) {
    const base = await propertyPath(bindings, node.expression, parameter)
    const key = await bindings.key(node.argumentExpression)
    return base !== undefined && key !== undefined ? [...base, key] : undefined
  }
  return undefined
}

// Query.items evaluates the real key callback on each item. For a pure projection,
// the key is a stable function of that same snapshot, including repeated occurrences.
export const extractPageKey = async (bindings: EffectBindings, def: EffectUiDefinition): Promise<PageKeyModel | undefined> => {
  const keyOption = def.options?.get("key")
  const { ts } = bindings.program
  const fn = keyOption === undefined ? undefined : ts.isMethodDeclaration(keyOption) ? keyOption : await bindings.functionOf(keyOption as Expression)
  const param = fn?.parameters[0]?.name
  if (fn === undefined || param === undefined || fn.parameters.length !== 1) return undefined
  const result = terminalValue(bindings, fn)
  if (result === undefined) return undefined
  const path = await propertyPath(bindings, result, param)
  return path !== undefined ? { identityPath: path } : undefined
}

export const emitKey = (model: QueryKeyModel): string => {
  const values = model.fields.map((field, i) => (field.encoding === "nullish" ? `if args[${i}] == 0 then 1 else args[${i}]` : `args[${i}]`))
  return `  function UserEncodedKey(args: seq<int>): seq<int>\n    requires |args| == ${model.fields.length}\n  { [${values.join(", ")}] }`
}

export const queryKeySource = (model: QueryKeyModel, module: string): string => `module ${safeDafnyIdent(module, "EffectQueryKey")} {
  import opened EffectStreamAndQuery
${emitKey(model)}
  lemma UserQueryKeySeparatesInputs(a: seq<int>, b: seq<int>)
    requires |a| == ${model.fields.length} && |b| == ${model.fields.length}
    ensures UserKeysSeparate(a, b, UserEncodedKey(a), UserEncodedKey(b))
  {}
}`

export const queryEpochSource = (model: QueryKeyModel, module: string): string => `module ${safeDafnyIdent(module, "EffectQueryEpoch")} {
  import opened EffectStreamAndQuery
${emitKey(model)}
  lemma DelayedPageStaysInItsEntry(previous: seq<int>, current: seq<int>, page: int)
    requires |previous| == ${model.fields.length} && |current| == ${model.fields.length}
    requires previous != current
    ensures (UserEncodedKey(current) !in WriteUserPage(map[], UserEncodedKey(previous), page))
  {}
}`

export const queryPageSource = (key: PageKeyModel, module: string): string => {
  // Each decoded item is abstracted by an exact lookup of the source projection.
  // Unselected fields cannot affect the resulting key.
  const path = JSON.stringify(key.identityPath)
  return `module ${safeDafnyIdent(module, "EffectQueryItems")} {
  import opened EffectStreamAndQuery
  function UserItemKey(item: map<seq<string>, int>): int
    requires ${path} in item
  { item[${path}] }
  lemma AppendingOverlappingPages(items: seq<int>, first: map<seq<string>, int>, next: map<seq<string>, int>)
    requires DistinctItemKeys(items)
    requires ${path} in first && ${path} in next
    ensures DistinctItemKeys(InsertItemKey(InsertItemKey(items, UserItemKey(first)), UserItemKey(next)))
  {
    InsertPreservesItemKeys(items, UserItemKey(first));
    InsertPreservesItemKeys(InsertItemKey(items, UserItemKey(first)), UserItemKey(next));
  }
}`
}
