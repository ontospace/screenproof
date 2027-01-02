// A declared schema can suggest concrete JS arguments. None of the
// operations in this file proves a type or a branch. Payloads are offered
// to the unmodified exported function, which can reject them at any step.
import type { Expression, Identifier, Type, TypeNode } from "../../lang/ts"
import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsNode } from "../ast-utils"
import { parameters } from "./float-functions"
import type { FloatModel, Fn } from "./float-model"
import type { BranchInput } from "./float-replay"
type Field = { sample: BranchInput; alternate?: BranchInput }
type Fields = Map<string, Field>
const constant = async (m: FloatModel, node: Identifier) => {
  const { ts } = m
  const declaration = (await m.prog.symbolOf(node))?.valueDeclaration
  if (declaration && ts.isVariableDeclaration(declaration) && ts.isVariableDeclarationList(declaration.parent) && declaration.parent.flags & ts.NodeFlags.Const)
    return declaration.initializer
}
const tip = async (m: FloatModel, expr: Expression, seen = new Set<TsNode>()): Promise<Expression | undefined> => {
  const node = unwrapExpr(m.ts, expr)
  if (!m.ts.isIdentifier(node)) return node
  const next = await constant(m, node)
  if (!next || seen.has(next)) return
  seen.add(next)
  return await tip(m, next, seen)
}

const typedSample = async (m: FloatModel, t: Type, seen = new Set<Type>()): Promise<BranchInput> => {
  const { ts, prog } = m
  if (t.flags & ts.TypeFlags.Null) return null
  if (t.isStringLiteral() || t.isNumberLiteral()) return t.value
  if (t.flags & ts.TypeFlags.StringLike) return ""
  if (t.flags & ts.TypeFlags.BooleanLike) return (await prog.checker.typeToString(t)) === "true"
  if (t.flags & ts.TypeFlags.NumberLike) return 0
  if (t.isUnion()) {
    if (t.types.some((u) => u.flags & ts.TypeFlags.Null)) return null
    const first = t.types[0]
    return first ? await typedSample(m, first, seen) : undefined
  }
  if (await prog.checker.isArrayType(t)) return []
  if (!(t.flags & ts.TypeFlags.Object) || seen.has(t)) return
  seen.add(t)
  const fields = new Map<string, BranchInput>()
  for (const prop of await t.getProperties()) {
    if (prop.flags & ts.SymbolFlags.Optional) continue
    const decl = prop.valueDeclaration
    if (!decl || !ts.isPropertySignature(decl) || !ts.isIdentifier(decl.name)) return
    const item = await typedSample(m, await prog.checker.getTypeOfSymbolAtLocation(prop, decl), new Set(seen))
    if (item === undefined) return
    fields.set(decl.name.text, item)
  }
  return Object.fromEntries(fields)
}

const firstChoice = async (m: FloatModel, e?: Expression) => {
  const x = e && (await tip(m, e))
  if (!x || !m.ts.isArrayLiteralExpression(x)) return
  const item = x.elements[0]
  if (item && m.ts.isStringLiteralLike(item)) return item.text
}

const fieldOf = async (m: FloatModel, e: Expression, seen = new Set<TsNode>()): Promise<Field | undefined> => {
  const { ts } = m
  const x = await tip(m, e)
  if (!x || seen.has(x) || !ts.isCallExpression(x) || !ts.isPropertyAccessExpression(x.expression)) return
  seen.add(x)
  const method = x.expression.name.text
  const first = x.arguments[0]
  if (method === "enum") {
    const sample = await firstChoice(m, first)
    return sample === undefined ? undefined : { sample }
  }
  if (method === "union" && first && ts.isArrayLiteralExpression(first) && first.elements[0]) return await fieldOf(m, first.elements[0], seen)
  if (method === "string") return { sample: "" }
  if (method === "number") return { sample: 0 }
  if (method === "array") return { sample: [] }
  if (method === "boolean") return { sample: false }
  const inner = await fieldOf(m, x.expression.expression, seen)
  if (!inner) return
  if (method === "nullable") return { sample: null, alternate: inner.sample }
  return inner
}

const record = async (m: FloatModel, type?: TypeNode): Promise<Fields | undefined> => {
  const { ts } = m
  if (!type || !ts.isTypeReferenceNode(type)) return
  const d = (await m.prog.symbolOf(type.typeName))?.declarations?.find(ts.isTypeAliasDeclaration)
  const ref = d?.type
  if (!ref || !ts.isTypeReferenceNode(ref) || !ts.isQualifiedName(ref.typeName) || ref.typeName.right.text !== "infer") return
  const input = ref.typeArguments?.[0]
  if (!input || !ts.isTypeQueryNode(input) || !ts.isIdentifier(input.exprName)) return
  const init = await constant(m, input.exprName)
  const node = init && (await tip(m, init))
  if (!node || !ts.isCallExpression(node) || !ts.isPropertyAccessExpression(node.expression) || node.expression.name.text !== "object") return
  const shape = node.arguments[0]
  if (!shape || !ts.isObjectLiteralExpression(shape)) return
  const fields = new Map<string, Field>()
  for (const prop of shape.properties) {
    if (!ts.isPropertyAssignment(prop) || !ts.isIdentifier(prop.name)) return
    const f = await fieldOf(m, prop.initializer)
    if (!f) return
    fields.set(prop.name.text, f)
  }
  return fields
}

// A real Set can guard the call before the target is reached. Its first
// member supplies one candidate value. The actual lookup and every other
// check must still execute on the path used to certify an arm.
const seedMembership = async (m: FloatModel, fn: Fn, param: Identifier, fields: Fields) => {
  const { ts } = m
  const sym = await m.prog.symbolOf(param)
  if (!sym || !fn.body) return
  const visit = async (n: TsNode): Promise<void> => {
    if (ts.isFunctionLike(n) || ts.isTypeNode(n)) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "has") {
      const field = n.arguments[0]
      if (!field || !ts.isPropertyAccessExpression(field) || !ts.isIdentifier(field.expression) || (await m.prog.symbolOf(field.expression)) !== sym) return
      const source = await tip(m, n.expression.expression)
      if (!source || !ts.isNewExpression(source)) return
      const element = await firstChoice(m, source.arguments?.[0])
      const old = fields.get(field.name.text)
      if (element !== undefined && old?.sample === "") fields.set(field.name.text, { sample: element })
    }
    await forEachChildAsync(n, visit)
  }
  await visit(fn.body)
}

export const schemaInputs = async function* (m: FloatModel, fn: Fn) {
  const ps = parameters(m.ts, fn)
  const shapes = await Promise.all(ps.map((p) => record(m, p.type)))
  if (!shapes.some(Boolean)) return
  const args: BranchInput[] = []
  const edits: [number, string, BranchInput][] = []
  for (const [i, p] of ps.entries()) {
    if (!m.ts.isIdentifier(p.name) || p.dotDotDotToken) return
    const fields = shapes[i]
    if (!fields) {
      const other = await typedSample(m, await m.prog.checker.getTypeAtLocation(p))
      if (other === undefined) return
      args.push(other)
      continue
    }
    await seedMembership(m, fn, p.name, fields)
    args.push(Object.fromEntries([...fields].map(([k, f]) => [k, f.sample])))
    for (const [k, f] of fields) if (f.alternate !== undefined) edits.push([i, k, f.alternate])
  }
  yield args
  for (const [i, key, changed] of edits) {
    const current = args[i]
    if (current && typeof current === "object") yield args.with(i, { ...current, [key]: changed })
  }
}
