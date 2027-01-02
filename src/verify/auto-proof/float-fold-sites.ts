// Discover a local array fold and close its frame. A synchronous
// forEach visits every position of a dense filter output unless an
// earlier operation terminates abruptly. No unknown alias may resize
// that intermediate list or change the carried scalar.
import type { ArrowFunction, CallExpression, Statement } from "../../lang/ts"
import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode, type TsSourceFile } from "../ast-utils"
import { symbolCell, type FloatModel } from "./float-model"
import { liveBuiltin } from "./float-primitives"
import { all, any, literal, not, term, type Term } from "./float-terms"

export type FoldSite = {
  immediate: boolean
  count: Term
  guard: Term
  seed: number
  accumulator: string
  filters: ArrowFunction[]
  callback: ArrowFunction
  use: Statement
}
export const literalNumber = (m: FloatModel, expr: TsExpression): number | undefined => {
  const { ts: t } = m,
    e = unwrapExpr(t, expr)
  if (t.isNumericLiteral(e)) return Number(e.text)
  if (t.isPrefixUnaryExpression(e) && t.isNumericLiteral(e.operand) && e.operator === t.SyntaxKind.MinusToken) return -Number(e.operand.text)
}
export const singleValue = (m: FloatModel, arrow: ArrowFunction) => {
  const { ts: t } = m
  if (!t.isBlock(arrow.body)) return unwrapExpr(t, arrow.body)
  const first = arrow.body.statements[0]
  if (arrow.body.statements.length === 1 && first && (t.isExpressionStatement(first) || t.isReturnStatement(first)) && first.expression) return unwrapExpr(t, first.expression)
}
const arrayCall = async (m: FloatModel, c: CallExpression, name: string) => {
  const { ts: t, prog } = m,
    e = c.expression
  if (!t.isPropertyAccessExpression(e) || e.name.text !== name || e.questionDotToken || c.questionDotToken || c.arguments.length !== 1 || !t.isIdentifier(e.expression)) return
  const receiver = e.expression
  if (!(await prog.checker.isArrayType(await prog.checker.getTypeAtLocation(receiver)))) return
  const method = (await prog.symbolOf(e.name))?.valueDeclaration
  if (!method?.getSourceFile().fileName.endsWith("/lib.sp-dataflow.d.ts")) return
  const x = c.arguments[0]!
  if (!t.isArrowFunction(x) || x.parameters.length !== 1 || t.getCombinedModifierFlags(x) & t.ModifierFlags.Async) return
  const p = x.parameters[0]!
  if (!t.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) return
  return { receiver, callback: x }
}

const condition = async (m: FloatModel, node: TsExpression, id: string, n: Term): Promise<Term | undefined> => {
  const { ts: t } = m,
    e = unwrapExpr(t, node)
  if (t.isBinaryExpression(e)) {
    const k = e.operatorToken.getText()
    if (k === "&&" || k === "||") {
      const a = await condition(m, e.left, id, n),
        b = await condition(m, e.right, id, n)
      if (a && b) return k === "&&" ? all([a, b]) : any([a, b])
      return
    }
    const op = ({ ">": "gt", ">=": "ge", "<": "lt", "<=": "le", "===": "eq", "!==": "eq" } as const)[k as ">"]
    if (!op) return
    const scalar = async (x: TsExpression) => {
      const y = unwrapExpr(t, x)
      if (t.isPropertyAccessExpression(y) && !y.questionDotToken && y.name.text === "length" && t.isIdentifier(y.expression) && (await symbolCell(m, y.expression)) === id) return n
      const c = literalNumber(m, y)
      if (c !== undefined) return literal(c)
      if (t.isIdentifier(y) && (await m.prog.isNumericType(y))) return m.fresh(y.text, "Float64", false)
    }
    const a = await scalar(e.left),
      b = await scalar(e.right)
    if (a && b) {
      const test = term(op, a, b)
      return k === "!==" ? not(test) : test
    }
  }
}

const find = async (m: FloatModel, call: CallExpression): Promise<FoldSite | undefined> => {
  const { ts: t } = m
  const statement = call.parent
  if (!t.isExpressionStatement(statement) || !t.isBlock(statement.parent)) return
  const body = statement.parent,
    owner = body.parent
  const loop = t.isWhileStatement(owner)
  if ((!loop && (!t.isIfStatement(owner) || owner.thenStatement !== body)) || !t.isBlock(owner.parent)) return
  const iter = await arrayCall(m, call, "forEach")
  if (!iter) return
  const list = await symbolCell(m, iter.receiver)
  const origin = (await m.prog.symbolOf(iter.receiver))?.valueDeclaration
  if (!list || !origin || !t.isVariableDeclaration(origin) || !t.isIdentifier(origin.name) || !origin.initializer || !t.isVariableDeclarationList(origin.parent)) return
  const declaration = origin.parent.parent
  const scope = owner.parent
  if (
    !t.isVariableStatement(declaration) ||
    declaration.parent !== scope ||
    origin.parent.declarations.length !== 1 ||
    !(origin.parent.flags & t.NodeFlags.BlockScoped) ||
    scope.statements.indexOf(declaration) >= scope.statements.indexOf(owner)
  )
    return
  const input = unwrapExpr(t, origin.initializer)
  const first = t.isCallExpression(input) && (await arrayCall(m, input, "filter"))
  if (!first) return
  const filters = [first.callback]
  const allowed = new Set<TsNode>([iter.receiver, origin.name])
  const index = body.statements.indexOf(statement)
  const init = body.statements[index - 1],
    use = body.statements[index + 1]
  if (!init || !use || !t.isVariableStatement(init) || init.declarationList.declarations.length !== 1 || !(init.declarationList.flags & t.NodeFlags.Let)) return
  const d = init.declarationList.declarations[0]!
  if (!t.isIdentifier(d.name) || !d.initializer) return
  const seed = literalNumber(m, d.initializer),
    accumulator = await symbolCell(m, d.name)
  if (seed === undefined || !accumulator) return
  if (loop) {
    if (scope.statements.indexOf(owner) !== scope.statements.indexOf(declaration) + 1) return
    // Every path back to the guard must first build a fresh selection.
    const last = body.statements.at(-1)
    if (!last || !t.isExpressionStatement(last) || body.statements.indexOf(last) <= index + 1) return
    const update = unwrapExpr(t, last.expression)
    if (!t.isBinaryExpression(update) || update.operatorToken.kind !== t.SyntaxKind.EqualsToken || !t.isIdentifier(update.left) || (await symbolCell(m, update.left)) !== list)
      return
    const assignment = unwrapExpr(t, update.right)
    const tail = t.isCallExpression(assignment) && (await arrayCall(m, assignment, "filter"))
    if (!tail) return
    filters.push(tail.callback)
    allowed.add(update.left)
  }
  const count = m.fresh(iter.receiver.text + ".length", "Float64", false)
  const guard = await condition(m, owner.expression, list, count)
  if (!guard) return
  let open = false
  const visit = async (x: TsNode): Promise<void> => {
    if (open || t.isTypeNode(x)) return
    if (t.isWithStatement(x) || (t.isContinueStatement(x) && loop) || (t.isIdentifier(x) && x.text === "eval")) {
      open = true
      return
    }
    // Length observations can escape as primitives. The otherwise private
    // filter output must never be handed off by reference.
    if (t.isIdentifier(x) && !allowed.has(x) && x.text === iter.receiver.text) {
      if (t.isShorthandPropertyAssignment(x.parent)) {
        open = true
        return
      }
      if ((await symbolCell(m, x)) !== list) return
      const p = x.parent
      if (!t.isPropertyAccessExpression(p) || p.expression !== x) {
        open = true
        return
      }
      const outer = p.parent
      if (
        p.name.text === "length" &&
        t.isBinaryExpression(outer) &&
        (outer.operatorToken.kind < t.SyntaxKind.FirstAssignment || outer.operatorToken.kind > t.SyntaxKind.LastAssignment)
      )
        allowed.add(x)
      else if (loop && x.pos >= use.end && p.name.text === "forEach" && t.isCallExpression(outer) && outer.expression === p && outer.parent.parent === body) allowed.add(x)
      else {
        open = true
        return
      }
    }
    await forEachChildAsync(x, visit)
  }
  await visit(scope)
  if (open) return
  // No user callback can intervene between selection and the projected
  // scalar update. A primitive arithmetic precomputation may precede it.
  for (const prior of body.statements.slice(0, index - 1)) {
    if (!t.isVariableStatement(prior) || prior.declarationList.declarations.length !== 1) return
    const value = prior.declarationList.declarations[0]?.initializer
    if (
      !value ||
      !t.isCallExpression(value) ||
      !t.isPropertyAccessExpression(value.expression) ||
      !(await liveBuiltin(m, value.expression.expression, "Math")) ||
      value.expression.name.text !== "round" ||
      value.arguments.length !== 1
    )
      return
    const arg = unwrapExpr(t, value.arguments[0]!)
    if (
      !t.isBinaryExpression(arg) ||
      arg.operatorToken.kind !== t.SyntaxKind.SlashToken ||
      !t.isIdentifier(arg.left) ||
      !t.isPropertyAccessExpression(arg.right) ||
      arg.right.name.text !== "length" ||
      (await symbolCell(m, arg.right.expression)) !== list
    )
      return
  }
  const immediate = index === 1 && scope.statements.indexOf(owner) === scope.statements.indexOf(declaration) + 1
  return { immediate, count, guard, seed, accumulator, filters, callback: iter.callback, use }
}

export const foldSites = async (m: FloatModel, sf: TsSourceFile) => {
  const found: FoldSite[] = []
  const visit = async (node: TsNode): Promise<void> => {
    if (m.opts.signal?.aborted || m.ts.isTypeNode(node)) return
    if (m.ts.isCallExpression(node) && m.ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "forEach") {
      const site = await find(m, node)
      if (site) found.push(site)
    }
    await forEachChildAsync(node, visit)
  }
  await visit(sf)
  return found
}
