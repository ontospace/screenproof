// Projection on a private mutable record holding a primitive string and
// an offset. Other values may be arbitrary. Reads of the state object
// itself must be accounted for, including shorthand and alias uses.
import type { CallExpression, Identifier, WhileStatement } from "../../lang/ts"
import { flatMapAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsNode, type TsExpression, type TsStatement, type TsSourceFile } from "../ast-utils"
import { symbolCell, type FloatModel, type Fn } from "./float-model"
import type { RecGroup } from "./float-program"

export type Atom = "yes" | "no" | "missing" | "null" | "char" | "empty" | "unknown"
export type Expr =
  | { op: "const"; value: Atom }
  | { op: "read"; cell: string }
  | { op: "write"; cell: string; expr: Expr }
  | { op: "seq"; items: Expr[] }
  | { op: "and" | "or" | "coalesce" | "eq"; left: Expr; right: Expr }
  | { op: "not"; expr: Expr }
  | { op: "select"; cond: Expr; yes: Expr; no: Expr }
  | { op: "char" | "end" }
  | { op: "advance"; amount: number }
  | { op: "call"; site: CallExpression; fn: Fn; args: Expr[] }
export type Statement =
  | { kind: "do" | "return" | "throw"; expr: Expr }
  | { kind: "if"; cond: Expr; yes: Statement[]; no: Statement[] }
  | { kind: "while"; site: WhileStatement; cond: Expr; body: Statement[] }
  | { kind: "break" | "continue" }
export type CursorProgram = { index: string; str: string; initial: readonly number[]; bodies: Map<Fn, { args: string[]; body: Statement[] }> }
const unknown: Expr = { op: "const", value: "unknown" }
const seq = (...items: Expr[]): Expr => ({ op: "seq", items: [...items, unknown] })
const skip = Symbol("unsupported cursor projection")
const reject = (): never => {
  throw skip
}

const fields = async (m: FloatModel, sf: TsSourceFile) => {
  const { ts: t } = m
  const choices = new Map<string, { str: string; index: string }>()
  const visit = async (x: TsNode): Promise<void> => {
    if (t.isElementAccessExpression(x) && t.isPropertyAccessExpression(x.expression) && t.isPropertyAccessExpression(x.argumentExpression)) {
      const a = x.expression,
        b = x.argumentExpression
      if (
        t.isIdentifier(a.expression) &&
        t.isIdentifier(b.expression) &&
        (await symbolCell(m, a.expression)) === (await symbolCell(m, b.expression)) &&
        (await m.prog.checker.getTypeAtLocation(a)).flags & t.TypeFlags.String &&
        (await m.prog.checker.getTypeAtLocation(b)).flags & t.TypeFlags.Number
      ) {
        const pair = { str: a.name.text, index: b.name.text }
        choices.set(JSON.stringify(pair), pair)
      }
    }
    if (!t.isTypeNode(x)) await forEachChildAsync(x, visit)
  }
  await visit(sf)
  return choices.values()
}

// The weak side of the call graph must be closed under aliases. Check
// every use of the functions and every use of the initial allocation.
// A helper called with a cursor never gets a reference to another one.
const entries = async (m: FloatModel, sf: TsSourceFile, bindings: Set<string>, allowed: Set<TsNode>, str: string, index: string) => {
  const { ts: t } = m
  const inputs: number[] = []
  const allocations = new Set<string>()
  const uses = new Map<string, Identifier[]>()
  const visit = async (x: TsNode): Promise<void> => {
    if (t.isTypeNode(x)) return
    if (t.isWithStatement(x) || (t.isIdentifier(x) && (x.text === "eval" || x.text === "arguments"))) return reject()
    if (t.isIdentifier(x)) {
      const id = await symbolCell(m, x)
      if (id) {
        let refs = uses.get(id)
        if (!refs) uses.set(id, (refs = []))
        refs.push(x)
        if (bindings.has(id) && !allowed.has(x)) {
          const call = x.parent
          if (!t.isCallExpression(call) || call.expression !== x || call.arguments.length !== 1) return reject()
          let input = unwrapExpr(t, call.arguments[0]!)
          if (t.isIdentifier(input)) {
            const d = (await m.prog.symbolOf(input))?.valueDeclaration
            if (
              !d ||
              !t.isVariableDeclaration(d) ||
              t.getCombinedModifierFlags(d) & t.ModifierFlags.Export ||
              !t.isIdentifier(d.name) ||
              !t.isVariableDeclarationList(d.parent) ||
              !(d.parent.flags & t.NodeFlags.Const) ||
              !d.initializer
            )
              return reject()
            allocations.add((await symbolCell(m, input)) ?? reject())
            input = unwrapExpr(t, d.initializer)
          }
          if (!t.isObjectLiteralExpression(input) || input.properties.length !== 2) return reject()
          let text = false,
            initial: number | undefined
          for (const p of input.properties) {
            if (t.isShorthandPropertyAssignment(p) && p.name.text === str && !p.objectAssignmentInitializer) {
              text = !!((await m.prog.checker.getTypeAtLocation(p.name)).flags & t.TypeFlags.StringLike)
              continue
            }
            if (!t.isPropertyAssignment(p) || !t.isIdentifier(p.name)) return reject()
            const value = unwrapExpr(t, p.initializer)
            if (p.name.text === str) text = !!((await m.prog.checker.getTypeAtLocation(value)).flags & t.TypeFlags.StringLike)
            if (p.name.text === index && t.isNumericLiteral(value)) initial = Number(value.text)
          }
          if (!text || initial === undefined) return reject()
          inputs.push(initial)
        }
      }
    }
    await forEachChildAsync(x, visit)
  }
  await visit(sf)
  if (!inputs.length || [...allocations].some((id) => uses.get(id)?.length !== 2)) return reject()
  return inputs
}

const compile = async (m: FloatModel, group: RecGroup, sf: TsSourceFile, { str, index }: { str: string; index: string }): Promise<CursorProgram> => {
  const { ts: t } = m
  if (str === index || str === "__proto__" || index === "__proto__") return reject()
  const pending = new Set(group.functions)
  const bodies: CursorProgram["bodies"] = new Map()
  const allowed = new Set<TsNode>()
  const bindings = new Set<string>()
  const id = async (x: Identifier) => (await symbolCell(m, x)) ?? reject()
  const resolve = async (e: TsExpression, seen = new Set<TsNode>()): Promise<Fn> => {
    const x = unwrapExpr(t, e)
    if (!t.isIdentifier(x)) return reject()
    const d = (await m.prog.symbolOf(x))?.valueDeclaration
    if (!d || seen.has(d) || d.getSourceFile() !== sf) return reject()
    seen.add(d)
    allowed.add(x)
    bindings.add(await id(x))
    if (t.isFunctionDeclaration(d)) return d
    if (
      !t.isVariableDeclaration(d) ||
      !d.initializer ||
      !t.isIdentifier(d.name) ||
      !t.isVariableDeclarationList(d.parent) ||
      !(d.parent.flags & t.NodeFlags.Const) ||
      !t.isVariableStatement(d.parent.parent) ||
      !t.isSourceFile(d.parent.parent.parent) ||
      t.getCombinedModifierFlags(d) & t.ModifierFlags.Export
    )
      return reject()
    allowed.add(d.name)
    return await resolve(d.initializer, seen)
  }
  for (const fn of pending) {
    if (
      !t.isFunctionDeclaration(fn) ||
      !fn.name ||
      !fn.body ||
      fn.asteriskToken ||
      !t.isSourceFile(fn.parent) ||
      !fn.parameters.length ||
      t.getCombinedModifierFlags(fn) & (t.ModifierFlags.Export | t.ModifierFlags.Async | t.ModifierFlags.Default)
    )
      return reject()
    allowed.add(fn.name)
    bindings.add(await id(fn.name))
    const [input, ...args] = await mapAsync(fn.parameters, async (p) => (t.isIdentifier(p.name) && !p.dotDotDotToken && !p.initializer ? await id(p.name) : reject()))
    const isCursor = async (x: TsExpression) => t.isIdentifier(x) && (await symbolCell(m, x)) === input
    const field = async (x: TsExpression, k: string) => t.isPropertyAccessExpression(x) && x.name.text === k && (await isCursor(x.expression))
    const local = new Set(args)
    const evaluate = async (x: TsExpression): Promise<Expr> => {
      const e = unwrapExpr(t, x)
      if ((t.isPropertyAccessExpression(e) || t.isElementAccessExpression(e) || t.isCallExpression(e)) && e.questionDotToken) return reject()
      if (t.isIdentifier(e)) {
        if (await isCursor(e)) return reject()
        const cell = await symbolCell(m, e)
        return cell ? { op: "read", cell } : unknown
      }
      if (t.isStringLiteralLike(e)) return { op: "const", value: e.text ? "char" : "empty" }
      if (e.kind === t.SyntaxKind.TrueKeyword || e.kind === t.SyntaxKind.FalseKeyword) return { op: "const", value: e.kind === t.SyntaxKind.TrueKeyword ? "yes" : "no" }
      if (e.kind === t.SyntaxKind.NullKeyword) return { op: "const", value: "null" }
      if (t.isNumericLiteral(e) || t.isRegularExpressionLiteral(e)) return unknown
      if (t.isElementAccessExpression(e)) {
        if ((await field(e.expression, str)) && (await field(e.argumentExpression, index))) return { op: "char" }
        return seq(await evaluate(e.expression), await evaluate(e.argumentExpression))
      }
      if (t.isPropertyAccessExpression(e)) {
        if ((await field(e, str)) || (await field(e, index))) return unknown
        return seq(await evaluate(e.expression))
      }
      if (t.isCallExpression(e) || t.isNewExpression(e)) {
        const operands = e.arguments ?? []
        if (t.isCallExpression(e) && operands.length && (await isCursor(operands[0]!))) {
          const target = await resolve(e.expression)
          pending.add(target)
          return { op: "call", site: e, fn: target, args: await mapAsync(operands.slice(1), evaluate) }
        }
        return seq(await evaluate(e.expression), ...(await mapAsync(operands, evaluate)))
      }
      if (t.isPrefixUnaryExpression(e) || t.isPostfixUnaryExpression(e)) {
        if (e.operator === t.SyntaxKind.PlusPlusToken || e.operator === t.SyntaxKind.MinusMinusToken)
          return (await field(e.operand, index)) ? { op: "advance", amount: e.operator === t.SyntaxKind.PlusPlusToken ? 1 : -1 } : reject()
        const child = await evaluate(e.operand)
        return e.operator === t.SyntaxKind.ExclamationToken ? { op: "not", expr: child } : seq(child)
      }
      if (t.isBinaryExpression(e)) {
        const k = e.operatorToken.kind,
          l = unwrapExpr(t, e.left),
          r = unwrapExpr(t, e.right)
        if (k >= t.SyntaxKind.FirstAssignment && k <= t.SyntaxKind.LastAssignment) {
          if (
            k === t.SyntaxKind.EqualsToken &&
            (await field(l, index)) &&
            t.isBinaryExpression(r) &&
            (await field(r.left, index)) &&
            t.isNumericLiteral(r.right) &&
            (r.operatorToken.kind === t.SyntaxKind.PlusToken || r.operatorToken.kind === t.SyntaxKind.MinusToken)
          )
            return { op: "advance", amount: Number(r.right.text) * (r.operatorToken.kind === t.SyntaxKind.PlusToken ? 1 : -1) }
          if ((await field(l, index)) && t.isNumericLiteral(r) && (k === t.SyntaxKind.PlusEqualsToken || k === t.SyntaxKind.MinusEqualsToken))
            return { op: "advance", amount: Number(r.text) * (k === t.SyntaxKind.PlusEqualsToken ? 1 : -1) }
          if (!t.isIdentifier(l) || !local.has(await id(l)) || (k !== t.SyntaxKind.EqualsToken && k !== t.SyntaxKind.PlusEqualsToken)) return reject()
          const rhs = await evaluate(r)
          return { op: "write", cell: await id(l), expr: k === t.SyntaxKind.EqualsToken ? rhs : seq(rhs) }
        }
        if ((await field(l, index)) && t.isPropertyAccessExpression(r) && r.name.text === "length" && (await field(r.expression, str))) {
          if (k === t.SyntaxKind.GreaterThanEqualsToken) return { op: "end" }
          if (k === t.SyntaxKind.LessThanToken) return { op: "not", expr: { op: "end" } }
        }
        if ((await field(r, index)) && t.isPropertyAccessExpression(l) && l.name.text === "length" && (await field(l.expression, str))) {
          if (k === t.SyntaxKind.LessThanEqualsToken) return { op: "end" }
          if (k === t.SyntaxKind.GreaterThanToken) return { op: "not", expr: { op: "end" } }
        }
        const left = await evaluate(l),
          right = await evaluate(r)
        if (k === t.SyntaxKind.AmpersandAmpersandToken) return { op: "and", left, right }
        if (k === t.SyntaxKind.BarBarToken) return { op: "or", left, right }
        if (k === t.SyntaxKind.QuestionQuestionToken) return { op: "coalesce", left, right }
        if (k === t.SyntaxKind.EqualsEqualsEqualsToken) return { op: "eq", left, right }
        if (k === t.SyntaxKind.ExclamationEqualsEqualsToken) return { op: "not", expr: { op: "eq", left, right } }
        return seq(left, right)
      }
      if (t.isObjectLiteralExpression(e))
        return seq(
          ...(await mapAsync(e.properties, async (p) => {
            if (t.isShorthandPropertyAssignment(p) && !p.objectAssignmentInitializer) return await evaluate(p.name)
            if (!t.isPropertyAssignment(p) || t.isComputedPropertyName(p.name)) return reject()
            return await evaluate(p.initializer)
          }))
        )
      if (t.isConditionalExpression(e)) return { op: "select", cond: await evaluate(e.condition), yes: await evaluate(e.whenTrue), no: await evaluate(e.whenFalse) }
      return reject()
    }
    const statement = async (s: TsStatement): Promise<Statement[]> => {
      if (t.isBlock(s)) return await flatMapAsync(s.statements, statement)
      if (t.isVariableStatement(s))
        return await mapAsync(s.declarationList.declarations, async (d) => {
          if (!t.isIdentifier(d.name) || !t.isVariableDeclarationList(d.parent) || !(d.parent.flags & t.NodeFlags.BlockScoped)) return reject()
          const name = await id(d.name)
          local.add(name)
          return { kind: "do" as const, expr: { op: "write" as const, cell: name, expr: d.initializer ? await evaluate(d.initializer) : unknown } }
        })
      if (t.isExpressionStatement(s)) return [{ kind: "do", expr: await evaluate(s.expression) }]
      if (t.isReturnStatement(s)) return [{ kind: "return", expr: s.expression ? await evaluate(s.expression) : unknown }]
      if (t.isThrowStatement(s)) return [{ kind: "throw", expr: await evaluate(s.expression) }]
      if (t.isIfStatement(s))
        return [{ kind: "if", cond: await evaluate(s.expression), yes: await statement(s.thenStatement), no: s.elseStatement ? await statement(s.elseStatement) : [] }]
      if (t.isWhileStatement(s)) return [{ kind: "while", site: s, cond: await evaluate(s.expression), body: await statement(s.statement) }]
      if (t.isBreakStatement(s) && !s.label) return [{ kind: "break" }]
      if (t.isContinueStatement(s) && !s.label) return [{ kind: "continue" }]
      return reject()
    }
    bodies.set(fn, { args, body: await statement(fn.body) })
  }
  const initial = await entries(m, sf, bindings, allowed, str, index)
  return { str, index, initial, bodies }
}

export const cursorPrograms = async (m: FloatModel, group: RecGroup): Promise<CursorProgram[]> => {
  if (!group.functions.length) return []
  const sf = group.functions[0]!.getSourceFile()
  if (!m.ts.isExternalModule(sf)) return []
  if (
    group.functions.some((f) => !m.ts.isFunctionDeclaration(f) || !f.parameters.length || f.getSourceFile() !== sf || m.ts.getCombinedModifierFlags(f) & m.ts.ModifierFlags.Export)
  )
    return []
  const out: CursorProgram[] = []
  for (const shape of await fields(m, sf)) {
    try {
      out.push(await compile(m, group, sf, shape))
    } catch (e) {
      if (e !== skip) throw e
    }
  }
  return out
}
