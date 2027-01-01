import { forEachChildAsync } from "../../../lang/ts/async"
import type { Identifier, Node } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { siteOf, type Site } from "./model"

interface SlotUpdate {
  readonly site: Site
  readonly operation: string
}

export interface ClosedNumberSlot {
  readonly declaration: Site
  readonly updates: readonly SlotUpdate[]
}

interface Candidate {
  readonly symbol: string
  readonly name: Identifier
  readonly updates: SlotUpdate[]
  escapes: boolean
}

const arithmetic = new Set(["+", "-", "*", "/", "%", "**", "<<", ">>", ">>>", "|", "&", "^"])
const compound = new Set([...arithmetic].map((item) => item + "="))

const isNumberLiteral = (df: DataflowProgram, node: Node): boolean => {
  const { ts } = df
  return (
    ts.isNumericLiteral(node) ||
    (ts.isPrefixUnaryExpression(node) && ts.isNumericLiteral(node.operand) && [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken].includes(node.operator))
  )
}

const selfUpdate = async (df: DataflowProgram, item: Identifier, key: string): Promise<{ readonly statement: Node; readonly operation: string } | undefined> => {
  const { ts } = df
  const parent = item.parent
  if (
    (ts.isPostfixUnaryExpression(parent) || ts.isPrefixUnaryExpression(parent)) &&
    ts.isExpressionStatement(parent.parent) &&
    [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(parent.operator)
  )
    return { statement: parent, operation: parent.operator === ts.SyntaxKind.PlusPlusToken ? "++" : "--" }
  if (!ts.isBinaryExpression(parent)) return undefined
  const operator = parent.operatorToken.getText()
  if (ts.isExpressionStatement(parent.parent) && parent.left === item && compound.has(operator) && isNumberLiteral(df, unwrapExpr(ts, parent.right)))
    return { statement: parent, operation: operator }
  const outer = ts.isExpressionStatement(parent.parent) ? parent : ts.isBinaryExpression(parent.parent) ? parent.parent : undefined
  if (outer === undefined || !ts.isExpressionStatement(outer.parent) || outer.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return undefined
  if (!ts.isIdentifier(outer.left) || (await df.symbolId(outer.left)) !== key) return undefined
  const rhs = unwrapExpr(ts, outer.right)
  if (!ts.isBinaryExpression(rhs) || !arithmetic.has(rhs.operatorToken.getText())) return undefined
  if (ts.isIdentifier(rhs.left) && (await df.symbolId(rhs.left)) === key && isNumberLiteral(df, rhs.right)) return { statement: outer, operation: rhs.operatorToken.getText() }
  if (ts.isIdentifier(rhs.right) && (await df.symbolId(rhs.right)) === key && isNumberLiteral(df, rhs.left)) return { statement: outer, operation: rhs.operatorToken.getText() }
  return undefined
}

/** A private numeric cell cannot affect scheduling if every occurrence is
 * part of a discarded number-only self-update. This gives an exact quotient
 * even when a callback increases a dead counter on each pass. Any read,
 * capture through an export, dynamic use, or non-number assignment retains
 * the full cell in the normal lasso state.
 */
export const closedNumberSlots = async (df: DataflowProgram, paths: ReadonlySet<string>, inline: ReadonlyMap<string, string>): Promise<ReadonlyMap<string, ClosedNumberSlot>> => {
  const { ts } = df
  const roots = [...paths].flatMap((path) => df.getSourceFile(path) ?? [])
  const candidates = new Map<string, Candidate>()
  const find = async (node: Node): Promise<void> => {
    if (
      ts.isVariableDeclaration(node) &&
      ts.isIdentifier(node.name) &&
      node.initializer !== undefined &&
      (node.parent.flags & ts.NodeFlags.Let) !== 0 &&
      isNumberLiteral(df, unwrapExpr(ts, node.initializer))
    ) {
      const statement = node.parent.parent
      const exposed = ts.canHaveModifiers(statement) && ts.getModifiers(statement)?.some((modifier) => modifier.kind === ts.SyntaxKind.ExportKeyword)
      const symbol = await df.symbolId(node.name)
      if (!exposed && symbol !== undefined) candidates.set(symbol, { symbol, name: node.name, updates: [], escapes: false })
    }
    await forEachChildAsync(node, find)
  }
  for (const root of roots) await find(root)
  const check = async (node: Node): Promise<void> => {
    if (ts.isIdentifier(node)) {
      const short = ts.isShorthandPropertyAssignment(node.parent) ? (await df.checker.getShorthandAssignmentValueSymbol(node.parent))?.valueDeclaration : undefined
      const key = short !== undefined && "name" in short ? await df.symbolId(short.name as Node) : await df.symbolId(node)
      const candidate = key === undefined ? undefined : candidates.get(key)
      if (candidate !== undefined && candidate.name !== node && !candidate.escapes) {
        const update = await selfUpdate(df, node, candidate.symbol)
        if (update === undefined) candidate.escapes = true
        else {
          const site = siteOf(update.statement, inline)
          if (!candidate.updates.some((prior) => prior.site.file === site.file && prior.site.line === site.line && prior.site.column === site.column))
            candidate.updates.push({ site, operation: update.operation })
        }
      }
    }
    await forEachChildAsync(node, check)
  }
  for (const root of roots) await check(root)
  return new Map(
    [...candidates.values()]
      .filter((item) => !item.escapes && item.updates.length > 0)
      .map((item) => [item.symbol, { declaration: siteOf(item.name, inline), updates: item.updates }])
  )
}
