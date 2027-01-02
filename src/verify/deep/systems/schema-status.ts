import { forEachChildAsync, mapAsync } from "../../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"
import { knownGlobal, owningFunction } from "./financial-model"
import { lowerResourceFlow } from "./resource-flow"

type Primitive = number | boolean | "response"
type Symbol = import("../../../lang/ts").Symbol
type Fn = import("../../../lang/ts").FunctionLikeDeclaration

const flagSetter = async (p: DataflowProgram, e: TsExpression): Promise<Symbol | undefined> => {
  const { ts } = p
  if (!ts.isIdentifier(e)) return undefined
  const symbol = await p.symbolOf(e)
  const decl = symbol?.valueDeclaration
  if (
    decl &&
    ts.isBindingElement(decl) &&
    ts.isArrayBindingPattern(decl.parent) &&
    decl.parent.elements[1] === decl &&
    ts.isVariableDeclaration(decl.parent.parent) &&
    decl.parent.parent.initializer &&
    ts.isCallExpression(decl.parent.parent.initializer)
  ) {
    const source = decl.parent.parent.initializer
    const stateName = decl.parent.elements[0]
    if (
      stateName &&
      ts.isBindingElement(stateName) &&
      ts.isIdentifier(stateName.name!) &&
      /(?:submit|sav|load|pending|busy)/i.test(stateName.name!.text) &&
      ts.isIdentifier(source.expression) &&
      ((await knownGlobal(p, source.expression, "useState")) ||
        (source.expression.text === "useState" && ((await p.symbolOf(source.expression))?.declarations ?? []).some(ts.isImportSpecifier)))
    )
      return symbol
  }
  return undefined
}

export const checkSubmitStatus = async (
  p: DataflowProgram,
  fn: Fn
): Promise<
  readonly {
    readonly setter: string
    readonly checked: boolean
    readonly incomplete: boolean
    readonly witness?: string
  }[]
> => {
  const { ts } = p
  if (!fn.body) return []
  const flags = new Set<Symbol>()
  const scan = async (n: TsNode): Promise<void> => {
    if (ts.isCallExpression(n) && n.arguments.length === 1 && n.arguments[0]!.kind === ts.SyntaxKind.TrueKeyword && owningFunction(p, n) === fn) {
      const setter = await flagSetter(p, n.expression)
      if (setter) flags.add(setter)
    }
    await forEachChildAsync(n, scan)
  }
  await scan(fn.body)
  const cfg = flags.size > 0 ? lowerResourceFlow(p, fn) : undefined
  if (!cfg) return []
  return await mapAsync([...flags], async (setter) => {
    let incomplete = false
    let checked = false
    let witness: string | undefined
    let budget = 80_000
    for (const status of [408, 200, 409, 500, -1, ...Array.from({ length: 500 }, (_, i) => i + 100)]) {
      type State = { readonly id: number; readonly busy: boolean; readonly response: boolean; readonly unknown: boolean; readonly env: Map<Symbol, Primitive> }
      const queue: State[] = [{ id: cfg.entry, busy: false, response: false, unknown: false, env: new Map() }]
      const seen = new Set<string>()
      for (let i = 0; i < queue.length && --budget >= 0; i += 1) {
        const prev = queue[i]!
        const key = JSON.stringify([prev.id, prev.busy, prev.response, prev.unknown, [...prev.env].map(([sym, value]) => [sym.valueDeclaration?.pos, value])])
        if (seen.has(key)) continue
        seen.add(key)
        const node = cfg.nodes[prev.id]!
        let busy = prev.busy
        let response = prev.response
        let unknown = prev.unknown
        const env = new Map(prev.env)
        const evaluate = async (raw: TsExpression, depth = 0): Promise<Primitive | undefined> => {
          if (depth > 24) return undefined
          const e = unwrapExpr(ts, raw)
          if (ts.isNumericLiteral(e)) return Number(e.text)
          if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return e.kind === ts.SyntaxKind.TrueKeyword
          if (ts.isIdentifier(e)) return env.get((await p.symbolOf(e))!)
          if (ts.isPropertyAccessExpression(e) && (await evaluate(e.expression, depth + 1)) === "response") {
            if (e.name.text === "status") return status
            if (e.name.text === "ok") return status >= 200 && status < 300
          }
          if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
            const inner = await evaluate(e.operand, depth + 1)
            return inner === undefined ? undefined : !inner
          }
          if (ts.isBinaryExpression(e)) {
            const lhs = await evaluate(e.left, depth + 1)
            if (e.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left)) {
              const rhs = await evaluate(e.right, depth + 1)
              const sym = await p.symbolOf(e.left)
              if (sym && rhs === undefined) env.delete(sym)
              else if (sym && rhs !== undefined) env.set(sym, rhs)
              return rhs
            }
            const op = e.operatorToken.getText()
            if ((op === "&&" && lhs === false) || (op === "||" && lhs === true)) return lhs
            const rhs = await evaluate(e.right, depth + 1)
            if (lhs === undefined || rhs === undefined) return undefined
            if (op === "===" || op === "!==") return (lhs === rhs) === (op === "===")
            if (op === "&&" || op === "||") return op === "&&" ? lhs && rhs : lhs || rhs
            if (typeof lhs === "number" && typeof rhs === "number") {
              if (op === "<") return lhs < rhs
              if (op === "<=") return lhs <= rhs
              if (op === ">") return lhs > rhs
              if (op === ">=") return lhs >= rhs
            }
          }
          if (ts.isCallExpression(e) && ts.isIdentifier(e.expression)) {
            if (await knownGlobal(p, e.expression, "fetch")) {
              response = true
              return "response"
            }
            if ((await p.symbolOf(e.expression)) === setter) {
              const value = e.arguments[0] && (await evaluate(e.arguments[0], depth + 1))
              if (typeof value === "boolean") busy = value
              else unknown = true
            }
          }
          return undefined
        }
        if (node.kind === "exit") {
          if (response) checked = true
          if (response && busy) {
            if (unknown) incomplete = true
            else witness ??= status === -1 ? "Fetch rejects and the submitting state remains true at exit." : `HTTP ${status} leaves the submitting state true at exit.`
          }
        } else if (node.kind === "opaque" || node.kind === "iterate") {
          const destinations = node.kind === "opaque" ? [node.next] : [node.loop, node.done]
          for (const id of destinations) queue.push({ id, busy, response, unknown: true, env })
          incomplete = true
        } else if (node.kind === "branch") {
          const condition = await evaluate(node.expr)
          if (condition === undefined || Boolean(condition)) queue.push({ id: node.yes, busy, response, unknown: unknown || condition === undefined, env })
          if (condition === undefined || !condition) queue.push({ id: node.no, busy, response, unknown: unknown || condition === undefined, env })
        } else {
          const result = await evaluate(node.expr)
          if (node.rejected !== undefined && result === "response" && status === -1) {
            queue.push({ id: node.rejected, busy, response, unknown, env })
            continue
          }
          if (node.rejected !== undefined && result !== "response") {
            queue.push({ id: node.rejected, busy, response, unknown: true, env })
          }
          if (node.binding && ts.isIdentifier(node.binding) && result !== undefined) {
            const id = await p.symbolOf(node.binding)
            if (id) env.set(id, result)
          }
          queue.push({ id: node.next, busy, response, unknown, env })
        }
      }
      if (witness || budget < 0) break
    }
    return { setter: setter.name, checked, incomplete: incomplete || budget < 0, ...(witness ? { witness } : {}) }
  })
}
