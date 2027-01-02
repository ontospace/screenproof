import type { ElementAccessExpression, Expression } from "../../lang/ts"
import { unwrapExpr, type TsNode, type TsSourceFile } from "../ast-utils"
import { hasIndex } from "./float-array"
import { classProjectionPremise } from "./float-class-projection"
import { readElement } from "./float-collections"
import { foldSites, singleValue, type FoldSite } from "./float-fold-sites"
import { itemProjection } from "./float-fold-values"
import { emptyFlow, num, symbolCell, type FloatModel, type Obligation } from "./float-model"
import { liveBuiltin } from "./float-primitives"
import { decideFloat, type FpDecision } from "./float-solver"
import { all, any, choose, FALSE, literal, not, ONE, term, TRUE, validIndex, validLength, ZERO, type Term } from "./float-terms"

const check = async (m: FloatModel, code: Obligation["code"], facts: Term[], bad: Term) => {
  const feasible = await decideFloat(m.opts, code, facts, TRUE, "universal")
  if (feasible.status !== "sat") return
  const decision = await decideFloat(m.opts, code, facts, bad, "universal")
  if (decision.status === "unsat") return decision
}

// Filter starts with length zero. At source position i it appends at
// exactly out iff HasProperty and the predicate succeed. Probe an
// arbitrary slot of the output prefix after that step. Both density
// and membership in the predicate survive either edge, including holes.
const denseFilter = async (m: FloatModel, code: Obligation["code"]): Promise<FpDecision | undefined> => {
  const source = m.fresh("source length", "Float64", false),
    i = m.fresh("filter offset", "Float64", false),
    out = m.fresh("selected count", "Float64", false),
    j = m.fresh("probe", "Float64", false)
  const present = m.fresh("source has slot", "Bool", false),
    accepted = m.fresh("predicate", "Bool", false)
  const append = all([present, accepted])
  const size = choose(append, term("plus", out, ONE), out)
  const prior = validIndex(j, out)
  const appended = all([append, term("eq", j, out), accepted])
  const missing = all([validIndex(j, size), not(any([prior, appended]))])
  return await check(
    m,
    code,
    [validLength(source), validIndex(i, source), validLength(out), term("le", out, i), validLength(j)],
    any([validIndex(j, ZERO), not(validLength(size)), term("gt", size, term("plus", i, ONE)), missing])
  )
}

const sum = async (m: FloatModel, f: FoldSite): Promise<Obligation | undefined> => {
  const { ts: t } = m,
    use = f.use
  if (!f.immediate || !t.isVariableStatement(use)) return
  const expr = use.declarationList.declarations[0]?.initializer
  if (!expr) return
  const node = unwrapExpr(t, expr)
  if (
    !t.isBinaryExpression(node) ||
    !t.isIdentifier(node.right) ||
    (await symbolCell(m, node.right)) !== f.accumulator ||
    !t.isIdentifier(node.left) ||
    (node.operatorToken.kind !== t.SyntaxKind.SlashToken && node.operatorToken.kind !== t.SyntaxKind.PercentToken)
  )
    return
  const update = singleValue(m, f.callback)
  if (
    !update ||
    !t.isBinaryExpression(update) ||
    update.operatorToken.kind !== t.SyntaxKind.PlusEqualsToken ||
    !t.isIdentifier(update.left) ||
    (await symbolCell(m, update.left)) !== f.accumulator
  )
    return
  const read = itemProjection(m)
  const accepted: Term[] = []
  for (const test of f.filters) {
    const result = await read(test)
    if (result?.sort !== "Bool") return
    accepted.push(result)
  }
  const weight = await read(f.callback, update.right)
  if (weight?.sort !== "Float64") return
  const state = emptyFlow()
  state.concrete = false
  const old = m.fresh("positive prefix sum", "Float64", false)
  const k = m.fresh("callback offset", "Float64", false)
  state.facts.push(validLength(f.count), f.guard, validIndex(k, f.count), any(accepted), term("gt", old, ZERO))
  // Strong induction on every nonempty prefix: start at the actual
  // initializer on the first item, then take an arbitrary positive sum.
  const before = choose(term("eq", k, ZERO), literal(f.seed), old)
  const result = term("plus", before, weight)
  return {
    state,
    node,
    code: "ts/div-by-zero",
    bad: not(term("gt", result, ZERO)),
    property: node.right.text + " is positive after every nonempty prefix of the dense filtered list with standard filter and forEach. " + classProjectionPremise,
    message: "Could not prove positivity of the filtered sum.",
    remediation: "Check the filter, summand and accumulator.",
  }
}

const readOnlyKey = async (m: FloatModel, node: Expression, param: string): Promise<boolean> => {
  const { ts: t } = m,
    e = unwrapExpr(t, node)
  if (t.isNumericLiteral(e)) return true
  if (t.isIdentifier(e)) return (await symbolCell(m, e)) === param
  if (t.isPropertyAccessExpression(e)) return await readOnlyKey(m, e.expression, param)
  if (t.isBinaryExpression(e) && e.operatorToken.kind === t.SyntaxKind.QuestionQuestionToken) return (await readOnlyKey(m, e.left, param)) && (await readOnlyKey(m, e.right, param))
  return false
}

type Transition = Obligation & { earlier?: Obligation }
const maxIndex = async (m: FloatModel, f: FoldSite): Promise<Transition | undefined> => {
  const { ts: t } = m,
    body = f.callback.body,
    param = f.callback.parameters[0]!.name
  if (!t.isBlock(body) || body.statements.length !== 3 || !t.isIdentifier(param) || !t.isExpressionStatement(f.use)) return
  const log = body.statements[0]!,
    store = body.statements[1]!,
    assign = body.statements[2]!
  if (
    !t.isVariableStatement(log) ||
    !(log.declarationList.flags & t.NodeFlags.Const) ||
    log.declarationList.declarations.length !== 1 ||
    !t.isExpressionStatement(store) ||
    !t.isExpressionStatement(assign)
  )
    return
  const item = log.declarationList.declarations[0]!
  if (!item.initializer || !t.isIdentifier(item.name)) return
  const itemId = await symbolCell(m, item.name),
    arg = await symbolCell(m, param)
  if (!itemId || !arg) return
  // Addition yields a numeric primitive or a string with a decimal
  // suffix. The latter can only index an ordinary array if it is the
  // canonical spelling of an index. Math.max then converts that exact
  // spelling to its numeric index. Symbol and mixed BigInt errors exit.
  const key = unwrapExpr(t, item.initializer)
  if (
    !t.isBinaryExpression(key) ||
    key.operatorToken.kind !== t.SyntaxKind.PlusToken ||
    !t.isNumericLiteral(key.right) ||
    !Number.isSafeInteger(Number(key.right.text)) ||
    !(await readOnlyKey(m, key.left, arg))
  )
    return
  const target = async (x: Expression, kind: string, id: string): Promise<ElementAccessExpression | undefined> => {
    const e = unwrapExpr(t, x)
    if (
      !t.isBinaryExpression(e) ||
      e.operatorToken.getText() !== kind ||
      !t.isPropertyAccessExpression(e.left) ||
      e.left.name.text === "length" ||
      e.left.name.text === "__proto__"
    )
      return
    const a = e.left.expression
    if (!t.isElementAccessExpression(a) || !t.isIdentifier(a.expression) || !t.isIdentifier(a.argumentExpression) || (await symbolCell(m, a.argumentExpression)) !== id) return
    return a
  }
  const at = await target(store.expression, "=", itemId)
  const last = await target(f.use.expression, "+=", f.accumulator)
  const rhs = unwrapExpr(t, store.expression)
  if (!at || !last || !t.isBinaryExpression(rhs) || (!t.isIdentifier(rhs.right) && !t.isNumericLiteral(rhs.right))) return
  const receiver = await symbolCell(m, at.expression)
  if (!receiver || receiver !== (await symbolCell(m, last.expression)) || !(await m.prog.checker.isArrayType(await m.prog.checker.getTypeAtLocation(at.expression)))) return
  const set = unwrapExpr(t, assign.expression)
  if (!t.isBinaryExpression(set) || set.operatorToken.kind !== t.SyntaxKind.EqualsToken || !t.isIdentifier(set.left) || (await symbolCell(m, set.left)) !== f.accumulator) return
  const call = unwrapExpr(t, set.right)
  if (
    !t.isCallExpression(call) ||
    !t.isPropertyAccessExpression(call.expression) ||
    call.expression.name.text !== "max" ||
    !(await liveBuiltin(m, call.expression.expression, "Math")) ||
    call.arguments.length !== 2 ||
    !t.isIdentifier(call.arguments[0]!) ||
    !t.isIdentifier(call.arguments[1]!) ||
    (await symbolCell(m, call.arguments[0]!)) !== f.accumulator ||
    (await symbolCell(m, call.arguments[1]!)) !== itemId
  )
    return
  const state = emptyFlow()
  state.concrete = false
  const length = m.fresh("destination length", "Float64", false)
  const array = m.allocate(state, "array", last.expression.getText(), { length, epoch: 1, dense: FALSE })
  const current = m.fresh("key converted to Number", "Float64", false)
  const previous = m.fresh("previously selected index", "Float64", false)
  // A missing slot returns undefined. Assigning its property throws,
  // which exits forEach before the subsequent read. Do not discharge
  // the separate obligation at that earlier write.
  const k = m.fresh("callback offset", "Float64", false)
  state.facts.push(validLength(f.count), f.guard, validIndex(k, f.count), validLength(length))
  const start = m.obligations.length
  await readElement(m, state, at, array, num(current))
  const [earlier] = m.obligations.splice(start)
  if (!earlier?.bad) return
  state.facts.push(hasIndex(m, state, array, current), validIndex(previous, length))
  const prior = choose(term("eq", k, ZERO), literal(f.seed), previous)
  const index = term("max", prior, current)
  await readElement(m, state, last, array, num(index))
  const [result] = m.obligations.splice(start)
  if (!result?.bad) return
  return {
    ...result,
    earlier,
    property:
      result.property +
      ". The nonempty dense filter output is visited in order. Each completed callback wrote an existing slot before updating the maximum. Assumes ordinary indexed arrays without extra or inherited keys, ordinary fields, standard filter, forEach and Math.max, and no effects during key conversion.",
  }
}

export const projectFolds = async (m: FloatModel, file: TsSourceFile) => {
  const proofs = new Map<TsNode, Obligation>()
  const enabled = (s: Obligation["code"]) => m.opts.enabledRuleIds?.has(s) ?? true
  if (!enabled("ts/div-by-zero") && !enabled("ts/bounds-out-of-range")) return proofs
  for (const f of await foldSites(m, file)) {
    const value: Transition | undefined = (enabled("ts/div-by-zero") ? await sum(m, f) : undefined) ?? (enabled("ts/bounds-out-of-range") ? await maxIndex(m, f) : undefined)
    if (!value || !m.obligations.some((o) => o.node === value.node && o.code === value.code)) continue
    const guard = await check(m, value.code, [validLength(f.count), f.guard], not(term("gt", f.count, ZERO)))
    if (!guard) continue
    const density = await denseFilter(m, value.code)
    if (!density) continue
    if (value.earlier) proofs.set(value.earlier.node, value.earlier)
    proofs.set(value.node, { ...value, supportingEvidence: [guard, density] })
  }
  return proofs
}
