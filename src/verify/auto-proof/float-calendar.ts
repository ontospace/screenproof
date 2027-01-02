// A loop-local projection on a fresh Date's internal [[DateValue]].
// A valid day ordinal is finite. A clipped Date has NaN as its numeric
// primitive, so a relational test cannot continue the loop.
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { CallExpression, WhileStatement } from "../../lang/ts"
import { forEachChildAsync, flatMapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsNode, type TsExpression, type TsStatement } from "../ast-utils"
import { symbolCell, type FloatModel } from "./float-model"
import { liveBuiltin } from "./float-primitives"
import { decideFloat } from "./float-solver"
import type { TerminationResult } from "./float-termination"
import { all, any, choose, FALSE, literal, not, term, TRUE, type Term } from "./float-terms"

type Zone = "local" | "UTC"
type Update = { kind: "advance"; zone: Zone; step: number }
type Op = Update | { kind: "other" | "continue" | "exit" } | { kind: "branch"; then: Op[]; otherwise: Op[] }
const amount = (m: FloatModel, x: TsExpression): number | undefined => {
  const { ts: t } = m,
    e = unwrapExpr(t, x)
  if (t.isNumericLiteral(e)) return Number(e.text)
  if (t.isPrefixUnaryExpression(e) && t.isNumericLiteral(e.operand) && e.operator === t.SyntaxKind.MinusToken) return -Number(e.operand.text)
}

const standardFormat = async (m: FloatModel, call: CallExpression) => {
  const { ts: t, prog } = m
  const head = unwrapExpr(t, call.expression)
  if (call.arguments.length !== 2 || !t.isStringLiteralLike(call.arguments[1]!)) return false
  const object = t.isPropertyAccessExpression(head) && head.name.text === "format" ? head.expression : undefined
  const name = object ?? head
  if (!t.isIdentifier(name)) return false
  const raw = await prog.checker.getSymbolAtLocation(name)
  if (!raw || !(raw.flags & t.SymbolFlags.Alias) || raw.declarations?.length !== 1) return false
  const d = raw.declarations[0]!
  const clause =
    object && t.isNamespaceImport(d) ? d.parent : !object && t.isImportSpecifier(d) && !d.isTypeOnly && (d.propertyName ?? d.name).text === "format" ? d.parent.parent : undefined
  if (!clause || isTypeOnlyImport(clause) || !t.isImportDeclaration(clause.parent)) return false
  const spec = clause.parent.moduleSpecifier
  // Never infer a library effect from a spelling on a project implementation.
  return t.isStringLiteralLike(spec) && spec.text === "date-fns" && !prog.resolveSourceFile(call.getSourceFile().fileName, spec.text)
}

const lower = async (m: FloatModel, node: WhileStatement) => {
  const { ts: t } = m
  const guard = unwrapExpr(t, node.expression)
  if (!t.isBinaryExpression(guard) || !t.isBlock(node.parent)) return
  const strict = guard.operatorToken.kind === t.SyntaxKind.LessThanToken
  if (!strict && guard.operatorToken.kind !== t.SyntaxKind.LessThanEqualsToken) return
  const cursor = unwrapExpr(t, guard.left)
  if (!t.isIdentifier(cursor)) return
  const site = node.parent.statements.indexOf(node)
  const previous = node.parent.statements[site - 1]
  if (!previous || !t.isVariableStatement(previous) || !(previous.declarationList.flags & t.NodeFlags.Const) || previous.declarationList.declarations.length !== 1) return
  const decl = previous.declarationList.declarations[0]!
  if (!t.isIdentifier(decl.name) || !decl.initializer) return
  const init = unwrapExpr(t, decl.initializer)
  if (!t.isNewExpression(init) || !(await liveBuiltin(m, init.expression, "Date"))) return
  const id = await symbolCell(m, decl.name)
  if (!id || (await symbolCell(m, cursor)) !== id) return
  const allowed = new Set<TsNode>([decl.name, cursor])
  let format = false
  let unsupported = false
  const isCursor = async (e: TsExpression): Promise<boolean> => t.isIdentifier(e) && (await symbolCell(m, e)) === id
  const update = async (e: TsExpression): Promise<Update | undefined> => {
    if (!t.isCallExpression(e) || e.arguments.length !== 1 || !t.isPropertyAccessExpression(e.expression) || e.questionDotToken || e.expression.questionDotToken) return
    const target = e.expression.expression
    const op = e.expression.name.text,
      zone = op === "setDate" ? "local" : op === "setUTCDate" ? "UTC" : undefined
    if (!zone || !(await isCursor(target))) return
    const arg = unwrapExpr(t, e.arguments[0]!)
    if (!t.isBinaryExpression(arg)) return
    const sign = arg.operatorToken.kind === t.SyntaxKind.PlusToken ? 1 : arg.operatorToken.kind === t.SyntaxKind.MinusToken ? -1 : 0
    const offset = amount(m, arg.right)
    if (!sign || offset === undefined || !Number.isFinite(offset)) return
    const getter = unwrapExpr(t, arg.left)
    if (
      !t.isCallExpression(getter) ||
      getter.arguments.length ||
      !t.isPropertyAccessExpression(getter.expression) ||
      getter.questionDotToken ||
      getter.expression.questionDotToken ||
      getter.expression.name.text !== (zone === "local" ? "getDate" : "getUTCDate") ||
      !(await isCursor(getter.expression.expression))
    )
      return
    allowed.add(target)
    allowed.add(getter.expression.expression)
    return { kind: "advance", zone, step: sign * offset }
  }
  const lowerStatement = async (stmt: TsStatement): Promise<Op[]> => {
    if (t.isBlock(stmt)) return await flatMapAsync(stmt.statements, lowerStatement)
    if (t.isExpressionStatement(stmt)) return [(await update(unwrapExpr(t, stmt.expression))) ?? { kind: "other" }]
    if (t.isIfStatement(stmt))
      return [{ kind: "branch", then: await lowerStatement(stmt.thenStatement), otherwise: stmt.elseStatement ? await lowerStatement(stmt.elseStatement) : [] }]
    if (t.isContinueStatement(stmt) && !stmt.label) return [{ kind: "continue" }]
    if (t.isReturnStatement(stmt) || t.isThrowStatement(stmt) || (t.isBreakStatement(stmt) && !stmt.label)) return [{ kind: "exit" }]
    if (!t.isEmptyStatement(stmt) && !t.isVariableStatement(stmt)) unsupported = true
    return [{ kind: "other" }]
  }
  const ops = await lowerStatement(node.statement)
  // The frame includes captured uses before the declaration. Checking all
  // use sites rules out aliases, escapes, nested writes and hidden resets.
  const inspect = async (x: TsNode): Promise<void> => {
    if (unsupported) return
    const callee = t.isCallExpression(x) ? unwrapExpr(t, x.expression) : undefined
    if (t.isWithStatement(x) || (callee && t.isIdentifier(callee) && callee.text === "eval")) unsupported = true
    if (t.isIdentifier(x)) {
      if (x.text === "Date" && !(t.isNewExpression(x.parent) && x.parent.expression === x)) unsupported = true
      if (x.text === "process" || x.text === "globalThis") unsupported = true
      if (!allowed.has(x) && x.text === cursor.text && (await isCursor(x))) {
        const call = x.parent
        if (t.isCallExpression(call) && call.arguments[0] === x && (await standardFormat(m, call))) format = true
        else unsupported = true
      }
    }
    await forEachChildAsync(x, inspect)
  }
  await inspect(node.getSourceFile())
  if (unsupported) return
  return { ops, format, strict, cursor, site, init, limit: amount(m, guard.right) }
}

type Calendar = NonNullable<Awaited<ReturnType<typeof lower>>>
type Path = { live: Term; day: Term }
const range = (x: Term, lo: number, hi: number) => all([term("integer", x), term("ge", x, literal(lo)), term("le", x, literal(hi))])
const ranking = async (m: FloatModel, node: WhileStatement, program: Calendar): Promise<TerminationResult | undefined> => {
  const day = m.fresh(program.cursor.text + ".day", "Float64", false)
  // TimeClip bounds UTC days by 10^8. Local civil time can cross
  // midnight in either direction under a standard time-zone offset.
  const facts = [range(day, -100000001, 100000001)]
  const fails: Term[] = []
  const back: Path[] = []
  const zones = new Set<Zone>()
  const advance = (path: Path, op: Update): Path => {
    zones.add(op.zone)
    const dom = m.fresh(program.cursor.text + ".dayOfMonth", "Float64", false)
    facts.push(range(dom, 1, 31))
    // MakeDay uses ToIntegerOrInfinity and normalises the calendar date
    // through month/year boundaries. In local time a fold selects the
    // earlier occurrence of that wall time and a gap advances it. Thus
    // this is a lower bound for a valid successor, not an elapsed time.
    const sum = term("plus", dom, literal(op.step))
    const replacement = Number.isSafeInteger(op.step) ? sum : term("trunc", sum)
    const delta = term("minus", replacement, dom)
    const next = term("plus", path.day, delta)
    fails.push(all([path.live, not(all([term("safe", replacement), term("safe", delta), term("safe", next)]))]))
    return { live: path.live, day: next }
  }
  const transfer = (body: Op[], input: Path): Path => {
    let path = input
    for (const op of body) {
      if (op.kind === "advance") path = advance(path, op)
      if (op.kind === "branch") {
        // Both successors are feasible in the projection. Unknown calls
        // can return normally or exit abruptly before the next mutation.
        const cond = m.fresh("calendar branch", "Bool", false)
        const yes = transfer(op.then, { ...path, live: all([path.live, cond]) })
        const no = transfer(op.otherwise, { ...path, live: all([path.live, not(cond)]) })
        path = { live: any([yes.live, no.live]), day: choose(cond, yes.day, no.day) }
      }
      if (op.kind === "continue") back.push(path)
      if (op.kind === "continue" || op.kind === "exit") return { ...path, live: FALSE }
    }
    return path
  }
  back.push(transfer(program.ops, { live: TRUE, day }))
  if (zones.size !== 1) return
  const rule = "ts/non-termination"
  const entry = await decideFloat(m.opts, rule, facts, any(back.map((x) => x.live)), "universal")
  if (entry.status !== "sat") return
  for (const p of back) fails.push(all([p.live, not(term("gt", p.day, day))]))
  const evidence = await decideFloat(m.opts, rule, facts, any(fails), "universal")
  if (evidence.status !== "unsat") return
  const zone = zones.has("local") ? "local civil" : "UTC"
  const assumptions =
    "Assumes ordinary Date intrinsics" +
    (zones.has("local") ? " and stable host time-zone rules with standard fold/gap resolution" : "") +
    (program.format ? " and the standard two-argument date-fns.format contract (reads a copy)" : "")
  return {
    node,
    verdict: "proved",
    description: program.cursor.text + "'s " + zone + " day strictly increases on every continuing edge within TimeClip. Invalid dates fail the guard. " + assumptions,
    evidence,
    supportingEvidence: [entry],
  }
}

// A concrete cycle is a stronger obligation than a bad rank. Prove
// entry from an exported nullary function and execute its entire loop
// transition using standard Date methods in this host's zone.
const recurrent = (m: FloatModel, node: WhileStatement, p: Calendar): TerminationResult | undefined => {
  const { ts: t } = m,
    body = node.parent,
    fn = body.parent
  if (
    !t.isBlock(body) ||
    !t.isFunctionDeclaration(fn) ||
    fn.body !== body ||
    fn.parameters.length ||
    !t.isSourceFile(fn.parent) ||
    fn.parent.statements.length !== 1 ||
    fn.asteriskToken ||
    !(t.getCombinedModifierFlags(fn) & t.ModifierFlags.Export) ||
    !m.roots.has(fn) ||
    p.site !== 1 ||
    p.init.arguments?.length !== 1 ||
    p.limit === undefined ||
    !Number.isFinite(p.limit) ||
    !p.ops.every((o) => o.kind === "advance")
  )
    return
  const initial = amount(m, p.init.arguments[0]!)
  if (initial === undefined) return
  const d = new Date(initial),
    before = d.getTime()
  if (!(p.strict ? before < p.limit : before <= p.limit)) return
  for (const op of p.ops) {
    if (op.zone === "UTC") d.setUTCDate(d.getUTCDate() + op.step)
    else d.setDate(d.getDate() + op.step)
  }
  if (!Object.is(before, d.getTime())) return
  const zone = p.ops.some((o) => o.zone === "local") ? ", host zone " + Intl.DateTimeFormat().resolvedOptions().timeZone : " (UTC)"
  return {
    node,
    verdict: "refuted",
    description: "the same Date value satisfies the guard and repeats after the complete calendar transition",
    witness: p.cursor.text + ".getTime() = " + before + zone,
  }
}

const checked = new WeakMap<FloatModel, WeakMap<WhileStatement, Promise<TerminationResult | undefined>>>()
export const calendarLoop = async (m: FloatModel, node: TsNode): Promise<TerminationResult | undefined> => {
  if (!m.ts.isWhileStatement(node) || m.opts.signal?.aborted) return
  let cache = checked.get(m)
  if (!cache) checked.set(m, (cache = new WeakMap()))
  const old = cache.get(node)
  if (old) return await old
  const result = lower(m, node).then(async (p) => p && (recurrent(m, node, p) ?? (await ranking(m, node, p))))
  cache.set(node, result)
  return await result
}
