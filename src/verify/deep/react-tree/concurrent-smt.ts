// Optimistic reducer commutativity lowering and Z3 SMT query/witness helpers for concurrent rendering verification.
import type { EngineReceipt } from "../../../receipt"
import { runZ3Smt2, type SmtRunResult } from "../../smt"
import type { OptimisticSpec } from "./bayleaf-lower"
import { buildSmtOpts, type ReactTreeDeepFinding, type ReactTreeDeepOptions } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

export interface LoweredOptQuery {
  readonly kind: "scalar" | "id-update" | "id-delete" | "index-clobber"
  readonly smt2: string
  readonly logic: "QF_LIA" | "QF_NIA" | "QF_ALIA"
  readonly actionFields: readonly string[]
  readonly tagNames: ReadonlyMap<string, readonly string[]>
  readonly scalarAction: boolean
}
export interface OptimisticCallInfo {
  readonly line: number
  readonly isIndexBased: boolean
  readonly reducerText: string
  readonly mode: OptimisticSpec["mode"]
  readonly query?: LoweredOptQuery
}

const safeIdent = (s: string): string => s.replace(/[^A-Za-z0-9_]/g, "_") || "x"
const emptyMeta = (kind: LoweredOptQuery["kind"], smt2: string): LoweredOptQuery => ({ kind, logic: "QF_ALIA", actionFields: [], tagNames: new Map(), scalarAction: false, smt2 })

const isReducerIndexBased = (ts: TsModule, sf: TsSourceFile, reducerNode: TsNode): boolean => {
  const txt = reducerNode.getText(sf)
  if (/\.id\s*===|\.id\s*!==/.test(txt) && !/\[\s*(?:action|payload|msg)\.index\s*\]|\.\s*splice\s*\(/.test(txt)) return false
  return (
    /\[\s*(?:action|payload|msg|update)?\.?(?:index|idx|i)\s*\]\s*=/.test(txt) ||
    /\.splice\s*\(/.test(txt) ||
    /\.map\s*\(\s*\([^,)]+,\s*([A-Za-z_]\w*)\s*\)\s*=>[\s\S]*?\1\s*===/.test(txt) ||
    /\.filter\s*\(\s*\([^,)]+,\s*([A-Za-z_]\w*)\s*\)\s*=>[\s\S]*?\1\s*!==/.test(txt)
  )
}
const isReducerNonCommutative = (txt: string): boolean =>
  (/[+-]=|\+\s*[a-zA-Z_]|\s[+-]\s/.test(txt) && /\*=|\/=|\*\s*[a-zA-Z_]|\s\*|\s\//.test(txt)) ||
  (/[+-]=|\+\s*[a-zA-Z_]|\s[+-]\s/.test(txt) && /action\.(?:type|kind)[^\n]*\b(?:set|put|replace|reset)\b/i.test(txt))
export const classifyOptimisticMode = (ts: TsModule, sf: TsSourceFile, reducerNode: TsNode): OptimisticSpec["mode"] => {
  if (isReducerIndexBased(ts, sf, reducerNode)) return "index-clobber"
  const txt = reducerNode.getText(sf)
  if (isReducerNonCommutative(txt)) return "non-commutative"
  return /\.filter\s*\(/.test(txt) && /\.id\s*!==/.test(txt) ? "id-delete" : "id-update"
}

const buildCollectionQuery = (kind: "index-clobber" | "id-update" | "id-delete", additiveDelta = false): LoweredOptQuery => {
  if (kind === "index-clobber")
    return emptyMeta(
      kind,
      [
        "(set-logic QF_ALIA)",
        "(declare-const m (Array Int Int))",
        "(declare-const idx1 Int)",
        "(declare-const idx2 Int)",
        "(declare-const val Int)",
        "(assert (<= 0 idx1))",
        "(assert (< idx1 idx2))",
        "(assert (< idx2 4))",
        "(assert (distinct (select m idx2) (select m (+ idx2 1))))",
        "(assert (distinct (select m idx2) val))",
        "(assert (distinct (select m (+ idx2 1)) val))",
        "(define-fun removeAt ((a (Array Int Int)) (k Int)) (Array Int Int) (store (store a k (select a (+ k 1))) (+ k 1) (select a (+ k 2))))",
        "(define-fun replaceAt ((a (Array Int Int)) (k Int) (v Int)) (Array Int Int) (store a k v))",
        "(declare-const r12 Int)",
        "(declare-const r21 Int)",
        "(assert (= r12 (select (replaceAt (removeAt m idx1) idx2 val) idx2)))",
        "(assert (= r21 (select (removeAt (replaceAt m idx2 val) idx1) idx2)))",
        "(assert (not (= r12 r21)))",
        "(check-sat)",
        "(get-model)",
      ].join("\n")
    )
  if (kind === "id-delete")
    return emptyMeta(
      kind,
      [
        "(set-logic QF_ALIA)",
        "(declare-const p (Array Int Bool))",
        "(declare-const id1 Int)",
        "(declare-const id2 Int)",
        "(declare-const r12 (Array Int Bool))",
        "(declare-const r21 (Array Int Bool))",
        "(define-fun apply ((a (Array Int Bool)) (id Int)) (Array Int Bool) (store a id false))",
        "(assert (= r12 (apply (apply p id1) id2)))",
        "(assert (= r21 (apply (apply p id2) id1)))",
        "(assert (not (= r12 r21)))",
        "(check-sat)",
        "(get-model)",
      ].join("\n")
    )
  const updateBody = additiveDelta ? "(store a id (+ (select a id) v))" : "(store a id v)"
  return emptyMeta(
    kind,
    [
      "(set-logic QF_ALIA)",
      "(declare-const m (Array Int Int))",
      "(declare-const id1 Int)",
      "(declare-const id2 Int)",
      "(declare-const v1 Int)",
      "(declare-const v2 Int)",
      "(declare-const r12 (Array Int Int))",
      "(declare-const r21 (Array Int Int))",
      ...(additiveDelta ? [] : ["(assert (not (= id1 id2)))"]),
      `(define-fun apply ((a (Array Int Int)) (id Int) (v Int)) (Array Int Int) ${updateBody})`,
      "(assert (= r12 (apply (apply m id1 v1) id2 v2)))",
      "(assert (= r21 (apply (apply m id2 v2) id1 v1)))",
      "(assert (not (= r12 r21)))",
      "(check-sat)",
      "(get-model)",
    ].join("\n")
  )
}

interface ScalarCtx {
  readonly ts: TsModule
  readonly stateParam: string
  readonly actionParam: string
  readonly fields: Set<string>
  readonly tagsByField: Map<string, string[]>
  scalarAction: boolean
  nonlinear: boolean
}
const tagCodeOf = (ctx: ScalarCtx, field: string, label: string): number => {
  const list = ctx.tagsByField.get(field) ?? []
  const idx = list.indexOf(label)
  if (idx >= 0) return idx
  list.push(label)
  ctx.tagsByField.set(field, list)
  return list.length - 1
}
const actionField = (ts: TsModule, e: TsExpression, actionParam: string): string | undefined =>
  ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === actionParam ? safeIdent(e.name.text) : undefined

const lowerScalarExpr = (expr: TsExpression, ctx: ScalarCtx): string | undefined => {
  const { ts } = ctx
  const e = ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr) ? expr.expression : expr
  if (ts.isNumericLiteral(e)) return Number.isFinite(Number(e.text)) ? String(Math.trunc(Number(e.text))) : undefined
  if (ts.isIdentifier(e)) {
    if (e.text === ctx.stateParam) return "s"
    if (e.text === ctx.actionParam) {
      ctx.scalarAction = true
      return "a_val"
    }
    return undefined
  }
  const f = actionField(ts, e, ctx.actionParam)
  if (f !== undefined) {
    ctx.fields.add(f)
    return `a_${f}`
  }
  if (ts.isPrefixUnaryExpression(e)) {
    const inner = lowerScalarExpr(e.operand, ctx)
    if (inner === undefined) return undefined
    return e.operator === ts.SyntaxKind.MinusToken ? `(- ${inner})` : e.operator === ts.SyntaxKind.ExclamationToken ? `(not ${inner})` : undefined
  }
  if (ts.isConditionalExpression(e)) {
    const [c, t, fl] = [lowerScalarExpr(e.condition, ctx), lowerScalarExpr(e.whenTrue, ctx), lowerScalarExpr(e.whenFalse, ctx)]
    return c !== undefined && t !== undefined && fl !== undefined ? `(ite ${c} ${t} ${fl})` : undefined
  }
  if (ts.isBinaryExpression(e)) {
    const k = e.operatorToken.kind
    const eq = k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken
    const neq = k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken
    if (eq || neq) {
      const [lf, rf] = [actionField(ts, e.left, ctx.actionParam), actionField(ts, e.right, ctx.actionParam)]
      if (lf !== undefined && ts.isStringLiteral(e.right)) {
        ctx.fields.add(lf)
        const c = `(= a_${lf} ${tagCodeOf(ctx, lf, e.right.text)})`
        return neq ? `(not ${c})` : c
      }
      if (rf !== undefined && ts.isStringLiteral(e.left)) {
        ctx.fields.add(rf)
        const c = `(= a_${rf} ${tagCodeOf(ctx, rf, e.left.text)})`
        return neq ? `(not ${c})` : c
      }
    }
    const [l, r] = [lowerScalarExpr(e.left, ctx), lowerScalarExpr(e.right, ctx)]
    if (l === undefined || r === undefined) return undefined
    if (k === ts.SyntaxKind.AsteriskToken) {
      if (!/^-?\d+$/.test(l) && !/^-?\d+$/.test(r)) ctx.nonlinear = true
      return `(* ${l} ${r})`
    }
    if (k === ts.SyntaxKind.PlusToken) return `(+ ${l} ${r})`
    if (k === ts.SyntaxKind.MinusToken) return `(- ${l} ${r})`
    if (eq) return `(= ${l} ${r})`
    if (neq) return `(not (= ${l} ${r}))`
    if (k === ts.SyntaxKind.GreaterThanToken) return `(> ${l} ${r})`
    if (k === ts.SyntaxKind.GreaterThanEqualsToken) return `(>= ${l} ${r})`
    if (k === ts.SyntaxKind.LessThanToken) return `(< ${l} ${r})`
    if (k === ts.SyntaxKind.LessThanEqualsToken) return `(<= ${l} ${r})`
    if (k === ts.SyntaxKind.AmpersandAmpersandToken) return `(and ${l} ${r})`
    if (k === ts.SyntaxKind.BarBarToken) return `(or ${l} ${r})`
  }
  return undefined
}

const lowerStmtListToExpr = (ts: TsModule, stmts: readonly import("typescript").Statement[], ctx: ScalarCtx): string | undefined => {
  const [head, ...rest] = stmts
  if (head === undefined) return undefined
  if (ts.isReturnStatement(head)) return head.expression !== undefined ? lowerScalarExpr(head.expression, ctx) : undefined
  if (ts.isIfStatement(head)) {
    const cond = lowerScalarExpr(head.expression, ctx)
    const t = ts.isBlock(head.thenStatement) ? lowerStmtListToExpr(ts, head.thenStatement.statements, ctx) : lowerStmtListToExpr(ts, [head.thenStatement], ctx)
    const fl =
      head.elseStatement !== undefined
        ? ts.isBlock(head.elseStatement)
          ? lowerStmtListToExpr(ts, head.elseStatement.statements, ctx)
          : lowerStmtListToExpr(ts, [head.elseStatement], ctx)
        : lowerStmtListToExpr(ts, rest, ctx)
    return cond !== undefined && t !== undefined && fl !== undefined ? `(ite ${cond} ${t} ${fl})` : undefined
  }
  if (ts.isSwitchStatement(head)) {
    const disc = actionField(ts, head.expression, ctx.actionParam)
    if (disc === undefined) return undefined
    ctx.fields.add(disc)
    let fallback = lowerStmtListToExpr(ts, rest, ctx) ?? "s"
    const pairs: { code: number; expr: string }[] = []
    for (const cl of head.caseBlock.clauses) {
      const b = lowerStmtListToExpr(ts, cl.statements, ctx)
      if (b === undefined) return undefined
      if (ts.isDefaultClause(cl)) fallback = b
      else if (ts.isStringLiteral(cl.expression)) pairs.push({ code: tagCodeOf(ctx, disc, cl.expression.text), expr: b })
      else return undefined
    }
    return pairs.reduceRight((acc, p) => `(ite (= a_${disc} ${p.code}) ${p.expr} ${acc})`, fallback)
  }
  return undefined
}

export const lowerOptimisticReducer = (ts: TsModule, sf: TsSourceFile, reducerNode: TsNode, mode: OptimisticSpec["mode"]): LoweredOptQuery | undefined => {
  if (mode === "index-clobber") return buildCollectionQuery("index-clobber")
  const txt = reducerNode.getText(sf)
  if (/\.filter\s*\(/.test(txt) && /\.id\s*!==/.test(txt)) return buildCollectionQuery("id-delete")
  if (/\.map\s*\(/.test(txt) && /\.id\s*===/.test(txt) && !isReducerNonCommutative(txt)) return buildCollectionQuery("id-update", /\+\s*(?:action|payload|delta)/.test(txt))
  const fn = ts.isArrowFunction(reducerNode) || ts.isFunctionExpression(reducerNode) || ts.isFunctionDeclaration(reducerNode) ? reducerNode : undefined
  if (fn === undefined || fn.parameters.length < 2 || fn.body === undefined) return undefined
  const [sParam, aParam] = [
    ts.isIdentifier(fn.parameters[0]!.name) ? fn.parameters[0]!.name.text : undefined,
    ts.isIdentifier(fn.parameters[1]!.name) ? fn.parameters[1]!.name.text : undefined,
  ]
  if (sParam === undefined || aParam === undefined) return undefined
  const ctx: ScalarCtx = { ts, stateParam: sParam, actionParam: aParam, fields: new Set(), tagsByField: new Map(), scalarAction: false, nonlinear: false }
  const bodyExpr = ts.isBlock(fn.body) ? lowerStmtListToExpr(ts, fn.body.statements, ctx) : lowerScalarExpr(fn.body, ctx)
  const argNames = [...(ctx.scalarAction ? ["val"] : []), ...ctx.fields]
  if (bodyExpr === undefined || argNames.length === 0) return undefined
  const logic: "QF_LIA" | "QF_NIA" = ctx.nonlinear ? "QF_NIA" : "QF_LIA"
  const dom: string[] = []
  ctx.tagsByField.forEach((labels, field) => {
    if (!ctx.fields.has(field) || labels.length === 0) return
    const opts = [...labels.map((_, i) => i), labels.length]
    for (const p of ["a1", "a2"]) dom.push(`(assert (or ${opts.map((i) => `(= ${p}_${field} ${i})`).join(" ")}))`)
  })
  const [a1, a2] = [argNames.map((n) => `a1_${n}`).join(" "), argNames.map((n) => `a2_${n}`).join(" ")]
  return {
    kind: "scalar",
    logic,
    actionFields: [...ctx.fields],
    tagNames: new Map([...ctx.tagsByField.entries()].map(([k, v]) => [k, [...v]])),
    scalarAction: ctx.scalarAction,
    smt2: [
      `(set-logic ${logic})`,
      "(declare-const s Int)",
      ...argNames.flatMap((n) => [`(declare-const a1_${n} Int)`, `(declare-const a2_${n} Int)`]),
      ...dom,
      `(define-fun apply ((s Int) ${argNames.map((n) => `(a_${n} Int)`).join(" ")}) Int ${bodyExpr})`,
      "(declare-const r12 Int)",
      "(declare-const r21 Int)",
      `(assert (= r12 (apply (apply s ${a1}) ${a2})))`,
      `(assert (= r21 (apply (apply s ${a2}) ${a1})))`,
      "(assert (not (= r12 r21)))",
      "(check-sat)",
      "(get-model)",
    ].join("\n"),
  }
}

const parseModelInt = (model: string | undefined, name: string): number | undefined => {
  if (model === undefined) return undefined
  const m = new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Int\\s+(?:\\(-\\s*(\\d+)\\)|(-?\\d+))\\)`).exec(model)
  return m === null ? undefined : m[1] !== undefined ? -Number(m[1]) : Number(m[2])
}
const formatActionModel = (q: LoweredOptQuery, model: string | undefined, prefix: "a1" | "a2"): string => {
  if (q.scalarAction && q.actionFields.length === 0) return String(parseModelInt(model, `${prefix}_val`) ?? 0)
  return `{${q.actionFields
    .map((f) => {
      const v = parseModelInt(model, `${prefix}_${f}`)
      const tags = q.tagNames.get(f)
      if (tags !== undefined && v !== undefined) return `${f}="${tags[v] ?? "other"}"`
      return `${f}=${v ?? 0}`
    })
    .join(", ")}}`
}
const formatOptCounterexample = (opt: OptimisticCallInfo, model: string | undefined): string => {
  if (opt.query?.kind === "index-clobber" || opt.isIndexBased) {
    const [i1, i2] = [parseModelInt(model, "idx1") ?? 0, parseModelInt(model, "idx2") ?? 1]
    return `Deleting at index ${i1} before replacing at index ${i2} shifts target index ${i2} down, clobbering the wrong item.`
  }
  if (opt.query?.kind === "scalar" && model !== undefined) {
    const [r12, r21] = [parseModelInt(model, "r12"), parseModelInt(model, "r21")]
    if (r12 !== undefined && r21 !== undefined) {
      return `Starting from state ${parseModelInt(model, "s") ?? 0}, applying ${formatActionModel(opt.query, model, "a1")} then ${formatActionModel(opt.query, model, "a2")} produces ${r12}, whereas reversing the order produces ${r21}.`
    }
  }
  return "Reordering two optimistic actions produces different state (e.g., (0 + 1) * 2 != (0 * 2) + 1)."
}
const compactReducerText = (text: string, maxLen = 80): string => {
  const collapsed = text.replace(/\s+/g, " ").trim()
  return collapsed.length > maxLen ? `${collapsed.slice(0, maxLen - 3)}...` : collapsed
}
const optMessage = (opt: OptimisticCallInfo): string =>
  opt.isIndexBased
    ? `useOptimistic reducer "${compactReducerText(opt.reducerText)}" uses index-based updates that do not commute with concurrent deletion/insertion (rollback clobber risk).`
    : `useOptimistic reducer "${compactReducerText(opt.reducerText)}" applies non-commutative updates that can diverge under concurrent rollback/replay.`

export interface OptCheckItem {
  readonly comp: { readonly name: string; readonly file: string }
  readonly opt: OptimisticCallInfo
}

export const runOptimisticQueries = (optItems: readonly OptCheckItem[], opts: ReactTreeDeepOptions): Promise<(SmtRunResult | undefined)[]> => {
  const smtCache = new Map<string, Promise<SmtRunResult>>()
  return Promise.all(
    optItems.map(({ opt }) => {
      if (opt.query === undefined) return Promise.resolve<SmtRunResult | undefined>(undefined)
      const hit = smtCache.get(opt.query.smt2)
      if (hit !== undefined) return hit
      const p = runZ3Smt2(opt.query.smt2, buildSmtOpts(opt.query.logic, "react-tree/optimistic-commutativity", opts))
      smtCache.set(opt.query.smt2, p)
      return p
    })
  )
}

export const collectOptimisticFindings = (
  optItems: readonly OptCheckItem[],
  optResults: readonly (SmtRunResult | undefined)[],
  findings: ReactTreeDeepFinding[]
): { readonly receipts: EngineReceipt[]; readonly sawSmt: boolean } => {
  const receipts: EngineReceipt[] = []
  let sawSmt = false
  for (let i = 0; i < optItems.length; i += 1) {
    const [{ comp, opt }, res] = [optItems[i]!, optResults[i]]
    if (res?.receipt !== undefined) receipts.push(res.receipt)
    if (res?.status === "sat") {
      sawSmt = true
      findings.push({
        code: "concurrent-optimistic-rollback-clobber",
        severity: "error",
        check: "concurrent",
        component: comp.name,
        file: comp.file,
        line: opt.line,
        level: "smt-proved",
        message: optMessage(opt),
        counterexample: formatOptCounterexample(opt, res.model),
      })
    } else if (res?.status === "unsat") sawSmt = true
    else if (opt.isIndexBased || opt.mode === "non-commutative")
      findings.push({
        code: "concurrent-optimistic-rollback-clobber",
        severity: "error",
        check: "concurrent",
        component: comp.name,
        file: comp.file,
        line: opt.line,
        level: "static-ir-proved",
        message: optMessage(opt),
        counterexample: formatOptCounterexample(opt, undefined),
      })
  }
  return { receipts, sawSmt }
}
