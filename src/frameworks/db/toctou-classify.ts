// ts-dataflow-backed DB read/write classification, guard atoms, must-hold facts, and interprocedural helper summaries.
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import { buildCfg, queryFactDominates, type CfgEdge, type CfgGraph, type CfgOp, type DataflowProgram } from "../../verify/ts-dataflow"
import { dialectOf } from "./sql-dialect"
import { extractSqlCalls, SQL_METHOD_NAMES, sqlOperationsOf, type SqlCall } from "./toctou-sql"
import { calleeName } from "./webhook-cfg"

export type ToctouCmpOp = ">=" | ">" | "<=" | "<" | "===" | "!==" | "==" | "!="
export type FnDecl = import("typescript").FunctionLikeDeclaration
export type CallNode = import("typescript").CallExpression
export type Term =
  | { readonly kind: "expr"; readonly node: TsExpression; readonly path: readonly string[] }
  | { readonly kind: "param"; readonly index: number; readonly path: readonly string[] }
export type Atom =
  | { readonly kind: "cmp"; readonly lhs: Term; readonly op: ToctouCmpOp; readonly rhs: Term; readonly negated: boolean }
  | { readonly kind: "bool"; readonly term: Term; readonly negated: boolean }
export interface ReadInfo {
  readonly singleResult?: boolean
  readonly model: string
  readonly sql: string
  readonly sqlCalls: readonly SqlCall[]
  readonly node: CallNode
  readonly site: CallNode
  readonly substitutions?: ReadonlyMap<string, TsExpression>
  readonly lock: boolean
}
export interface ReadVar extends ReadInfo {
  readonly symbolId: string
  readonly blockId: number
  readonly opIndex: number
  readonly fieldBinding?: string
}
export interface WriteHit {
  readonly model: string
  readonly isDelete: boolean
  readonly sqlCalls: readonly SqlCall[]
  readonly node: CallNode
}
export interface MustFacts {
  readonly atoms: readonly Atom[]
  readonly unmodeled: readonly string[]
}
interface FnSummary {
  readonly guards: readonly Atom[]
  readonly alwaysThrows: boolean
  readonly unmodeled: readonly string[]
  readonly read?: ReadInfo
}
type Fact = { readonly top: true } | { readonly top: false; readonly atoms: ReadonlyMap<string, Atom>; readonly unmod: ReadonlySet<string> }

const CMP_OPS = new Set<string>([">=", ">", "<=", "<", "===", "!==", "==", "!="])
const READ_METHODS = new Set(["findUnique", "findUniqueOrThrow", "findFirst", "findFirstOrThrow", "findOne", "findOneBy", "findById", "get", "query", "execute"])
const ORM_WRITE_METHODS = new Set(["update", "updateMany", "upsert", "save", "delete", "deleteMany", "decrement", "increment"])
const DELETE_METHODS = new Set(["delete", "deleteMany"])
const EMPTY_SUMMARY: FnSummary = { guards: [], alwaysThrows: false, unmodeled: [] }
const TOP: Fact = { top: true }

export const flipOp = (op: ToctouCmpOp): ToctouCmpOp => (op === "<" ? ">" : op === "<=" ? ">=" : op === ">" ? "<" : op === ">=" ? "<=" : op)

export interface ToctouAnalysis {
  readonly prog: DataflowProgram
  readonly mustFactsAt: (cfg: CfgGraph, blockId: number, opIndex: number) => MustFacts | undefined
  readonly readVars: (cfg: CfgGraph) => ReadonlyMap<string, ReadVar>
  readonly classifyWrite: (call: CallNode) => WriteHit | undefined
  readonly readFieldOf: (term: Term, readVars: ReadonlyMap<string, ReadVar>) => { readonly read: ReadVar; readonly field: string } | undefined
  readonly rootSymbol: (expr: TsExpression) => string | undefined
  readonly constValue: (expr: TsExpression) => TsExpression
  readonly callChain: (call: CallNode) => readonly { readonly name: string; readonly call: CallNode }[]
}

/** Create a memoized TOCTOU analysis over a shared DataflowProgram (helper summaries are cached per declaration). */
export const createToctouAnalysis = (prog: DataflowProgram, isCtrl: (c: CallNode) => boolean): ToctouAnalysis => {
  const { ts } = prog
  const summaries = new Map<FnDecl, FnSummary>()

  const chainOf = (raw: TsExpression): { readonly root: TsExpression; readonly path: string[] } => {
    const rev: string[] = []
    let cur = unwrapExpr(ts, raw)
    while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur) || ts.isNonNullExpression(cur)) {
      if (ts.isPropertyAccessExpression(cur)) rev.push(cur.name.text)
      else if (ts.isElementAccessExpression(cur) && ts.isStringLiteralLike(cur.argumentExpression)) rev.push(cur.argumentExpression.text)
      cur = unwrapExpr(ts, cur.expression)
    }
    return { root: cur, path: rev.reverse() }
  }
  const rootSymbol = (expr: TsExpression): string | undefined => {
    const { root } = chainOf(expr)
    return ts.isIdentifier(root) ? prog.symbolId(root) : undefined
  }
  const constDeclInit = (id: import("typescript").Identifier): TsExpression | undefined => {
    const sym = prog.symbolOf(id)
    const d = sym?.valueDeclaration ?? sym?.declarations?.[0]
    if (d === undefined || !ts.isVariableDeclaration(d) || d.initializer === undefined || !ts.isIdentifier(d.name)) return undefined
    return ts.isVariableDeclarationList(d.parent) && (d.parent.flags & ts.NodeFlags.Const) !== 0 ? d.initializer : undefined
  }
  const constValue = (expr: TsExpression, seen = new Set<string>()): TsExpression => {
    const u = unwrapExpr(ts, expr)
    if (ts.isIdentifier(u)) {
      const id = prog.symbolId(u)
      const init = id !== undefined && !seen.has(id) ? constDeclInit(u) : undefined
      return init !== undefined ? constValue(init, new Set([...seen, id!])) : u
    }
    if (ts.isPropertyAccessExpression(u)) {
      const obj = constValue(u.expression, seen)
      if (ts.isObjectLiteralExpression(obj)) {
        const p = obj.properties.find((x) => ts.isPropertyAssignment(x) && (ts.isIdentifier(x.name) || ts.isStringLiteral(x.name)) && x.name.text === u.name.text)
        if (p !== undefined && ts.isPropertyAssignment(p)) return constValue(p.initializer, seen)
      }
    }
    return u
  }

  const opOf = (k: number): ToctouCmpOp | undefined => {
    const t = ts.tokenToString(k) ?? ""
    return CMP_OPS.has(t) ? (t as ToctouCmpOp) : undefined
  }
  const exprTerm = (node: TsExpression): Term => ({ kind: "expr", node: unwrapExpr(ts, node), path: [] })
  const decompose = (expr: TsExpression, negated: boolean, out: Atom[], seen: Set<string>): void => {
    const u = unwrapExpr(ts, expr)
    if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) return decompose(u.operand, !negated, out, seen)
    if (ts.isBinaryExpression(u)) {
      const k = u.operatorToken.kind
      if (k === ts.SyntaxKind.AmpersandAmpersandToken || k === ts.SyntaxKind.BarBarToken) {
        if ((k === ts.SyntaxKind.AmpersandAmpersandToken) === !negated) {
          decompose(u.left, negated, out, seen)
          decompose(u.right, negated, out, seen)
        }
        return
      }
      const op = opOf(k)
      if (op !== undefined) out.push({ kind: "cmp", lhs: exprTerm(u.left), op, rhs: exprTerm(u.right), negated })
      return
    }
    if (ts.isIdentifier(u)) {
      const id = prog.symbolId(u)
      const init = id !== undefined && !seen.has(id) ? constDeclInit(u) : undefined
      if (init !== undefined) decompose(init, negated, out, new Set([...seen, id!]))
    }
    if (ts.isIdentifier(u) || ts.isPropertyAccessExpression(u) || ts.isElementAccessExpression(u)) out.push({ kind: "bool", term: exprTerm(u), negated })
  }

  const termKey = (t: Term): string =>
    t.kind === "param" ? `p${t.index}.${t.path.join(".")}` : `${t.node.getSourceFile().fileName}:${t.node.pos}:${t.node.end}.${t.path.join(".")}`
  const atomKey = (a: Atom): string => (a.kind === "cmp" ? `c:${termKey(a.lhs)}:${a.op}:${termKey(a.rhs)}:${a.negated}` : `b:${termKey(a.term)}:${a.negated}`)
  const termRoot = (t: Term): string | undefined => (t.kind === "expr" ? rootSymbol(t.node) : undefined)

  const substTerm = (t: Term, call: CallNode): Term | undefined => {
    if (t.kind === "expr") return t
    const arg = call.arguments[t.index]
    return arg === undefined || ts.isSpreadElement(arg) ? undefined : { kind: "expr", node: unwrapExpr(ts, arg), path: t.path }
  }
  const substAtoms = (guards: readonly Atom[], call: CallNode): Atom[] => {
    const out: Atom[] = []
    for (const g of guards) {
      if (g.kind === "bool") {
        const t = substTerm(g.term, call)
        if (t === undefined || t.kind !== "expr") continue
        if (t.path.length === 0) decompose(t.node, g.negated, out, new Set())
        else out.push({ kind: "bool", term: t, negated: g.negated })
        continue
      }
      const [l, r] = [substTerm(g.lhs, call), substTerm(g.rhs, call)]
      if (l !== undefined && r !== undefined) out.push({ ...g, lhs: l, rhs: r })
    }
    return out
  }

  const isNeverCall = (call: CallNode): boolean => {
    const sig = prog.checker.getResolvedSignature(call)
    return sig !== undefined && (prog.checker.getReturnTypeOfSignature(sig).flags & ts.TypeFlags.Never) !== 0
  }
  const addAtoms = (f: Fact, atoms: readonly Atom[], unmod: readonly string[] = []): Fact => {
    if (f.top || (atoms.length === 0 && unmod.length === 0)) return f
    const next = new Map(f.atoms)
    for (const a of atoms) next.set(atomKey(a), a)
    return { top: false, atoms: next, unmod: unmod.length > 0 ? new Set([...f.unmod, ...unmod]) : f.unmod }
  }
  const kill = (f: Fact, sym: string): Fact => {
    if (f.top) return f
    const next = new Map<string, Atom>()
    for (const [k, a] of f.atoms) {
      const roots = a.kind === "cmp" ? [termRoot(a.lhs), termRoot(a.rhs)] : [termRoot(a.term)]
      if (!roots.includes(sym)) next.set(k, a)
    }
    return next.size === f.atoms.size ? f : { top: false, atoms: next, unmod: f.unmod }
  }
  const transferOp = (f: Fact, op: CfgOp): Fact => {
    if (f.top) return f
    if (op.kind === "def" || op.kind === "assign") return kill(f, op.symbolId)
    if (op.kind === "concurrent") return op.branches.reduce<Fact>((acc, br) => br.reduce<Fact>((s, inner) => transferOp(s, inner), acc), f)
    if (op.kind !== "call" || !ts.isCallExpression(op.node)) return f
    if (isNeverCall(op.node)) return TOP
    const decl = prog.resolveCalleeDecl(op.node)
    if (decl?.body === undefined) return f
    const s = summaryOf(decl)
    return s.alwaysThrows ? (s.unmodeled.length > 0 ? addAtoms(f, [], s.unmodeled) : TOP) : addAtoms(f, substAtoms(s.guards, op.node), s.unmodeled)
  }
  const transferEdge = (f: Fact, e: CfgEdge): Fact => {
    if (f.top || e.assume === undefined) return f
    const out: Atom[] = []
    decompose(e.assume.condExpr, e.assume.negated, out, new Set())
    return addAtoms(f, out)
  }
  const join = (a: Fact, b: Fact): Fact => {
    if (a.top) return b
    if (b.top) return a
    const atoms = new Map<string, Atom>()
    for (const [k, v] of a.atoms) if (b.atoms.has(k)) atoms.set(k, v)
    return { top: false, atoms, unmod: new Set([...a.unmod, ...b.unmod]) }
  }
  const equals = (a: Fact, b: Fact): boolean =>
    a.top || b.top
      ? a.top === b.top
      : a.atoms.size === b.atoms.size && a.unmod.size === b.unmod.size && [...a.atoms.keys()].every((k) => b.atoms.has(k)) && [...a.unmod].every((u) => b.unmod.has(u))

  const factAt = (cfg: CfgGraph, blockId: number, opIndex: number): { readonly fact?: Fact; readonly unmodeled: readonly string[] } => {
    let captured: Fact | undefined
    const res = queryFactDominates<Fact>({
      graph: cfg,
      sinkBlockId: blockId,
      sinkOpIndex: opIndex,
      initialFact: { top: false, atoms: new Map(), unmod: new Set() },
      transferOp: (f, op) => transferOp(f, op),
      transferEdge,
      join,
      equals,
      factHolds: (f) => {
        captured ??= f
        return true
      },
    })
    return { fact: captured, unmodeled: res.unmodeledReasons }
  }
  const mustFactsAt = (cfg: CfgGraph, blockId: number, opIndex: number): MustFacts | undefined => {
    const { fact, unmodeled } = factAt(cfg, blockId, opIndex)
    if (fact === undefined || fact.top) return undefined
    return { atoms: [...fact.atoms.values()], unmodeled: [...new Set([...unmodeled, ...fact.unmod])] }
  }

  const toParamTerm = (decl: FnDecl, t: Term): Term | undefined => {
    if (t.kind === "param") return t
    const { root, path } = chainOf(t.node)
    if (ts.isNumericLiteral(root) || ts.isPrefixUnaryExpression(root)) return t
    if (!ts.isIdentifier(root)) return undefined
    const d = prog.symbolOf(root)?.valueDeclaration
    const idx = d !== undefined && ts.isParameter(d) && d.parent === decl && ts.isIdentifier(d.name) ? decl.parameters.indexOf(d) : -1
    return idx >= 0 ? { kind: "param", index: idx, path: [...path, ...t.path] } : undefined
  }
  const toParamAtom = (decl: FnDecl, a: Atom): Atom | undefined => {
    if (a.kind === "bool") {
      const t = toParamTerm(decl, a.term)
      return t !== undefined && t.kind === "param" ? { ...a, term: t } : undefined
    }
    const [l, r] = [toParamTerm(decl, a.lhs), toParamTerm(decl, a.rhs)]
    return l !== undefined && r !== undefined && (l.kind === "param" || r.kind === "param") ? { ...a, lhs: l, rhs: r } : undefined
  }
  const summaryOf = (decl: FnDecl): FnSummary => {
    const hit = summaries.get(decl)
    if (hit !== undefined) return hit
    summaries.set(decl, EMPTY_SUMMARY)
    const cfg = buildCfg(prog, decl)
    const exits = cfg.exitIds.map((id) => factAt(cfg, id, 0))
    const live = exits.filter((e): e is { readonly fact: Fact; readonly unmodeled: readonly string[] } => e.fact !== undefined && !e.fact.top)
    const unmodeled = [...new Set(exits.flatMap((e) => [...e.unmodeled, ...(e.fact !== undefined && !e.fact.top ? e.fact.unmod : [])]))]
    const joined = live.reduce<Fact>((acc, e) => join(acc, e.fact), TOP)
    const guards = joined.top ? [] : [...joined.atoms.values()].map((a) => toParamAtom(decl, a)).filter((a): a is Atom => a !== undefined)
    const read = readReturnOf(cfg)
    const s: FnSummary = { guards, alwaysThrows: live.length === 0, unmodeled, ...(read !== undefined ? { read } : {}) }
    summaries.set(decl, s)
    return s
  }

  const callChain = (call: CallNode): { readonly name: string; readonly call: CallNode }[] => {
    const out: { readonly name: string; readonly call: CallNode }[] = []
    let cur: TsExpression = call
    while (ts.isCallExpression(cur)) {
      out.push({ name: calleeName(ts, cur) ?? "", call: cur })
      const c = unwrapExpr(ts, cur.expression)
      if (!ts.isPropertyAccessExpression(c)) break
      cur = unwrapExpr(ts, c.expression)
    }
    return out
  }
  const lastSeg = (raw: string): string => (raw.split(".").pop() ?? raw).replace(/["'`]/g, "").toLowerCase()
  const ormModel = (call: CallNode): string => {
    const c = unwrapExpr(ts, call.expression)
    const recv = ts.isPropertyAccessExpression(c) ? unwrapExpr(ts, c.expression) : undefined
    return recv !== undefined && ts.isPropertyAccessExpression(recv) ? recv.name.text.toLowerCase() : ""
  }
  const tableArg = (call: CallNode): string | undefined => {
    const a0 = call.arguments[0] !== undefined ? unwrapExpr(ts, call.arguments[0]) : undefined
    return a0 !== undefined && (ts.isIdentifier(a0) || ts.isPropertyAccessExpression(a0)) ? lastSeg(a0.getText()) : undefined
  }
  const classifyReadCall = (call: CallNode): ReadInfo | undefined => {
    if (isCtrl(call)) return undefined
    const operations = sqlOperationsOf(ts, call, dialectOf(prog, call))
    const sqlCalls = operations.map((operation) => operation.call)
    const base = { node: call, site: call, sqlCalls }
    for (const { call: source, lowering } of operations) {
      if (lowering.status === "fragment") continue
      // Rejected text has an unknown table. It matches every write, and the row lowering reports the parser's reason.
      if (lowering.status === "unparsed") return { ...base, model: "", sql: source.sql, lock: false }
      if (lowering.writes.length > 0) return undefined
      if (lowering.status === "unsupported" && lowering.selects) return { ...base, model: lowering.table ?? "", sql: source.sql, lock: false }
      if (lowering.status === "statement" && lowering.statement.kind === "select")
        return { ...base, model: lowering.statement.table.name, sql: source.sql, lock: operations.length === 1 && lowering.statement.lock }
    }
    const chain = callChain(call)
    const from = chain.find((l) => l.name === "from")
    if (from !== undefined && chain.some((l) => l.name === "select")) {
      const forLink = chain.find((l) => l.name === "for")
      const mode = forLink?.call.arguments[0] !== undefined ? constValue(forLink.call.arguments[0]) : undefined
      const lock = mode !== undefined && ts.isStringLiteralLike(mode) && /^(?:update|no key update)$/i.test(mode.text)
      return { ...base, model: tableArg(from.call) ?? "", sql: "", lock }
    }
    const name = calleeName(ts, call)
    if (name !== undefined && READ_METHODS.has(name) && !SQL_METHOD_NAMES.has(name))
      return { ...base, model: ormModel(call), sql: "", lock: false, singleResult: name === "findUnique" || name === "findUniqueOrThrow" }
    const decl = prog.resolveCalleeDecl(call)
    const summary = decl?.body !== undefined ? summaryOf(decl).read : undefined
    if (summary === undefined || decl === undefined) return undefined
    const substitutions = new Map<string, TsExpression>()
    decl.parameters.forEach((param, index) => {
      const sym = ts.isIdentifier(param.name) ? prog.symbolId(param.name) : undefined
      const arg = call.arguments[index]
      if (sym !== undefined && arg !== undefined) substitutions.set(sym, arg)
    })
    for (const [key, value] of summary.substitutions ?? []) {
      const parentSymbol = ts.isIdentifier(value) ? prog.symbolId(value) : undefined
      substitutions.set(key, parentSymbol !== undefined ? (substitutions.get(parentSymbol) ?? value) : value)
    }
    return { ...summary, site: call, substitutions }
  }
  const ROW_WRAPPER_PROPS = new Set(["rows", "records", "recordset"])
  const isNullishExpr = (e: TsExpression): boolean => e.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(e) && e.text === "undefined")
  const unwrapReadExpr = (raw: TsExpression): TsExpression => {
    let u = unwrapExpr(ts, raw)
    for (;;) {
      if (ts.isAwaitExpression(u)) {
        u = unwrapExpr(ts, u.expression)
        continue
      }
      if (ts.isBinaryExpression(u) && (u.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || u.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
        if (isNullishExpr(unwrapExpr(ts, u.right))) {
          u = unwrapExpr(ts, u.left)
          continue
        }
      }
      if (ts.isConditionalExpression(u)) {
        const wt = unwrapExpr(ts, u.whenTrue)
        const wf = unwrapExpr(ts, u.whenFalse)
        if (isNullishExpr(wf)) {
          u = wt
          continue
        }
        if (isNullishExpr(wt)) {
          u = wf
          continue
        }
      }
      return u
    }
  }
  const classifyReadExpr = (raw: TsExpression, vars: ReadonlyMap<string, ReadVar>): (ReadInfo & { readonly fieldBinding?: string }) | undefined => {
    const u = unwrapReadExpr(raw)
    if (ts.isCallExpression(u)) return classifyReadCall(u)
    const { root, path } = chainOf(u)
    const src = ts.isIdentifier(root) ? vars.get(prog.symbolId(root) ?? "") : undefined
    if (src === undefined || src.fieldBinding !== undefined) return undefined
    const last = path[path.length - 1]
    const fieldBinding = last !== undefined && !ROW_WRAPPER_PROPS.has(last) ? last : undefined
    return { ...src, ...(fieldBinding !== undefined ? { fieldBinding } : {}) }
  }
  const bindingField = (node: TsNode): string | undefined => {
    if (!ts.isBindingElement(node) || !ts.isObjectBindingPattern(node.parent)) return undefined
    const pn = node.propertyName
    return pn !== undefined ? (ts.isIdentifier(pn) || ts.isStringLiteral(pn) ? pn.text : undefined) : ts.isIdentifier(node.name) ? node.name.text : undefined
  }
  const readVars = (cfg: CfgGraph): ReadonlyMap<string, ReadVar> => {
    const vars = new Map<string, ReadVar>()
    for (let changed = true; changed;) {
      changed = false
      for (const b of cfg.blocks) {
        b.ops.forEach((op, i) => {
          if (op.kind !== "def" || op.expr === undefined || vars.has(op.symbolId)) return
          const r = classifyReadExpr(op.expr, vars)
          if (r === undefined) return
          const bf = bindingField(op.node)
          const originatingRead = [...vars.values()].find((v) => v.site === r.site)
          vars.set(op.symbolId, {
            ...r,
            symbolId: op.symbolId,
            blockId: originatingRead?.blockId ?? b.id,
            opIndex: originatingRead?.opIndex ?? i,
            ...(bf !== undefined ? { fieldBinding: bf } : {}),
          })
          changed = true
        })
      }
    }
    return vars
  }
  const readReturnOf = (cfg: CfgGraph): ReadInfo | undefined => {
    const vars = readVars(cfg)
    for (const b of cfg.blocks) {
      for (const op of b.ops) {
        const r = op.kind === "return" && op.expr !== undefined ? classifyReadExpr(op.expr, vars) : undefined
        if (r !== undefined && r.fieldBinding === undefined) return r
      }
    }
    return undefined
  }

  const classifyWrite = (call: CallNode): WriteHit | undefined => {
    const writes = sqlOperationsOf(ts, call, dialectOf(prog, call)).filter(
      ({ lowering }) => lowering.status === "unparsed" || (lowering.status !== "fragment" && lowering.writes.length > 0)
    )
    if (writes.length > 0) {
      const facts = writes.flatMap(({ lowering }) => ("writes" in lowering ? lowering.writes : []))
      const tables = new Set(facts.map((fact) => fact.table.name))
      const known = tables.size === 1 && writes.every(({ lowering }) => lowering.status !== "unparsed")
      return {
        model: known ? [...tables][0]! : "",
        isDelete: facts.length > 0 && facts.every((fact) => fact.kind === "delete"),
        sqlCalls: writes.map((write) => write.call),
        node: call,
      }
    }
    const sqlCalls = extractSqlCalls(ts, call).filter((item) => item.node === call || ts.isTaggedTemplateExpression(item.node))
    if (sqlCalls.some((c) => !c.isFragment)) return undefined
    const chain = callChain(call)
    const drz = chain.find(
      (l) =>
        (l.name === "update" && chain.some((c) => c.name === "set") && tableArg(l.call) !== undefined) ||
        (l.name === "delete" && tableArg(l.call) !== undefined && ormModel(l.call) === "")
    )
    if (drz !== undefined) {
      const parent = call.parent
      if (ts.isPropertyAccessExpression(parent) && parent.expression === call && ts.isCallExpression(parent.parent) && parent.parent.expression === parent) return undefined
      return { model: tableArg(drz.call) ?? "", isDelete: drz.name === "delete", sqlCalls: [], node: call }
    }
    const name = calleeName(ts, call)
    if (name === undefined || !ORM_WRITE_METHODS.has(name)) return undefined
    return { model: ormModel(call), isDelete: DELETE_METHODS.has(name), sqlCalls: [], node: call }
  }

  const readFieldOf = (term: Term, vars: ReadonlyMap<string, ReadVar>): { readonly read: ReadVar; readonly field: string } | undefined => {
    if (term.kind !== "expr") return undefined
    const { root, path } = chainOf(term.node)
    const read = ts.isIdentifier(root) ? vars.get(prog.symbolId(root) ?? "") : undefined
    if (read === undefined) return undefined
    const full = [...path, ...term.path]
    if (read.fieldBinding !== undefined) return full.length === 0 ? { read, field: read.fieldBinding } : undefined
    const field = full[full.length - 1]
    return field !== undefined ? { read, field } : undefined
  }

  return { prog, mustFactsAt, readVars, classifyWrite, readFieldOf, rootSymbol, constValue: (e) => constValue(e), callChain }
}
