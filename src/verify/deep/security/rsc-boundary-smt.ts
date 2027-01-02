// Cache-tag QF_SLIA SMT builders and Flight taint-reachability QF_LIA graph/SMT verifier helpers.
import { readSmtModel, smtBoolean, smtInteger, smtString } from "../../smt-output"
import type * as tsModule from "../../../lang/ts"
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache } from "../../ast-utils"

export type TsModule = typeof tsModule
export type TsNode = tsModule.Node
export type TsSourceFile = tsModule.SourceFile
export type TsExpression = tsModule.Expression

export interface RscSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface SymbolicTagPattern {
  readonly raw: string
  readonly parts: readonly ({ readonly kind: "lit"; readonly value: string } | { readonly kind: "var"; readonly name: string })[]
}
export interface TaintNode {
  readonly id: number
  readonly label: string
  readonly location: string
  readonly isSource: boolean
  readonly sinkTag?: string
  readonly sinkProp?: string
  readonly sinkExpr?: string
  readonly isRawDb?: boolean
}
export interface TaintGraph {
  readonly nodes: TaintNode[]
  readonly preds: Map<number, Set<number>>
  readonly addNode: (label: string, location: string, isSource: boolean, extra?: Partial<TaintNode>) => number
  readonly addEdge: (from: number, to: number) => void
}
export interface HelperFlow {
  readonly returnsSource: boolean
  readonly passthroughParams: ReadonlySet<number>
  readonly sourceLabel?: string
  readonly location: string
}

const SECRET_FIELD_RE = /^(?:password|passwordHash|hashedPassword|secret|clientSecret|apiKey|accessToken|refreshToken|token|sessionToken|ssn|privateKey|creditCard|cvv|salt)$/i
const SECRET_ENV_RE = /(?:SECRET|KEY|TOKEN|PASSWORD|PRIVATE|CREDENTIAL|DATABASE_URL|API_KEY)/i
export const USE_CLIENT_RE = /["']use client["']/

export { lineOf as lineAt }
export const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
export const hasDirective = (ts: TsModule, stmts: readonly tsModule.Statement[], dir: string): boolean => {
  for (const s of stmts) {
    if (ts.isExpressionStatement(s) && ts.isStringLiteral(s.expression)) {
      if (s.expression.text === dir) return true
    } else break
  }
  return false
}
const unwrap = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur = unwrapExpr(ts, expr)
  while (ts.isAwaitExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return cur
}
const canonicalVar = (raw: string): string => {
  const leaf =
    raw
      .split(".")
      .pop()
      ?.replaceAll(/[^a-zA-Z0-9_]/g, "") ?? "x"
  if (/org|tenant|workspace|account/i.test(leaf)) return "sym_orgId"
  if (/user|owner|member/i.test(leaf)) return "sym_userId"
  return /invoice|item|record|doc|post|order|id$/i.test(leaf) ? "sym_id" : `sym_${leaf || "v"}`
}
export const extractTagPattern = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): SymbolicTagPattern => {
  const parts: ({ kind: "lit"; value: string } | { kind: "var"; name: string })[] = []
  const pushLit = (v: string): void => {
    if (!v) return
    const prev = parts[parts.length - 1]
    if (prev?.kind === "lit") parts[parts.length - 1] = { kind: "lit", value: prev.value + v }
    else parts.push({ kind: "lit", value: v })
  }
  const walk = (e: TsExpression): void => {
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) pushLit(e.text)
    else if (ts.isTemplateExpression(e)) {
      pushLit(e.head.text)
      for (const sp of e.templateSpans) {
        parts.push({ kind: "var", name: canonicalVar(sp.expression.getText(sf)) })
        pushLit(sp.literal.text)
      }
    } else if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.PlusToken) {
      walk(e.left)
      walk(e.right)
    } else if (ts.isParenthesizedExpression(e)) walk(e.expression)
    else parts.push({ kind: "var", name: canonicalVar(e.getText(sf)) })
  }
  walk(expr)
  return { raw: expr.getText(sf), parts }
}
const tagToSmt = (p: SymbolicTagPattern): string => {
  const items = p.parts.map((pt) => (pt.kind === "lit" ? `"${pt.value.replaceAll('"', '""')}"` : pt.name))
  return items.length === 0 ? '""' : items.length === 1 ? items[0]! : `(str.++ ${items.join(" ")})`
}
export const patternsEq = (a: SymbolicTagPattern, b: SymbolicTagPattern): boolean =>
  a.parts.length === b.parts.length &&
  a.parts.every(
    (p, i) => p.kind === b.parts[i]!.kind && (p.kind === "lit" ? p.value === (b.parts[i] as { value: string }).value : p.name === (b.parts[i] as { name: string }).name)
  )
export const buildCacheSmt = (readTag: SymbolicTagPattern, invTags: readonly SymbolicTagPattern[]): string => {
  const vars = new Set<string>()
  for (const t of [readTag, ...invTags]) for (const p of t.parts) if (p.kind === "var") vars.add(p.name)
  const decls = [...vars].map((v) => `(declare-const ${v} String)\n(assert (> (str.len ${v}) 0))`)
  const clauses = invTags.map((inv) => `(not (= ${tagToSmt(readTag)} ${tagToSmt(inv)}))`)
  return ["(set-logic QF_SLIA)", ...decls, `(assert ${clauses.length === 1 ? clauses[0]! : `(and ${clauses.join(" ")})`})`, "(check-sat)", "(get-model)"].join("\n")
}
export const fmtSliaWitness = (model: string | undefined, readRaw: string, invRaw: readonly string[]): string => {
  const bindings: string[] = []
  for (const [name, { value }] of readSmtModel(model) ?? []) {
    const text = name.startsWith("sym_") ? smtString(value) : undefined
    if (text !== undefined) bindings.push(`${name}=${JSON.stringify(text)}`)
  }
  return bindings.length > 0
    ? `Z3 QF_SLIA counterexample: with ${bindings.join(", ")}, invalidated tags [${invRaw.join(", ")}] do not match ${readRaw}.`
    : `Z3 QF_SLIA tag mismatch: invalidated tags [${invRaw.join(", ")}] do not cover ${readRaw}.`
}

const makeTaintGraph = (): TaintGraph => {
  const nodes: TaintNode[] = [],
    preds = new Map<number, Set<number>>()
  return {
    nodes,
    preds,
    addNode: (label, location, isSource, extra = {}) => {
      const id = nodes.length
      nodes.push({ id, label, location, isSource, ...extra })
      preds.set(id, new Set())
      return id
    },
    addEdge: (from, to) => {
      if (from !== to) preds.get(to)?.add(from)
    },
  }
}
const isRawUserQuery = (text: string): { readonly isDbUser: boolean; readonly leaksSecret: boolean } => {
  const isPrisma = /\bprisma\.users?\.(?:findFirst|findUnique|findMany)\s*\(/.test(text)
  const isDb = /\bdb\.select\(\)\.from\(users?\)/.test(text)
  if (!isPrisma && !isDb) return { isDbUser: false, leaksSecret: false }
  if (isDb) return { isDbUser: true, leaksSecret: true }
  const sel = /\bselect\s*:\s*\{([^}]*)\}/.exec(text)
  return sel ? { isDbUser: true, leaksSecret: sel[1]!.split(",").some((p) => SECRET_FIELD_RE.test(p.split(":")[0]?.trim() ?? "")) } : { isDbUser: true, leaksSecret: true }
}
export const collectServerHelpers = async (ts: TsModule, sources: readonly RscSource[], astCache: SharedAstCache | undefined): Promise<Map<string, HelperFlow>> => {
  const map = new Map<string, HelperFlow>()
  const analyzeFn = (name: string, params: readonly tsModule.ParameterDeclaration[], body: TsNode, sf: TsSourceFile, path: string): void => {
    const pNames = params.map((p) => (ts.isIdentifier(p.name) ? p.name.text : ""))
    const pass = new Set<number>()
    let returnsSource = false,
      sourceLabel: string | undefined
    const checkRet = (e: TsExpression): void => {
      const u = unwrap(ts, e)
      const q = isRawUserQuery(u.getText(sf))
      if (q.leaksSecret) {
        returnsSource = true
        sourceLabel = `raw DB query in '${name}()'`
      } else if (ts.isIdentifier(u)) {
        const idx = pNames.indexOf(u.text)
        if (idx >= 0) pass.add(idx)
      } else if (ts.isPropertyAccessExpression(u) && SECRET_FIELD_RE.test(u.name.text)) {
        returnsSource = true
        sourceLabel = `secret field '${u.getText(sf)}' in '${name}()'`
      } else if (ts.isObjectLiteralExpression(u)) {
        for (const prop of u.properties) {
          if (ts.isSpreadAssignment(prop)) checkRet(prop.expression)
          else if (ts.isPropertyAssignment(prop)) {
            if (SECRET_FIELD_RE.test(prop.name.getText(sf))) {
              returnsSource = true
              sourceLabel = `secret property '${prop.name.getText(sf)}' in '${name}()'`
            } else checkRet(prop.initializer)
          } else if (ts.isShorthandPropertyAssignment(prop) && SECRET_FIELD_RE.test(prop.name.text)) {
            returnsSource = true
            sourceLabel = `secret property '${prop.name.text}' in '${name}()'`
          }
        }
      }
    }
    if (ts.isBlock(body)) {
      const v = (n: TsNode): void => {
        if (ts.isReturnStatement(n) && n.expression) checkRet(n.expression)
        else ts.forEachChild(n, v)
      }
      v(body)
    } else checkRet(body as TsExpression)
    if (returnsSource || pass.size > 0) map.set(name, { returnsSource, passthroughParams: pass, ...(sourceLabel ? { sourceLabel } : {}), location: `${path}:${lineOf(sf, body)}` })
  }
  for (const src of sources) {
    if (USE_CLIENT_RE.test(src.code) || !/(?:prisma\.|db\.select|password|secret|token|apiKey|return\s+)/i.test(src.code)) continue
    const sf = src.sourceFile ?? (await getCachedAst(ts, astCache, src.path, src.code))
    if (hasDirective(ts, sf.statements, "use client")) continue
    for (const stmt of sf.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) analyzeFn(stmt.name.text, stmt.parameters, stmt.body, sf, src.path)
      else if (ts.isVariableStatement(stmt))
        stmt.declarationList.declarations.forEach((d) => {
          if (ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)))
            analyzeFn(d.name.text, d.initializer.parameters, d.initializer.body, sf, src.path)
        })
    }
  }
  return map
}

export const buildFlightTaintGraph = (ts: TsModule, src: RscSource, sf: TsSourceFile, clientComponents: ReadonlySet<string>, helpers: ReadonlyMap<string, HelperFlow>) => {
  const graph = makeTaintGraph(),
    varNodes = new Map<string, number>(),
    sinks: number[] = []
  const evalExpr = (rawExpr: TsExpression): readonly number[] => {
    const e = unwrap(ts, rawExpr),
      loc = `${src.path}:${lineOf(sf, e)}`,
      text = e.getText(sf)
    if (ts.isIdentifier(e)) return varNodes.has(e.text) ? [varNodes.get(e.text)!] : []
    if (ts.isCallExpression(e)) {
      const q = isRawUserQuery(text)
      if (q.isDbUser) return [graph.addNode(`${q.leaksSecret ? "raw" : "projected"} DB query '${e.expression.getText(sf)}'`, loc, q.leaksSecret, { isRawDb: true })]
      const callee = ts.isIdentifier(e.expression) ? e.expression.text : undefined
      const hf = callee ? helpers.get(callee) : undefined
      if (!hf) return []
      const out: number[] = hf.returnsSource ? [graph.addNode(hf.sourceLabel ?? `helper '${callee}()'`, hf.location, true)] : []
      hf.passthroughParams.forEach((idx) => {
        if (e.arguments[idx]) out.push(...evalExpr(e.arguments[idx]!))
      })
      return out
    }
    if (ts.isPropertyAccessExpression(e)) {
      const prop = e.name.text
      if (e.expression.getText(sf) === "process.env" && !prop.startsWith("NEXT_PUBLIC_") && SECRET_ENV_RE.test(prop))
        return [graph.addNode(`server env 'process.env.${prop}'`, loc, true)]
      const base = evalExpr(e.expression)
      if (SECRET_FIELD_RE.test(prop)) {
        const n = graph.addNode(`secret field '${text}'`, loc, base.length === 0)
        base.forEach((b) => graph.addEdge(b, n))
        return [n]
      }
      return base.some((id) => graph.nodes[id]?.isRawDb) ? [] : base
    }
    if (ts.isObjectLiteralExpression(e)) {
      const collected: number[] = []
      for (const prop of e.properties) {
        if (ts.isSpreadAssignment(prop)) collected.push(...evalExpr(prop.expression))
        else if (ts.isPropertyAssignment(prop) || ts.isShorthandPropertyAssignment(prop)) {
          const k = prop.name.getText(sf)
          const vals = ts.isPropertyAssignment(prop) ? evalExpr(prop.initializer) : varNodes.has(k) ? [varNodes.get(k)!] : []
          if (SECRET_FIELD_RE.test(k)) {
            const n = graph.addNode(`secret property '${k}'`, loc, vals.length === 0)
            vals.forEach((v) => graph.addEdge(v, n))
            collected.push(n)
          } else collected.push(...vals)
        }
      }
      return collected
    }
    if (ts.isConditionalExpression(e)) return [...evalExpr(e.whenTrue), ...evalExpr(e.whenFalse)]
    return ts.isArrayLiteralExpression(e) ? e.elements.flatMap((el) => evalExpr(el)) : []
  }
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) {
      const srcs = evalExpr(n.initializer)
      if (srcs.length > 0) {
        const vn = graph.addNode(`variable '${n.name.text}'`, `${src.path}:${lineOf(sf, n)}`, false, {
          isRawDb: srcs.some((id) => graph.nodes[id]?.isRawDb) || isRawUserQuery(n.initializer.getText(sf)).isDbUser,
        })
        srcs.forEach((id) => graph.addEdge(id, vn))
        varNodes.set(n.name.text, vn)
      }
    }
    if ((ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) && clientComponents.has(n.tagName.getText(sf))) {
      const tag = n.tagName.getText(sf)
      for (const attr of n.attributes.properties) {
        const loc = `${src.path}:${lineOf(sf, attr)}`
        if (ts.isJsxSpreadAttribute(attr)) {
          const sink = graph.addNode(`spread props of <${tag}>`, loc, false, { sinkTag: tag, sinkProp: "...props", sinkExpr: attr.expression.getText(sf) })
          evalExpr(attr.expression).forEach((id) => graph.addEdge(id, sink))
          sinks.push(sink)
        } else if (ts.isJsxAttribute(attr) && attr.initializer && ts.isJsxExpression(attr.initializer) && attr.initializer.expression) {
          const propName = attr.name.getText(sf),
            expr = attr.initializer.expression,
            srcs = evalExpr(expr)
          const sink = graph.addNode(`prop '${propName}' of <${tag}>`, loc, false, { sinkTag: tag, sinkProp: propName, sinkExpr: expr.getText(sf) })
          if (SECRET_FIELD_RE.test(propName) && srcs.length === 0) graph.addEdge(graph.addNode(`secret prop '${propName}'`, loc, true), sink)
          else srcs.forEach((id) => graph.addEdge(id, sink))
          sinks.push(sink)
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return { graph, sinks }
}

export const buildTaintSmt = (graph: TaintGraph, sinkId: number): { readonly smt2: string; readonly hasSource: boolean } => {
  const visited = new Set<number>([sinkId]),
    queue = [sinkId]
  while (queue.length > 0)
    for (const p of graph.preds.get(queue.shift()!) ?? [])
      if (!visited.has(p)) {
        visited.add(p)
        queue.push(p)
      }
  const sliceIds = [...visited].sort((a, b) => a - b)
  const sources = sliceIds.filter((id) => graph.nodes[id]?.isSource)
  const lines = ["(set-logic QF_LIA)"]
  sliceIds.forEach((id) => {
    lines.push(`(declare-const t_${id} Bool)`)
    if (sources.length > 0) lines.push(`(declare-const d_${id} Int)`)
  })
  if (sources.length === 0) {
    lines.push("(declare-const secret_input Bool)", "(assert (not secret_input))")
    const roots = new Set(sliceIds.filter((id) => (graph.preds.get(id)?.size ?? 0) === 0))
    roots.forEach((id) => lines.push(`(assert (= t_${id} secret_input))`))
    sliceIds
      .filter((id) => !roots.has(id))
      .forEach((id) => {
        const ps = [...(graph.preds.get(id) ?? [])].filter((p) => visited.has(p))
        lines.push(`(assert (= t_${id} ${ps.length === 1 ? `t_${ps[0]}` : `(or ${ps.map((p) => `t_${p}`).join(" ")})`}))`)
      })
  } else {
    for (const id of sliceIds) {
      if (graph.nodes[id]!.isSource) {
        lines.push(`(assert (= t_${id} true))`, `(assert (= d_${id} 0))`)
        continue
      }
      const ps = [...(graph.preds.get(id) ?? [])].filter((p) => visited.has(p))
      if (ps.length === 0) lines.push(`(assert (not t_${id}))`)
      else {
        lines.push(`(assert (= t_${id} ${ps.length === 1 ? `t_${ps[0]}` : `(or ${ps.map((p) => `t_${p}`).join(" ")})`}))`)
        const steps = ps.map((p) => `(and t_${p} (= d_${id} (+ d_${p} 1)))`)
        lines.push(`(assert (=> t_${id} ${steps.length === 1 ? steps[0] : `(or ${steps.join(" ")})`}))`)
      }
    }
  }
  lines.push(`(assert t_${sinkId})`, "(check-sat)", "(get-model)")
  return { smt2: lines.join("\n"), hasSource: sources.length > 0 }
}

export const reconstructTaintPath = (graph: TaintGraph, sinkId: number, model: string | undefined): string => {
  const tainted = new Set<number>(),
    dist = new Map<number, number>()
  for (const [name, { value }] of readSmtModel(model) ?? []) {
    const id = Number(name.slice(2))
    const distance = name.startsWith("d_") ? smtInteger(value) : undefined
    if (name.startsWith("t_") && smtBoolean(value) === true) tainted.add(id)
    if (distance !== undefined) dist.set(id, Number(distance))
  }
  const path = [sinkId],
    seen = new Set<number>([sinkId])
  for (let cur = sinkId; path.length < 16 && !graph.nodes[cur]?.isSource;) {
    const ps = [...(graph.preds.get(cur) ?? [])].filter((p) => !seen.has(p) && (tainted.size === 0 || tainted.has(p)))
    if (ps.length === 0) break
    ps.sort((a, b) => (dist.get(a) ?? 999) - (dist.get(b) ?? 999))
    cur = ps[0]!
    seen.add(cur)
    path.push(cur)
  }
  const sink = graph.nodes[sinkId]!
  return `Server secret reaches <${sink.sinkTag ?? "ClientComponent"} ${sink.sinkProp ?? "prop"}={${(sink.sinkExpr ?? "...").slice(0, 40)}}>: ${path
    .reverse()
    .map((id) => `${graph.nodes[id]!.label} (${graph.nodes[id]!.location})`)
    .join(" -> ")}.`
}
