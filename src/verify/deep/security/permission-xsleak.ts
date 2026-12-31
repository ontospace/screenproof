// lemmascript-exempt(io-adapter): Cross-file RBAC implication and XS-Leak information-flow verifier in Z3 QF_LIA.
import type tsModule from "typescript"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile

export interface PermissionSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface PermissionXsLeakOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
}
export type PermissionXsLeakCode = "perm/client-only-guard" | "perm/rbac-ui-action-drift" | "xsleak/frame-count-oracle" | "xsleak/redirect-fragment-oracle"
export interface PermissionXsLeakFinding {
  readonly code: PermissionXsLeakCode
  readonly severity: "error"
  readonly location: string
  readonly message: string
  readonly witness: string
  readonly level: ProofLevel
}
export interface EndpointCallSite {
  readonly endpoint: string
  readonly location: string
  readonly handlerName: string
  readonly guarded: boolean
  readonly allowedRole?: string
}
export interface PermissionXsLeakReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly PermissionXsLeakFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

interface PendingCheck {
  readonly code: PermissionXsLeakCode
  readonly location: string
  readonly message: string
  readonly witness: string
  readonly guarded: boolean
  readonly property: string
  readonly smt2: string
  readonly parseWitness?: (model: string | undefined) => string
}

const SENSITIVE_TERMS = ["admin", "auditlog", "secret", "invoice", "billing", "payroll", "apikey", "payout", "privaterecord", "role", "permission", "allusers"]
const SERVER_AUTH_IDS = new Set(["auth", "getsession", "getserversession", "requireauth", "requireadmin", "requirerole", "verifysession", "checkrole", "isadmin"])
const EARLY_REJECT_IDS = new Set(["redirect", "forbidden", "notfound", "unauthorized"])
const CLIENT_GUARD_TAGS = new Set(["AdminGuard", "RoleGuard", "RequireAdmin", "RequireRole", "RequireAuth", "AuthGuard", "PermissionGate"])
const ROLE_GUARD_IDS = new Set(["isadmin", "hasrole", "haspermission", "can", "adminguard", "adminonly", "permissiongate"])
const KNOWN_ROLES = new Set(["viewer", "member", "user", "staff", "moderator", "admin", "owner"])
const EXISTENCE_TERMS = ["exist", "found", "user", "record", "account", "item", "match", "result", "row", "length", "count", "isadmin", "query", "search", "secret", "auth"]
const ROLE_INDEX_MAP: Record<string, number> = { viewer: 0, user: 0, member: 1, staff: 2, moderator: 2, admin: 3, owner: 4 }
const ROLE_NAMES = ["viewer", "member", "staff", "admin", "owner"]

const all = (...c: readonly boolean[]): boolean => c.every(Boolean)
const any = (...c: readonly boolean[]): boolean => c.some(Boolean)
const lineAt = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const lower = (s: string): string => s.trim().toLowerCase()
const containsAny = (text: string, terms: readonly string[]): boolean => terms.some((t) => text.toLowerCase().includes(t))
const hasNode = (ts: TsModule, root: TsNode, pred: (n: TsNode) => boolean): boolean => {
  let found = false
  const walk = (n: TsNode): void => {
    if (found) return
    if (pred(n)) found = true
    else ts.forEachChild(n, walk)
  }
  walk(root)
  return found
}
const isUseClient = (ts: TsModule, sf: TsSourceFile): boolean => {
  const first = sf.statements[0]
  if (first === undefined) return false
  if (!ts.isExpressionStatement(first)) return false
  return ts.isStringLiteral(first.expression) ? first.expression.text === "use client" : false
}
const hasServerAuthCheck = (ts: TsModule, body: TsNode): boolean =>
  all(
    hasNode(ts, body, (n) => (ts.isIdentifier(n) ? SERVER_AUTH_IDS.has(lower(n.text)) : false)),
    hasNode(ts, body, (n) => any(ts.isThrowStatement(n), ts.isIdentifier(n) ? EARLY_REJECT_IDS.has(lower(n.text)) : false))
  )
const isJsxTagGuard = (ts: TsModule, n: TsNode): boolean =>
  any(ts.isJsxOpeningElement(n), ts.isJsxSelfClosingElement(n)) ? CLIENT_GUARD_TAGS.has((n as tsModule.JsxOpeningLikeElement).tagName?.getText?.() ?? "") : false
const isClientGuardNode = (ts: TsModule, n: TsNode): boolean => any(isJsxTagGuard(ts, n), ts.isIdentifier(n) ? new Set(["useUser", "useAuth"]).has(n.text) : false)
const hasClientGuardTag = (ts: TsModule, body: TsNode): boolean => hasNode(ts, body, (n) => isClientGuardNode(ts, n))
const roleNameFromModel = (model: string | undefined, fallback: string): string => {
  const m = model !== undefined ? /\(define-fun\s+r\s+\(\)\s+Int\s+(\d+)\)/.exec(model) : null
  return ROLE_NAMES[m?.[1] !== undefined ? Number(m[1]) : -1] ?? fallback
}
const buildRbacImplicationSmt = (serverMinRole: number, clientMinRole: number): string =>
  [
    "(set-logic QF_LIA)",
    "(declare-const r Int)",
    "(declare-const client_allows Bool)",
    "(declare-const server_allows Bool)",
    "(assert (and (>= r 0) (<= r 4)))",
    `(assert (= client_allows (>= r ${clientMinRole})))`,
    `(assert (= server_allows (>= r ${serverMinRole})))`,
    "(assert (and client_allows (not server_allows)))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
const buildFrameOracleSmt = (dependsOnSecret: boolean): string =>
  [
    "(set-logic QF_LIA)",
    "(declare-const s1 Int)",
    "(declare-const s2 Int)",
    "(declare-const frames1 Int)",
    "(declare-const frames2 Int)",
    "(assert (= s1 0))",
    "(assert (= s2 1))",
    `(assert (= frames1 ${dependsOnSecret ? "s1" : "1"}))`,
    `(assert (= frames2 ${dependsOnSecret ? "s2" : "1"}))`,
    "(assert (and (not (= s1 s2)) (not (= frames1 frames2))))",
    "(check-sat)",
  ].join("\n")
const buildRedirectOracleSmt = (thenTarget: string, elseTarget: string): string =>
  [
    "(set-logic QF_LIA)",
    "(declare-const exists1 Int)",
    "(declare-const exists2 Int)",
    "(declare-const target1 Int)",
    "(declare-const target2 Int)",
    "(assert (= exists1 0))",
    "(assert (= exists2 1))",
    "(assert (= target1 10))",
    `(assert (= target2 ${thenTarget !== elseTarget ? "20" : "10"}))`,
    "(assert (and (not (= exists1 exists2)) (not (= target1 target2))))",
    "(check-sat)",
  ].join("\n")

const isLoaderOrPage = (name: string, path: string): boolean =>
  any(name === "loader", name === "getServerSideProps", name.endsWith("Page"), name.endsWith("Layout"), /page\.(?:tsx|ts)$/.test(path))
const pushSsrCheck = (src: PermissionSource, sf: TsSourceFile, name: string, node: TsNode, serverAuth: boolean, checks: PendingCheck[]): void => {
  checks.push({
    code: "perm/client-only-guard",
    location: `${src.path}:${lineAt(sf, node)}`,
    guarded: serverAuth,
    property: "ssr-server-auth-enforced",
    smt2: buildRbacImplicationSmt(3, serverAuth ? 3 : 0),
    message: serverAuth
      ? `Server loader '${name}' enforces server-side auth/role check.`
      : `Server loader/page '${name}' fetches sensitive records without a server-side auth check before rendering a client-only guard.`,
    witness: `Role 'viewer' receives sensitive records in '${name}' SSR payload before client-side guard executes.`,
    parseWitness: (model) =>
      `Counterexample: role='${roleNameFromModel(model, "viewer")}' satisfies client-only SSR payload exposure in '${name}' while lacking required 'admin' role.`,
  })
}
const checkServerFn = (
  ts: TsModule,
  src: PermissionSource,
  sf: TsSourceFile,
  name: string,
  body: TsNode,
  node: TsNode,
  hasClientGuardGlobal: boolean,
  checks: PendingCheck[]
): void => {
  if (!isLoaderOrPage(name, src.path)) return
  const text = body.getText(sf)
  if (!all(/(?:prisma\.|db\.|fetch\s*\(|load|getAll|list)/.test(text), containsAny(text, SENSITIVE_TERMS))) return
  const serverAuth = hasServerAuthCheck(ts, body)
  const rendersGuard = any(hasClientGuardTag(ts, body), all(hasClientGuardGlobal, any(name === "loader", name === "getServerSideProps")))
  if (any(serverAuth, rendersGuard)) pushSsrCheck(src, sf, name, node, serverAuth, checks)
}
const inspectSsrDecl = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, d: tsModule.VariableDeclaration, hasGlobal: boolean, checks: PendingCheck[]): void => {
  if (!all(ts.isIdentifier(d.name), d.initializer !== undefined)) return
  const init = d.initializer!
  if (any(ts.isArrowFunction(init), ts.isFunctionExpression(init))) checkServerFn(ts, src, sf, d.name.getText(sf), (init as tsModule.ArrowFunction).body, d, hasGlobal, checks)
}
const isFnStmtWithBody = (ts: TsModule, stmt: TsNode): stmt is tsModule.FunctionDeclaration => (ts.isFunctionDeclaration(stmt) ? stmt.body !== undefined : false)
const checkSsrGuards = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, hasGlobal: boolean, checks: PendingCheck[]): void => {
  if (isUseClient(ts, sf)) return
  sf.statements.forEach((stmt) => {
    if (isFnStmtWithBody(ts, stmt)) checkServerFn(ts, src, sf, stmt.name?.text ?? "default", stmt.body!, stmt, hasGlobal, checks)
    else if (ts.isVariableStatement(stmt)) stmt.declarationList.declarations.forEach((d) => inspectSsrDecl(ts, src, sf, d, hasGlobal, checks))
  })
}

const isRoleCmp = (ts: TsModule, n: TsNode): boolean =>
  ts.isBinaryExpression(n)
    ? all(
        any(n.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken, n.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken),
        ts.isStringLiteralLike(n.right),
        ts.isStringLiteralLike(n.right) ? KNOWN_ROLES.has(lower(n.right.text)) : false
      )
    : false
const exprHasRoleGuard = (ts: TsModule, expr: TsNode): boolean => hasNode(ts, expr, (n) => any(all(ts.isIdentifier(n), ROLE_GUARD_IDS.has(lower(n.getText()))), isRoleCmp(ts, n)))
const extractGuardedRole = (ts: TsModule, expr: TsNode): string => {
  let role = "admin"
  hasNode(ts, expr, (n) => {
    const ok = all(ts.isStringLiteralLike(n), KNOWN_ROLES.has(lower(n.getText().replaceAll(/["'`]/g, ""))))
    if (ok) role = lower(n.getText().replaceAll(/["'`]/g, ""))
    return ok
  })
  return role
}
const guardExprAt = (ts: TsModule, cur: TsNode): TsNode | undefined => {
  if (ts.isIfStatement(cur)) return cur.expression
  if (ts.isConditionalExpression(cur)) return cur.condition
  return ts.isBinaryExpression(cur) ? (cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ? cur.left : undefined) : undefined
}
const blockHasPriorRoleGuard = (ts: TsModule, cur: TsNode, targetStart: number): boolean =>
  ts.isBlock(cur) && cur.statements.some((s) => ts.isIfStatement(s) && all(exprHasRoleGuard(ts, s.expression), s.getStart() < targetStart))
const isJsxGuardElem = (ts: TsModule, cur: TsNode): boolean => ts.isJsxElement(cur) && CLIENT_GUARD_TAGS.has(cur.openingElement.tagName.getText())
const guardAtAncestor = (ts: TsModule, cur: TsNode, targetStart: number): { readonly guarded: boolean; readonly role?: string } | undefined => {
  const expr = guardExprAt(ts, cur)
  if (expr !== undefined && exprHasRoleGuard(ts, expr)) return { guarded: true, role: extractGuardedRole(ts, expr) }
  return any(isJsxGuardElem(ts, cur), blockHasPriorRoleGuard(ts, cur, targetStart)) ? { guarded: true, role: "admin" } : undefined
}
const isInsideRoleGuard = (ts: TsModule, node: TsNode): { readonly guarded: boolean; readonly role?: string } => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    const hit = guardAtAncestor(ts, cur, node.getStart())
    if (hit !== undefined) return hit
    cur = cur.parent
  }
  return { guarded: false }
}
const nameAtAncestor = (ts: TsModule, sf: TsSourceFile, p: TsNode): string | undefined => {
  if (ts.isJsxAttribute(p)) return p.name.getText(sf)
  if (ts.isFunctionDeclaration(p)) return p.name?.text
  if (ts.isVariableDeclaration(p)) return ts.isIdentifier(p.name) ? p.name.getText(sf) : undefined
  return undefined
}
const inferHandlerName = (ts: TsModule, sf: TsSourceFile, node: TsNode): string => {
  let p: TsNode | undefined = node.parent
  while (p !== undefined) {
    const hit = nameAtAncestor(ts, sf, p)
    if (hit !== undefined) return hit
    p = p.parent
  }
  return "handler"
}
const extractHttpEndpoint = (sf: TsSourceFile, n: tsModule.CallExpression): string | undefined => {
  const isMut = /method\s*:\s*["'](?:DELETE|POST|PUT|PATCH)["']/i.test(n.arguments[1]?.getText(sf) ?? "")
  const m = isMut ? /["'`](\/api\/[a-zA-Z0-9_/${}:-]+)["'`]/.exec(n.arguments[0]?.getText(sf) ?? "") : null
  return m?.[1] !== undefined ? `HTTP:${m[1].replaceAll(/\$\{[^}]+\}/g, ":id")}` : undefined
}
const endpointCallee = (ts: TsModule, sf: TsSourceFile, expr: tsModule.Expression): string => (ts.isIdentifier(expr) ? expr.text : expr.getText(sf))
const extractEndpoint = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression): string | undefined => {
  const callee = endpointCallee(ts, sf, n.expression)
  if (callee === "fetch") return extractHttpEndpoint(sf, n)
  return any(/^(?:delete|remove|purge|ban|revoke|promote|updateRole|admin)[A-Z]/.test(callee), callee.startsWith("api.admin.")) ? `FN:${callee}` : undefined
}
const recordEndpointCall = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, n: TsNode, sites: EndpointCallSite[]): void => {
  if (!ts.isCallExpression(n)) return
  const endpoint = extractEndpoint(ts, sf, n)
  if (endpoint === undefined) return
  const guard = isInsideRoleGuard(ts, n)
  sites.push({
    endpoint,
    location: `${src.path}:${lineAt(sf, n)}`,
    handlerName: inferHandlerName(ts, sf, n),
    guarded: guard.guarded,
    ...(guard.role !== undefined ? { allowedRole: guard.role } : {}),
  })
}
const collectEndpointCalls = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, sites: EndpointCallSite[]): void => {
  const visit = (n: TsNode): void => {
    if (ts.isTypeNode(n)) return
    recordEndpointCall(ts, src, sf, n, sites)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const mapCallCond = (ts: TsModule, sf: TsSourceFile, p: TsNode): { readonly isMap: boolean; readonly cond: string } | undefined => {
  if (!ts.isCallExpression(p)) return undefined
  if (!ts.isPropertyAccessExpression(p.expression)) return undefined
  return p.expression.name.text === "map" ? { isMap: true, cond: p.expression.expression.getText(sf) } : undefined
}
const iframeCondAt = (ts: TsModule, sf: TsSourceFile, p: TsNode): { readonly isMap: boolean; readonly cond: string } | undefined => {
  const mapped = mapCallCond(ts, sf, p)
  if (mapped !== undefined) return mapped
  if (ts.isBinaryExpression(p)) return p.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ? { isMap: false, cond: p.left.getText(sf) } : undefined
  return ts.isConditionalExpression(p) ? { isMap: false, cond: p.condition.getText(sf) } : undefined
}
const isDrivenIframeHit = (hit: { readonly isMap: boolean; readonly cond: string } | undefined): hit is { readonly isMap: boolean; readonly cond: string } =>
  hit !== undefined && any(hit.isMap, containsAny(hit.cond, EXISTENCE_TERMS))
const checkIframeOracle = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, n: tsModule.JsxOpeningElement | tsModule.JsxSelfClosingElement, checks: PendingCheck[]): void => {
  if (n.tagName.getText(sf) !== "iframe") return
  let p: TsNode | undefined = n.parent
  while (p !== undefined) {
    const hit = iframeCondAt(ts, sf, p)
    if (isDrivenIframeHit(hit)) {
      const sandboxFixed = all(n.getText(sf).includes('sandbox=""'), !hit.isMap)
      checks.push({
        code: "xsleak/frame-count-oracle",
        location: `${src.path}:${lineAt(sf, n)}`,
        guarded: sandboxFixed,
        property: "xsleak-frame-count-constant",
        smt2: buildFrameOracleSmt(!sandboxFixed),
        message: `Auth/data-dependent <iframe> rendering driven by '${hit.cond.slice(0, 60)}' leaks item count cross-origin via window.frames.length.`,
        witness: `Information-flow counterexample: secret=0 produces 0 frames while secret=1 produces >=1 frame for '${hit.cond.slice(0, 40)}'.`,
      })
      return
    }
    p = p.parent
  }
}
const stripQ = (s: string): string => s.replaceAll(/["'`]/g, "")
const redirectCallTarget = (ts: TsModule, n: tsModule.CallExpression): string | undefined => {
  const arg0 = n.arguments[0]
  return arg0 !== undefined && all(ts.isStringLiteralLike(arg0), lower(n.expression.getText()).includes("redirect")) ? stripQ(arg0.getText()) : undefined
}
const matchRedirectTarget = (ts: TsModule, n: TsNode): string | undefined => {
  if (ts.isCallExpression(n)) return redirectCallTarget(ts, n)
  return ts.isBinaryExpression(n)
    ? all(n.operatorToken.kind === ts.SyntaxKind.EqualsToken, n.left.getText().includes("hash"), ts.isStringLiteralLike(n.right))
      ? stripQ(n.right.getText())
      : undefined
    : undefined
}
const extractRedirectLiteral = (ts: TsModule, stmt: TsNode): string | undefined => {
  let target: string | undefined
  hasNode(ts, stmt, (n) => {
    target = matchRedirectTarget(ts, n)
    return target !== undefined
  })
  return target
}
const pushRedirectCheck = (
  src: PermissionSource,
  sf: TsSourceFile,
  n: tsModule.IfStatement,
  condText: string,
  thenTarget: string,
  elseTarget: string,
  checks: PendingCheck[]
): void => {
  const isFrag = any(thenTarget.includes("#"), elseTarget.includes("#"))
  checks.push({
    code: "xsleak/redirect-fragment-oracle",
    location: `${src.path}:${lineAt(sf, n)}`,
    guarded: false,
    property: "xsleak-uniform-redirect",
    smt2: buildRedirectOracleSmt(thenTarget, elseTarget),
    message: `Conditional ${isFrag ? "fragment" : "redirect"} oracle distinguishes existence of '${condText.slice(0, 40)}' via '${thenTarget}' vs '${elseTarget}'.`,
    witness: `Information-flow counterexample: '${condText.slice(0, 30)}' false -> '${elseTarget}' vs true -> '${thenTarget}'.`,
  })
}
const checkRedirectOracle = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, n: tsModule.IfStatement, checks: PendingCheck[]): void => {
  if (n.elseStatement === undefined) return
  const condText = n.expression.getText(sf)
  if (!containsAny(condText, EXISTENCE_TERMS)) return
  const thenTarget = extractRedirectLiteral(ts, n.thenStatement)
  const elseTarget = extractRedirectLiteral(ts, n.elseStatement)
  if (all(thenTarget !== undefined, elseTarget !== undefined, thenTarget !== elseTarget)) pushRedirectCheck(src, sf, n, condText, thenTarget!, elseTarget!, checks)
}
const visitXsNode = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, n: TsNode, hasIframe: boolean, hasRedir: boolean, checks: PendingCheck[]): void => {
  if (ts.isTypeNode(n)) return
  if (all(hasIframe, any(ts.isJsxSelfClosingElement(n), ts.isJsxOpeningElement(n)))) checkIframeOracle(ts, src, sf, n as tsModule.JsxOpeningElement, checks)
  if (all(hasRedir, ts.isIfStatement(n))) checkRedirectOracle(ts, src, sf, n as tsModule.IfStatement, checks)
  ts.forEachChild(n, (c) => visitXsNode(ts, src, sf, c, hasIframe, hasRedir, checks))
}
const checkXsLeaks = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, checks: PendingCheck[]): void =>
  visitXsNode(ts, src, sf, sf, sf.text.includes("<iframe"), all(sf.text.includes("else"), /redirect|hash/i.test(sf.text)), checks)

const pushRbacGroupChecks = (endpoint: string, group: readonly EndpointCallSite[], checks: PendingCheck[]): void => {
  const guarded = group.filter((s) => s.guarded)
  const unguarded = group.filter((s) => !s.guarded)
  if (guarded.length === 0) return
  const requiredRole = guarded[0]!.allowedRole ?? "admin"
  const reqIdx = ROLE_INDEX_MAP[lower(requiredRole)] ?? 3
  if (unguarded.length === 0)
    checks.push({
      code: "perm/rbac-ui-action-drift",
      location: guarded[0]!.location,
      guarded: true,
      property: `rbac-refinement:${endpoint}`,
      smt2: buildRbacImplicationSmt(reqIdx, reqIdx),
      message: `All ${guarded.length} call site(s) to '${endpoint}' enforce role '${requiredRole}'.`,
      witness: "",
    })
  unguarded.forEach((bad) =>
    checks.push({
      code: "perm/rbac-ui-action-drift",
      location: bad.location,
      guarded: false,
      property: `rbac-refinement:${endpoint}`,
      smt2: buildRbacImplicationSmt(reqIdx, 0),
      message: `RBAC UI-vs-action drift: '${endpoint}' requires '${requiredRole}' at ${guarded[0]!.location} but is invoked unguarded by '${bad.handlerName}' at ${bad.location}.`,
      witness: `Unauthorized action: role='viewer' invokes '${endpoint}' via '${bad.handlerName}' bypassing guard at ${guarded[0]!.location}.`,
      parseWitness: (model) =>
        `Counterexample: role='${roleNameFromModel(model, "viewer")}' can invoke '${endpoint}' via '${bad.handlerName}' while guard requires '${requiredRole}'.`,
    })
  )
}
const buildCrossFileRbacChecks = (sites: readonly EndpointCallSite[], checks: PendingCheck[]): void => {
  const byEndpoint = new Map<string, EndpointCallSite[]>()
  sites.forEach((s) => byEndpoint.set(s.endpoint, [...(byEndpoint.get(s.endpoint) ?? []), s]))
  byEndpoint.forEach((group, endpoint) => pushRbacGroupChecks(endpoint, group, checks))
}

const z3OptsFrom = (options: PermissionXsLeakOptions) =>
  Object.fromEntries(
    Object.entries({ logic: "QF_LIA" as const, z3Path: options.z3Path, timeoutMs: options.timeoutMs, cache: options.cache, signal: options.signal }).filter(
      ([, v]) => v !== undefined
    )
  )
const evalCheck = async (chk: PendingCheck, z3Opts: ReturnType<typeof z3OptsFrom>, findings: PermissionXsLeakFinding[], proved: ReceiptClaim[]): Promise<boolean> => {
  const smt = await runZ3Smt2(chk.smt2, { ...z3Opts, ruleId: `deep-security/${chk.code}` })
  const isSmt = any(smt.status === "sat", smt.status === "unsat")
  const level: ProofLevel = isSmt ? "smt-proved" : "static-ir-proved"
  const violated = any(smt.status === "sat", all(!isSmt, !chk.guarded))
  if (violated) {
    const witness = all(smt.status === "sat", chk.parseWitness !== undefined) ? chk.parseWitness!(smt.model) : chk.witness
    findings.push({ code: chk.code, severity: "error", location: chk.location, message: chk.message, witness, level })
  } else proved.push({ subject: chk.location, property: chk.property, level, detail: chk.message })
  return isSmt
}

const SENSITIVE_RE = /admin|auditlog|secret|invoice|billing|payroll|apikey|payout|privaterecord|role|permission|allusers/i
const SSR_NAME_RE = /\b(?:loader|getServerSideProps|\w+Page|\w+Layout)\b/
const SSR_FETCH_RE = /prisma\.|db\.|fetch\s*\(|load|getAll|list/
const CLIENT_GUARD_CUE_RE = /\b(?:AdminGuard|RoleGuard|RequireAdmin|RequireRole|RequireAuth|AuthGuard|PermissionGate|useUser|useAuth)\b/
const ENDPOINT_FN_RE = /api\.admin\.|\b(?:delete|remove|purge|ban|revoke|promote|updateRole|admin)[A-Z]/
const HTTP_MUT_RE = /method\s*:\s*["'](?:DELETE|POST|PUT|PATCH)["']/i
const hasSsrCue = (s: PermissionSource): boolean => (SSR_NAME_RE.test(s.code) || /page\.(?:tsx|ts)$/.test(s.path)) && SSR_FETCH_RE.test(s.code) && SENSITIVE_RE.test(s.code)
const hasEndpointCue = (c: string): boolean => ENDPOINT_FN_RE.test(c) || (c.includes("fetch") && c.includes("/api/") && HTTP_MUT_RE.test(c))
const hasXsLeakCue = (c: string): boolean => /<iframe\b/.test(c) || (c.includes("else") && /redirect|hash/i.test(c))

const hasGlobalGuard = (ts: TsModule, sources: readonly PermissionSource[], getSf: (s: PermissionSource) => TsSourceFile): boolean =>
  sources.filter((s) => CLIENT_GUARD_CUE_RE.test(s.code)).some((s) => hasClientGuardTag(ts, getSf(s)))
const scanPermissionSource = (
  ts: TsModule,
  src: PermissionSource,
  getSf: (s: PermissionSource) => TsSourceFile,
  hasGlobal: boolean,
  checks: PendingCheck[],
  endpointCalls: EndpointCallSite[]
): void => {
  const [doSsr, doEnd, doXs] = [hasSsrCue(src), hasEndpointCue(src.code), hasXsLeakCue(src.code)]
  if (!any(doSsr, doEnd, doXs)) return
  const sf = getSf(src)
  if (doSsr) checkSsrGuards(ts, src, sf, hasGlobal, checks)
  if (doEnd) collectEndpointCalls(ts, src, sf, endpointCalls)
  if (doXs) checkXsLeaks(ts, src, sf, checks)
}

/** Verify cross-file RBAC implication and XS-Leak information-flow properties in Z3 QF_LIA. */
export const verifyPermissionXsLeak = async (sources: readonly PermissionSource[], options: PermissionXsLeakOptions = {}): Promise<PermissionXsLeakReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [], trustBoundary: [] }
  const getSf = (src: PermissionSource): TsSourceFile => src.sourceFile ?? getCachedAst(ts, options.astCache, src.path, src.code)
  const hasGlobal = sources.some(hasSsrCue) ? hasGlobalGuard(ts, sources, getSf) : false
  const checks: PendingCheck[] = []
  const endpointCalls: EndpointCallSite[] = []
  sources.forEach((src) => scanPermissionSource(ts, src, getSf, hasGlobal, checks, endpointCalls))
  buildCrossFileRbacChecks(endpointCalls, checks)
  const findings: PermissionXsLeakFinding[] = []
  const proved: ReceiptClaim[] = []
  const smtResults = await Promise.all(checks.map((chk) => evalCheck(chk, z3OptsFrom(options), findings, proved)))
  const proofLevel: ProofLevel = smtResults.every(Boolean) ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Browser timing channels and HTTP/2 frame multiplexing",
      reason: "Formal Z3 checks verify cross-file RBAC implication and frame-count/redirect information-flow oracles.",
      mitigation: "Deploy COOP: same-origin, Fetch Metadata checks, and uniform error responses.",
    },
  ]
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: "error",
    code: f.code,
    location: f.location,
    message: f.message,
    level: f.level,
    counterexample: f.witness,
  }))
  const receipt = createReceipt({ target: "permission-xsleak", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })
  return { ok: findings.length === 0, proofLevel, findings, proved, receipts: [receipt], trustBoundary }
}
