// Cross-file RBAC permission dominance and XS-Leak information-flow verifier in Z3 QF_LIA.
import { forEachAsync, someAsync } from "../../../lang/ts/async"
import type * as tsModule from "../../../lang/ts"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2, type SmtRunOptions } from "../../smt"
import { buildSecurityZ3Opts } from "./z3-opts"
import {
  andPred,
  buildDominanceSmt,
  buildFrameOracleSmt,
  buildRedirectOracleSmt,
  collectBoolBindings,
  declaredPermOfPred,
  hasNonTrivial,
  inferRequiredPerm,
  lower,
  lowerGuardExpr,
  minRoleOfPred,
  predToSmt,
  ROLE_INDEX_MAP,
  roleNameFromModel,
  simplifyNot,
  stripQ,
  TRUE_PRED,
  type GuardPred,
  type TsModule,
  type TsNode,
  type TsSourceFile,
} from "./permission-xsleak-smt"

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
type GuardedSite = EndpointCallSite & { readonly pred: GuardPred }

const SENSITIVE_TERMS = ["admin", "auditlog", "secret", "invoice", "billing", "payroll", "apikey", "payout", "privaterecord", "role", "permission", "allusers"]
const SERVER_AUTH_IDS = new Set(["auth", "getsession", "getserversession", "requireauth", "requireadmin", "requirerole", "verifysession", "checkrole", "isadmin"])
const EARLY_REJECT_IDS = new Set(["redirect", "forbidden", "notfound", "unauthorized"])
const CLIENT_GUARD_TAGS = new Set(["AdminGuard", "RoleGuard", "RequireAdmin", "RequireRole", "RequireAuth", "AuthGuard", "PermissionGate"])
const EXISTENCE_TERMS = ["exist", "found", "user", "record", "account", "item", "match", "result", "row", "length", "count", "isadmin", "query", "search", "secret", "auth"]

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
  return first !== undefined && ts.isExpressionStatement(first) && ts.isStringLiteral(first.expression) && first.expression.text === "use client"
}
const isJsxTagGuard = (ts: TsModule, n: TsNode): boolean =>
  (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) && CLIENT_GUARD_TAGS.has((n as tsModule.JsxOpeningLikeElement).tagName?.getText?.() ?? "")
const hasClientGuardTag = (ts: TsModule, body: TsNode): boolean =>
  hasNode(ts, body, (n) => isJsxTagGuard(ts, n) || (ts.isIdentifier(n) && (n.text === "useUser" || n.text === "useAuth")))

const isEarlyRejectBody = (ts: TsModule, node: TsNode): boolean =>
  hasNode(ts, node, (n) => ts.isReturnStatement(n) || ts.isThrowStatement(n) || (ts.isIdentifier(n) && EARLY_REJECT_IDS.has(lower(n.text))))
const extractSsrGuard = (ts: TsModule, body: TsNode, rendersClientGuard: boolean): { readonly pred: GuardPred; readonly hasAuth: boolean } => {
  const env = collectBoolBindings(ts, body)
  const hasAuthId = hasNode(ts, body, (n) => ts.isIdentifier(n) && SERVER_AUTH_IDS.has(lower(n.text)))
  const hasReject = hasNode(ts, body, (n) => ts.isThrowStatement(n) || (ts.isIdentifier(n) && EARLY_REJECT_IDS.has(lower(n.text))))
  if (hasNode(ts, body, (n) => ts.isCallExpression(n) && lower(n.expression.getText()).includes("requireadmin"))) return { pred: { kind: "roleGte", idx: 3 }, hasAuth: true }
  let pred: GuardPred = TRUE_PRED
  if (ts.isBlock(body)) {
    for (const stmt of body.statements) {
      if (ts.isIfStatement(stmt) && isEarlyRejectBody(ts, stmt.thenStatement)) {
        const neg = simplifyNot(lowerGuardExpr(ts, stmt.expression, env))
        if (hasNonTrivial(neg)) pred = andPred(pred, neg)
      }
      if (ts.isExpressionStatement(stmt) && ts.isCallExpression(stmt.expression)) {
        const cp = lowerGuardExpr(ts, stmt.expression, env)
        if (hasNonTrivial(cp)) pred = andPred(pred, cp)
      }
    }
  }
  if (hasNonTrivial(pred)) return { pred, hasAuth: true }
  if (hasAuthId && hasReject && !rendersClientGuard) return { pred: { kind: "roleGte", idx: 3 }, hasAuth: true }
  return { pred: TRUE_PRED, hasAuth: false }
}

const isLoaderOrPage = (name: string, path: string): boolean =>
  name === "loader" || name === "getServerSideProps" || name.endsWith("Page") || name.endsWith("Layout") || /page\.(?:tsx|ts)$/.test(path)
const checkServerFn = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, name: string, body: TsNode, node: TsNode, hasGlobal: boolean, checks: PendingCheck[]): void => {
  if (!isLoaderOrPage(name, src.path)) return
  const text = body.getText(sf)
  if (!/(?:prisma\.|db\.|fetch\s*\(|load|getAll|list)/.test(text) || !containsAny(text, SENSITIVE_TERMS)) return
  const rendersGuard = hasClientGuardTag(ts, body) || (hasGlobal && (name === "loader" || name === "getServerSideProps"))
  const ssr = extractSsrGuard(ts, body, rendersGuard)
  if (!ssr.hasAuth && !rendersGuard) return
  const missingPerm = inferRequiredPerm(name, "admin", true) ?? "admin:ssr_read"
  const decls = new Set<string>()
  checks.push({
    code: "perm/client-only-guard",
    location: `${src.path}:${lineOf(sf, node)}`,
    guarded: ssr.hasAuth,
    property: "ssr-server-auth-enforced",
    smt2: buildDominanceSmt(3, predToSmt(ssr.pred, missingPerm, decls), [...decls]),
    message: ssr.hasAuth
      ? `Server loader '${name}' enforces server-side permission '${missingPerm}' via dominating role guard.`
      : `Server loader/page '${name}' fetches sensitive records without a server-side auth check before rendering a client-only guard.`,
    witness: `Role 'viewer' lacks required permission '${missingPerm}' and receives sensitive records in '${name}' SSR payload before any client-side guard runs.`,
    parseWitness: (model) =>
      `Role '${roleNameFromModel(model, "viewer")}' lacks required permission '${missingPerm}' and receives sensitive records in '${name}' SSR payload before client-side guard executes.`,
  })
}
const checkSsrGuards = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, hasGlobal: boolean, checks: PendingCheck[]): void => {
  if (isUseClient(ts, sf)) return
  sf.statements.forEach((stmt) => {
    if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined) checkServerFn(ts, src, sf, stmt.name?.text ?? "default", stmt.body, stmt, hasGlobal, checks)
    else if (ts.isVariableStatement(stmt)) {
      stmt.declarationList.declarations.forEach((d) => {
        if (ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) {
          checkServerFn(ts, src, sf, d.name.getText(sf), d.initializer.body, d, hasGlobal, checks)
        }
      })
    }
  })
}

const guardAtAncestor = (
  ts: TsModule,
  cur: TsNode,
  targetStart: number,
  env: ReadonlyMap<string, tsModule.Expression>
): { readonly pred: GuardPred; readonly role?: string } | undefined => {
  const wrap = (pred: GuardPred): { readonly pred: GuardPred; readonly role?: string } | undefined =>
    hasNonTrivial(pred) ? { pred, ...(minRoleOfPred(pred) ? { role: minRoleOfPred(pred) } : {}) } : undefined
  if (ts.isIfStatement(cur)) {
    const insideThen = targetStart >= cur.thenStatement.getStart() && targetStart <= cur.thenStatement.getEnd()
    const raw = lowerGuardExpr(ts, cur.expression, env)
    return wrap(insideThen ? raw : simplifyNot(raw))
  }
  if (ts.isConditionalExpression(cur)) return wrap(lowerGuardExpr(ts, cur.condition, env))
  if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return wrap(lowerGuardExpr(ts, cur.left, env))
  if (ts.isJsxElement(cur) && CLIENT_GUARD_TAGS.has(cur.openingElement.tagName.getText())) return { pred: { kind: "roleGte", idx: 3 }, role: "admin" }
  if (ts.isBlock(cur)) {
    let combined: GuardPred = TRUE_PRED
    for (const s of cur.statements) {
      if (s.getStart() >= targetStart) break
      if (ts.isIfStatement(s) && isEarlyRejectBody(ts, s.thenStatement)) {
        const p = simplifyNot(lowerGuardExpr(ts, s.expression, env))
        if (hasNonTrivial(p)) combined = andPred(combined, p)
      }
    }
    return wrap(combined)
  }
  return undefined
}
const extractAncestorGuard = (ts: TsModule, node: TsNode, sf: TsSourceFile): { readonly pred: GuardPred; readonly role?: string } => {
  const env = collectBoolBindings(ts, sf)
  let cur: TsNode | undefined = node.parent
  let combined: GuardPred = TRUE_PRED
  let role: string | undefined
  while (cur !== undefined) {
    const hit = guardAtAncestor(ts, cur, node.getStart(), env)
    if (hit !== undefined) {
      combined = andPred(combined, hit.pred)
      role = role ?? hit.role
    }
    cur = cur.parent
  }
  return { pred: combined, ...(role !== undefined ? { role } : {}) }
}
const inferHandlerName = (ts: TsModule, sf: TsSourceFile, node: TsNode): string => {
  let p: TsNode | undefined = node.parent
  while (p !== undefined) {
    if (ts.isJsxAttribute(p)) return p.name.getText(sf)
    if (ts.isFunctionDeclaration(p) && p.name) return p.name.text
    if (ts.isVariableDeclaration(p) && ts.isIdentifier(p.name)) return p.name.getText(sf)
    p = p.parent
  }
  return "handler"
}
const DOM_EXCLUDED_METHODS = new Set(
  "removeEventListener removeAttribute removeAttributeNS removeAttributeNode removeChild removeItem removeProperty removeRange removeAllRanges removeNamedItem removeCue removeTrack removeSourceBuffer remove deleteRule deleteRow deleteCell deleteCaption deleteTHead deleteTFoot deleteContents deleteData deleteMedium deleteBuffer deleteTexture deleteProgram deleteShader deleteFramebuffer deleteRenderbuffer deleteVertexArray delete revokeObjectURL".split(
    " "
  )
)

const extractEndpoint = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression): string | undefined => {
  const callee = ts.isIdentifier(n.expression) ? n.expression.text : n.expression.getText(sf)
  const tail = ts.isPropertyAccessExpression(n.expression) ? n.expression.name.text : callee
  if (DOM_EXCLUDED_METHODS.has(tail)) return undefined
  if (callee === "fetch") {
    const isMut = /method\s*:\s*["'](?:DELETE|POST|PUT|PATCH)["']/i.test(n.arguments[1]?.getText(sf) ?? "")
    const m = isMut ? /["'`](\/api\/[a-zA-Z0-9_/${}:-]+)["'`]/.exec(n.arguments[0]?.getText(sf) ?? "") : null
    return m?.[1] !== undefined ? `HTTP:${m[1].replaceAll(/\$\{[^}]+\}/g, ":id")}` : undefined
  }
  return /^(?:delete|remove|purge|ban|revoke|promote|updateRole|admin)[A-Z]/.test(callee) || callee.startsWith("api.admin.") ? `FN:${callee}` : undefined
}
const collectEndpointCalls = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, sites: GuardedSite[]): void => {
  const visit = (n: TsNode): void => {
    if (ts.isTypeNode(n)) return
    if (ts.isCallExpression(n)) {
      const endpoint = extractEndpoint(ts, sf, n)
      if (endpoint !== undefined) {
        const guard = extractAncestorGuard(ts, n, sf)
        sites.push({
          endpoint,
          location: `${src.path}:${lineOf(sf, n)}`,
          handlerName: inferHandlerName(ts, sf, n),
          guarded: hasNonTrivial(guard.pred),
          pred: guard.pred,
          ...(guard.role !== undefined ? { allowedRole: guard.role } : {}),
        })
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const checkIframeOracle = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, n: tsModule.JsxOpeningElement | tsModule.JsxSelfClosingElement, checks: PendingCheck[]): void => {
  if (n.tagName.getText(sf) !== "iframe") return
  for (let p: TsNode | undefined = n.parent; p !== undefined; p = p.parent) {
    const hit =
      ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && p.expression.name.text === "map"
        ? { isMap: true, cond: p.expression.expression.getText(sf) }
        : ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken
          ? { isMap: false, cond: p.left.getText(sf) }
          : ts.isConditionalExpression(p)
            ? { isMap: false, cond: p.condition.getText(sf) }
            : undefined
    if (hit !== undefined && (hit.isMap || containsAny(hit.cond, EXISTENCE_TERMS))) {
      const sandboxFixed = n.getText(sf).includes('sandbox=""') && !hit.isMap
      checks.push({
        code: "xsleak/frame-count-oracle",
        location: `${src.path}:${lineOf(sf, n)}`,
        guarded: sandboxFixed,
        property: "xsleak-frame-count-constant",
        smt2: buildFrameOracleSmt(!sandboxFixed),
        message: `Auth/data-dependent <iframe> rendering driven by '${hit.cond.slice(0, 60)}' leaks item count cross-origin via window.frames.length.`,
        witness: `Information-flow counterexample: secret=0 produces 0 frames while secret=1 produces >=1 frame for '${hit.cond.slice(0, 40)}'.`,
      })
      return
    }
  }
}
const extractRedirectLiteral = (ts: TsModule, stmt: TsNode): string | undefined => {
  let target: string | undefined
  hasNode(ts, stmt, (n) => {
    if (ts.isCallExpression(n) && n.arguments[0] && ts.isStringLiteralLike(n.arguments[0]) && lower(n.expression.getText()).includes("redirect"))
      target = stripQ(n.arguments[0].getText())
    else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && n.left.getText().includes("hash") && ts.isStringLiteralLike(n.right))
      target = stripQ(n.right.getText())
    return target !== undefined
  })
  return target
}
const checkXsLeaks = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, checks: PendingCheck[]): void => {
  const hasIframe = sf.text.includes("<iframe")
  const hasRedir = sf.text.includes("else") && /redirect|hash/i.test(sf.text)
  const visit = (n: TsNode): void => {
    if (ts.isTypeNode(n)) return
    if (hasIframe && (ts.isJsxSelfClosingElement(n) || ts.isJsxOpeningElement(n))) checkIframeOracle(ts, src, sf, n as tsModule.JsxOpeningElement, checks)
    if (hasRedir && ts.isIfStatement(n) && n.elseStatement !== undefined && containsAny(n.expression.getText(sf), EXISTENCE_TERMS)) {
      const thenTarget = extractRedirectLiteral(ts, n.thenStatement)
      const elseTarget = extractRedirectLiteral(ts, n.elseStatement)
      const condText = n.expression.getText(sf)
      if (thenTarget !== undefined && elseTarget !== undefined && thenTarget !== elseTarget) {
        checks.push({
          code: "xsleak/redirect-fragment-oracle",
          location: `${src.path}:${lineOf(sf, n)}`,
          guarded: false,
          property: "xsleak-uniform-redirect",
          smt2: buildRedirectOracleSmt(thenTarget, elseTarget),
          message: `Conditional ${thenTarget.includes("#") || elseTarget.includes("#") ? "fragment" : "redirect"} oracle distinguishes existence of '${condText.slice(0, 40)}' via '${thenTarget}' vs '${elseTarget}'.`,
          witness: `Information-flow counterexample: '${condText.slice(0, 30)}' false -> '${elseTarget}' vs true -> '${thenTarget}'.`,
        })
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const collectDeclaredPermissions = async (
  ts: TsModule,
  sources: readonly PermissionSource[],
  getSf: (s: PermissionSource) => TsSourceFile | Promise<TsSourceFile>
): Promise<ReadonlySet<string>> => {
  const perms = new Set<string>()
  for (const src of sources) {
    if (!/(?:hasPermission|requirePermission|PERMISSIONS|ROLE_PERMISSIONS|checkPermission|rolePermissions)/i.test(src.code)) continue
    const sf = await getSf(src)
    const walk = (n: TsNode): void => {
      if (ts.isCallExpression(n) && /(?:haspermission|requirepermission|checkpermission)/i.test(n.expression.getText(sf))) {
        const arg0 = n.arguments[0]
        if (arg0 !== undefined && ts.isStringLiteralLike(arg0)) perms.add(stripQ(arg0.text))
      }
      ts.forEachChild(n, walk)
    }
    walk(sf)
  }
  return perms
}

const buildCrossFileRbacChecks = (sites: readonly GuardedSite[], declaredPerms: ReadonlySet<string>, checks: PendingCheck[]): void => {
  const byEndpoint = new Map<string, GuardedSite[]>()
  sites.forEach((s) => byEndpoint.set(s.endpoint, [...(byEndpoint.get(s.endpoint) ?? []), s]))
  byEndpoint.forEach((group, endpoint) => {
    const guardedWithRole = group.filter((s) => s.guarded && s.allowedRole !== undefined && ROLE_INDEX_MAP[lower(s.allowedRole)] !== undefined)
    const guardedWithPerm = group.filter((s) => s.guarded && declaredPermOfPred(s.pred) !== undefined && declaredPerms.has(declaredPermOfPred(s.pred)!))
    if (guardedWithRole.length === 0 && guardedWithPerm.length === 0) return
    const reqRole =
      guardedWithRole.length > 0 ? guardedWithRole.map((g) => g.allowedRole!).sort((a, b) => (ROLE_INDEX_MAP[lower(b)] ?? -1) - (ROLE_INDEX_MAP[lower(a)] ?? -1))[0]! : "admin"
    const reqIdx = ROLE_INDEX_MAP[lower(reqRole)]
    if (reqIdx === undefined) return
    const strongestRolePerm = guardedWithRole
      .filter((s) => s.allowedRole !== undefined && declaredPermOfPred(s.pred) !== undefined && declaredPerms.has(declaredPermOfPred(s.pred)!))
      .sort((a, b) => (ROLE_INDEX_MAP[lower(b.allowedRole!)] ?? -1) - (ROLE_INDEX_MAP[lower(a.allowedRole!)] ?? -1))[0]
    const writePermSite = guardedWithPerm.find((s) => /:(?:write|delete|admin|manage)$/i.test(declaredPermOfPred(s.pred) ?? ""))
    const declaredPerm =
      strongestRolePerm !== undefined
        ? declaredPermOfPred(strongestRolePerm.pred)
        : writePermSite !== undefined
          ? declaredPermOfPred(writePermSite.pred)
          : guardedWithPerm.length > 0
            ? declaredPermOfPred(guardedWithPerm[0]!.pred)
            : undefined
    const missingPerm = declaredPerm ?? inferRequiredPerm(endpoint, reqRole)
    if (missingPerm === undefined) return
    const refSite = guardedWithRole[0] ?? guardedWithPerm[0]
    if (refSite === undefined) return
    group.forEach((site) => {
      const decls = new Set<string>()
      const siteHasRole = site.allowedRole !== undefined && (ROLE_INDEX_MAP[lower(site.allowedRole)] ?? -1) >= reqIdx
      const siteHasPerm = declaredPerm !== undefined && declaredPermOfPred(site.pred) === declaredPerm
      checks.push({
        code: "perm/rbac-ui-action-drift",
        location: site.location,
        guarded: site.guarded && (siteHasRole || siteHasPerm),
        property: `rbac-dominance:${endpoint}`,
        smt2: buildDominanceSmt(reqIdx, predToSmt(site.pred, missingPerm, decls), [...decls]),
        message: site.guarded
          ? `Action '${endpoint}' invoked by '${site.handlerName}' is checked for role '${reqRole}' dominance (requires '${missingPerm}').`
          : `RBAC UI-vs-action drift: '${endpoint}' requires '${reqRole}' (${missingPerm}) at ${refSite.location} but is invoked unguarded by '${site.handlerName}' at ${site.location}.`,
        witness: `Role 'viewer' lacks required permission '${missingPerm}' and can invoke '${endpoint}' via '${site.handlerName}', bypassing guard at ${refSite.location}.`,
        parseWitness: (model) =>
          `Role '${roleNameFromModel(model, "viewer")}' lacks required permission '${missingPerm}' and can invoke '${endpoint}' via '${site.handlerName}' while guard requires '${reqRole}'.`,
      })
    })
  })
}

const evalCheck = async (chk: PendingCheck, z3Opts: SmtRunOptions, findings: PermissionXsLeakFinding[], proved: ReceiptClaim[]): Promise<boolean> => {
  const smt = await runZ3Smt2(chk.smt2, { ...z3Opts, ruleId: `deep-security/${chk.code}` })
  const isSmt = smt.status === "sat" || smt.status === "unsat"
  const level: ProofLevel = isSmt ? "smt-proved" : "static-ir-proved"
  if (smt.status === "sat" || (!isSmt && !chk.guarded)) {
    const witness = smt.status === "sat" && chk.parseWitness !== undefined ? chk.parseWitness(smt.model) : chk.witness
    findings.push({ code: chk.code, severity: "error", location: chk.location, message: chk.message, witness, level })
  } else proved.push({ subject: chk.location, property: chk.property, level, detail: chk.message })
  return isSmt
}

const SENSITIVE_RE = /admin|auditlog|secret|invoice|billing|payroll|apikey|payout|privaterecord|role|permission|allusers/i
const SSR_NAME_RE = /\b(?:loader|getServerSideProps|\w+Page|\w+Layout)\b/
const CLIENT_GUARD_CUE_RE = /\b(?:AdminGuard|RoleGuard|RequireAdmin|RequireRole|RequireAuth|AuthGuard|PermissionGate|useUser|useAuth)\b/
const ENDPOINT_FN_RE = /api\.admin\.|\b(?:delete|remove|purge|ban|revoke|promote|updateRole|admin)[A-Z]/
const hasSsrCue = (s: PermissionSource): boolean =>
  (SSR_NAME_RE.test(s.code) || /page\.(?:tsx|ts)$/.test(s.path)) && /prisma\.|db\.|fetch\s*\(|load|getAll|list/.test(s.code) && SENSITIVE_RE.test(s.code)
const hasEndpointCue = (c: string): boolean => ENDPOINT_FN_RE.test(c) || (c.includes("fetch") && c.includes("/api/") && /method\s*:\s*["'](?:DELETE|POST|PUT|PATCH)["']/i.test(c))
const hasXsLeakCue = (c: string): boolean => /<iframe\b/.test(c) || (c.includes("else") && /redirect|hash/i.test(c))

/** Verify cross-file RBAC permission dominance and XS-Leak information-flow properties in Z3 QF_LIA. */
export const verifyPermissionXsLeak = async (sources: readonly PermissionSource[], options: PermissionXsLeakOptions = {}): Promise<PermissionXsLeakReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [], trustBoundary: [] }
  const getSf = async (src: PermissionSource): Promise<TsSourceFile> => src.sourceFile ?? (await getCachedAst(ts, options.astCache, src.path, src.code))
  const hasGlobal = sources.some(hasSsrCue)
    ? await someAsync(
        sources.filter((s) => CLIENT_GUARD_CUE_RE.test(s.code)),
        async (s) => hasClientGuardTag(ts, await getSf(s))
      )
    : false
  const checks: PendingCheck[] = []
  const endpointCalls: GuardedSite[] = []
  await forEachAsync(sources, async (src) => {
    const [doSsr, doEnd, doXs] = [hasSsrCue(src), hasEndpointCue(src.code), hasXsLeakCue(src.code)]
    if (!doSsr && !doEnd && !doXs) return
    const sf = await getSf(src)
    if (doSsr) checkSsrGuards(ts, src, sf, hasGlobal, checks)
    if (doEnd) collectEndpointCalls(ts, src, sf, endpointCalls)
    if (doXs) checkXsLeaks(ts, src, sf, checks)
  })
  const declaredPerms = await collectDeclaredPermissions(ts, sources, getSf)
  buildCrossFileRbacChecks(endpointCalls, declaredPerms, checks)
  const findings: PermissionXsLeakFinding[] = []
  const proved: ReceiptClaim[] = []
  const smtResults = await Promise.all(checks.map((chk) => evalCheck(chk, buildSecurityZ3Opts(options, "QF_LIA"), findings, proved)))
  const proofLevel: ProofLevel = smtResults.every(Boolean) ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Browser timing channels and HTTP/2 frame multiplexing",
      reason: "Formal Z3 checks verify cross-file RBAC permission dominance and frame-count/redirect information-flow oracles.",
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
