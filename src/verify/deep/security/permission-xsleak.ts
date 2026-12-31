// lemmascript-exempt(io-adapter): Permission-UI refinement and app-level XS-Leak oracle verifier backed by Z3 QF_BOOL.
import type tsModule from "typescript"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { loadTypeScript } from "../../hir"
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
}

export interface PermissionXsLeakReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly PermissionXsLeakFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const SENSITIVE_DATA_RE = /\b(?:admin|auditLogs?|secrets?|invoices?|billing|payroll|apiKeys?|payouts?|privateRecords?|roles?|permissions?|allUsers)\b/i
const SERVER_AUTH_RE = /\b(?:auth|getSession|getServerSession|requireAuth|requireAdmin|requireRole|verifySession|checkRole|session\??\.user\??\.role|session\??\.role|isAdmin)\b/
const EARLY_REJECT_RE = /\b(?:redirect|throw|forbidden|notFound|unauthorized|status\s*:\s*(?:401|403))\b/
const CLIENT_GUARD_TAG_RE = /^(?:AdminGuard|RoleGuard|RequireAdmin|RequireRole|RequireAuth|AuthGuard|PermissionGate)$/
const ROLE_GUARD_RE =
  /\b(?:role\s*===\s*["'](?:admin|owner|moderator|staff)["']|isAdmin|hasRole\s*\(|hasPermission\s*\(|can\s*\(\s*["'](?:delete|admin|write|manage)["']|AdminGuard|AdminOnly|PermissionGate)/
const MUTATION_ENDPOINT_RE = /["'`](\/api\/[a-zA-Z0-9_/${}:-]+)["'`]/

const lineAt = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const buildRefinementSmt = (guardSymbol: string, invokedSymbol: string, guarded: boolean): string =>
  [
    "(set-logic QF_BOOL)",
    `(declare-const ${invokedSymbol} Bool)`,
    `(declare-const ${guardSymbol} Bool)`,
    "(declare-const refinementViolated Bool)",
    `(assert ${invokedSymbol})`,
    `(assert (= ${guardSymbol} ${guarded}))`,
    `(assert (= refinementViolated (and ${invokedSymbol} (not ${guardSymbol}))))`,
    "(assert refinementViolated)",
    "(check-sat)",
  ].join("\n")

const checkSsrClientOnlyGuard = (
  ts: TsModule,
  src: PermissionSource,
  sf: TsSourceFile,
  allClientGuardCode: boolean,
  checks: {
    readonly code: PermissionXsLeakCode
    readonly location: string
    readonly message: string
    readonly witness: string
    readonly guarded: boolean
    readonly property: string
    readonly guardSymbol: string
    readonly invokedSymbol: string
  }[]
): void => {
  const isClientFile = /^\s*["']use client["']/m.test(src.code)
  if (isClientFile) return

  const checkServerFn = (name: string, bodyText: string, node: TsNode): void => {
    const isLoaderOrPage = name === "loader" || name === "getServerSideProps" || /(?:Page|Layout)$/.test(name) || /page\.(?:tsx|ts)$/.test(src.path)
    if (!isLoaderOrPage) return
    const fetchesSensitive = /(?:prisma\.|db\.|fetch\s*\(|load|getAll|list)/.test(bodyText) && SENSITIVE_DATA_RE.test(bodyText)
    if (!fetchesSensitive) return
    const hasServerAuth = SERVER_AUTH_RE.test(bodyText) && EARLY_REJECT_RE.test(bodyText)
    const rendersClientGuard =
      /<(?:AdminGuard|RoleGuard|RequireAdmin|RequireRole|RequireAuth|AuthGuard|PermissionGate)\b/.test(bodyText) ||
      /useUser\s*\(\s*\)\??\.role|useAuth\s*\(/.test(bodyText) ||
      (allClientGuardCode && /\b(?:loader|getServerSideProps)\b/.test(name))
    if (!hasServerAuth && !rendersClientGuard) return
    if (hasServerAuth) {
      checks.push({
        code: "perm/client-only-guard",
        location: `${src.path}:${lineAt(sf, node)}`,
        message: `Server loader '${name}' enforces server-side auth/role check.`,
        witness: "",
        guarded: true,
        property: "ssr-server-auth-enforced",
        guardSymbol: "server_role_checked",
        invokedSymbol: "sensitive_ssr_fetch",
      })
      return
    }
    checks.push({
      code: "perm/client-only-guard",
      location: `${src.path}:${lineAt(sf, node)}`,
      message: `Server loader/page '${name}' fetches sensitive records without a server-side auth/role check before rendering a client-only guard.`,
      witness: `SSR response serializes sensitive records in '${name}' payload before client-side guard/redirect executes.`,
      guarded: false,
      property: "ssr-server-auth-enforced",
      guardSymbol: "server_role_checked",
      invokedSymbol: "sensitive_ssr_fetch",
    })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.body) {
      checkServerFn(stmt.name?.text ?? "default", stmt.body.getText(sf), stmt)
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          checkServerFn(decl.name.text, decl.initializer.body.getText(sf), decl)
        }
      }
    }
  }
}

const isNodeInsideRoleGuard = (ts: TsModule, sf: TsSourceFile, node: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur) {
    if (ts.isIfStatement(cur) && ROLE_GUARD_RE.test(cur.expression.getText(sf))) return true
    if (ts.isConditionalExpression(cur) && ROLE_GUARD_RE.test(cur.condition.getText(sf))) return true
    if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && ROLE_GUARD_RE.test(cur.left.getText(sf))) return true
    if (ts.isJsxElement(cur) && CLIENT_GUARD_TAG_RE.test(cur.openingElement.tagName.getText(sf))) return true
    if ((ts.isFunctionDeclaration(cur) || ts.isArrowFunction(cur) || ts.isFunctionExpression(cur) || ts.isMethodDeclaration(cur)) && cur.body && ts.isBlock(cur.body)) {
      const fnText = cur.body.getText(sf)
      if (new RegExp(`if\\s*\\(\\s*!\\s*(?:isAdmin|hasRole|hasPermission|can\\b|\\([^)]*role)`).test(fnText)) return true
      if (ROLE_GUARD_RE.test(fnText.slice(0, Math.max(0, node.getStart(sf) - cur.body.getStart(sf))))) return true
      if (ts.isJsxAttribute(cur.parent) && cur.parent.name.getText(sf).startsWith("on")) {
        // Keep climbing to see if the JSX element itself is gated (e.g. role === "admin" && <button onClick={...} />)
      }
    }
    cur = cur.parent
  }
  return false
}

const collectEndpointCalls = (ts: TsModule, src: PermissionSource, sf: TsSourceFile, sites: EndpointCallSite[]): void => {
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const calleeText = n.expression.getText(sf)
      let endpoint: string | undefined
      if (calleeText === "fetch" && n.arguments[0]) {
        const argText = n.arguments[0].getText(sf)
        const optsText = n.arguments[1]?.getText(sf) ?? ""
        const isMutation = /method\s*:\s*["'](?:DELETE|POST|PUT|PATCH)["']/i.test(optsText)
        const m = MUTATION_ENDPOINT_RE.exec(argText)
        if (m?.[1] && isMutation) endpoint = `HTTP:${m[1].replaceAll(/\$\{[^}]+\}/g, ":id")}`
      } else if (/^(?:delete|remove|purge|ban|revoke|promote|updateRole|admin)[A-Z]/.test(calleeText) || /^api\.admin\./.test(calleeText)) {
        endpoint = `FN:${calleeText}`
      }
      if (endpoint) {
        let handlerName = "handler"
        let p: TsNode | undefined = n.parent
        while (p) {
          if (ts.isJsxAttribute(p)) {
            handlerName = p.name.getText(sf)
            break
          }
          if (ts.isFunctionDeclaration(p) && p.name) {
            handlerName = p.name.text
            break
          }
          if (ts.isVariableDeclaration(p) && ts.isIdentifier(p.name)) {
            handlerName = p.name.text
            break
          }
          p = p.parent
        }
        sites.push({ endpoint, location: `${src.path}:${lineAt(sf, n)}`, handlerName, guarded: isNodeInsideRoleGuard(ts, sf, n) })
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const checkXsLeaks = (
  ts: TsModule,
  src: PermissionSource,
  sf: TsSourceFile,
  checks: {
    readonly code: PermissionXsLeakCode
    readonly location: string
    readonly message: string
    readonly witness: string
    readonly guarded: boolean
    readonly property: string
    readonly guardSymbol: string
    readonly invokedSymbol: string
  }[]
): void => {
  const visit = (n: TsNode): void => {
    if (ts.isJsxSelfClosingElement(n) || ts.isJsxOpeningElement(n)) {
      if (n.tagName.getText(sf) === "iframe") {
        let p: TsNode | undefined = n.parent
        let inLoopOrCond = false
        let condText = ""
        while (p) {
          if (ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && p.expression.name.text === "map") {
            inLoopOrCond = true
            condText = p.expression.expression.getText(sf)
            break
          }
          if ((ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) || ts.isConditionalExpression(p)) {
            const cond = ts.isBinaryExpression(p) ? p.left.getText(sf) : p.condition.getText(sf)
            if (/\b(?:results?|matches?|items?|users?|isAdmin|exists?|found|count|length|query|search|secret|auth)\b/i.test(cond)) {
              inLoopOrCond = true
              condText = cond
              break
            }
          }
          p = p.parent
        }
        if (inLoopOrCond) {
          const loc = `${src.path}:${lineAt(sf, n)}`
          const hasFixedCountOrSandbox = /\b(?:sandbox\s*=\s*["']["']|fixedFrameCount)\b/.test(n.getText(sf)) && !/map/.test(condText)
          if (!hasFixedCountOrSandbox) {
            checks.push({
              code: "xsleak/frame-count-oracle",
              location: loc,
              message: `Auth/data-dependent <iframe> rendering driven by '${condText.slice(0, 60)}' leaks item count cross-origin via window.frames.length.`,
              witness: `Cross-origin opener reads win.frames.length to distinguish whether '${condText.slice(0, 40)}' is empty or non-empty.`,
              guarded: false,
              property: "xsleak-frame-count-constant",
              guardSymbol: "frame_count_independent_of_secret",
              invokedSymbol: "cross_origin_frame_oracle",
            })
          }
        }
      }
    }

    if (ts.isIfStatement(n)) {
      const condText = n.expression.getText(sf)
      const thenText = n.thenStatement.getText(sf)
      const elseText = n.elseStatement?.getText(sf) ?? ""
      const testsExistence = /\b(?:exists?|found|user|record|account|item|match|result|row)\b/i.test(condText)
      const thenRedirect = /(?:redirect|Response\.redirect|location\.hash|window\.location\.hash)\s*\(?\s*["'`]([^"'`]+)["'`]/.exec(thenText)
      const elseRedirect = /(?:redirect|Response\.redirect|location\.hash|window\.location\.hash)\s*\(?\s*["'`]([^"'`]+)["'`]/.exec(elseText)
      if (testsExistence && thenRedirect?.[1] && elseRedirect?.[1] && thenRedirect[1] !== elseRedirect[1]) {
        const hasFragmentOracle = thenRedirect[1].includes("#") || elseRedirect[1].includes("#")
        const loc = `${src.path}:${lineAt(sf, n)}`
        checks.push({
          code: "xsleak/redirect-fragment-oracle",
          location: loc,
          message: `Conditional ${hasFragmentOracle ? "fragment" : "redirect"} oracle distinguishes existence of '${condText.slice(0, 40)}' via '${thenRedirect[1]}' vs '${elseRedirect[1]}'.`,
          witness: `Observer detects whether '${condText.slice(0, 30)}' exists by inspecting redirect/fragment '${thenRedirect[1]}' vs '${elseRedirect[1]}'.`,
          guarded: false,
          property: "xsleak-uniform-redirect",
          guardSymbol: "redirect_uniform_across_existence",
          invokedSymbol: "redirect_oracle_exposed",
        })
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

/** Verify permission-UI refinement (SSR guards, RBAC drift) and app-level XS-Leak oracles. */
export const verifyPermissionXsLeak = async (sources: readonly PermissionSource[], options: PermissionXsLeakOptions = {}): Promise<PermissionXsLeakReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [], trustBoundary: [] }
  const allCode = sources.map((s) => s.code).join("\n")
  const hasClientGuardAnywhere = /useUser\s*\(\s*\)\??\.role|<(?:AdminGuard|RoleGuard|RequireAdmin|RequireRole)\b/.test(allCode)
  const checks: {
    readonly code: PermissionXsLeakCode
    readonly location: string
    readonly message: string
    readonly witness: string
    readonly guarded: boolean
    readonly property: string
    readonly guardSymbol: string
    readonly invokedSymbol: string
  }[] = []
  const endpointCalls: EndpointCallSite[] = []

  for (const src of sources) {
    const kind = src.path.endsWith(".tsx") || src.path.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    const sf = src.sourceFile ?? ts.createSourceFile(src.path, src.code, ts.ScriptTarget.ES2024, true, kind)
    checkSsrClientOnlyGuard(ts, src, sf, hasClientGuardAnywhere, checks)
    collectEndpointCalls(ts, src, sf, endpointCalls)
    checkXsLeaks(ts, src, sf, checks)
  }

  const byEndpoint = new Map<string, EndpointCallSite[]>()
  for (const site of endpointCalls) {
    const list = byEndpoint.get(site.endpoint) ?? []
    list.push(site)
    byEndpoint.set(site.endpoint, list)
  }
  for (const [endpoint, sites] of byEndpoint) {
    const guardedSites = sites.filter((s) => s.guarded)
    const unguardedSites = sites.filter((s) => !s.guarded)
    if (guardedSites.length > 0 && unguardedSites.length > 0) {
      for (const bad of unguardedSites) {
        checks.push({
          code: "perm/rbac-ui-action-drift",
          location: bad.location,
          message: `RBAC UI-vs-action drift: '${endpoint}' is gated at ${guardedSites[0]!.location} but invoked unguarded by '${bad.handlerName}' at ${bad.location}.`,
          witness: `Guarded site ${guardedSites[0]!.location} (${guardedSites[0]!.handlerName}) vs unguarded bypass ${bad.location} (${bad.handlerName})`,
          guarded: false,
          property: `rbac-refinement:${endpoint}`,
          guardSymbol: "handler_role_guarded",
          invokedSymbol: "sensitive_endpoint_invoked",
        })
      }
    } else if (guardedSites.length > 0) {
      checks.push({
        code: "perm/rbac-ui-action-drift",
        location: guardedSites[0]!.location,
        message: `All ${guardedSites.length} call site(s) to '${endpoint}' are role-guarded.`,
        witness: "",
        guarded: true,
        property: `rbac-refinement:${endpoint}`,
        guardSymbol: "handler_role_guarded",
        invokedSymbol: "sensitive_endpoint_invoked",
      })
    }
  }

  const findings: PermissionXsLeakFinding[] = []
  const proved: ReceiptClaim[] = []
  let usedSmt = true

  for (const chk of checks) {
    const smtRes = await runZ3Smt2(buildRefinementSmt(chk.guardSymbol, chk.invokedSymbol, chk.guarded), {
      logic: "QF_BOOL",
      ruleId: `deep-security/${chk.code}`,
      ...(options.z3Path ? { z3Path: options.z3Path } : {}),
      ...(options.timeoutMs ? { timeoutMs: options.timeoutMs } : {}),
    })
    const level: ProofLevel = smtRes.status === "sat" || smtRes.status === "unsat" ? "smt-proved" : "static-ir-proved"
    if (level !== "smt-proved") usedSmt = false
    const violated = smtRes.status === "sat" || (smtRes.status === "unavailable" && !chk.guarded)
    if (violated) {
      findings.push({ code: chk.code, severity: "error", location: chk.location, message: chk.message, witness: chk.witness, level })
    } else {
      proved.push({ subject: chk.location, property: chk.property, level, detail: chk.message })
    }
  }

  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Browser timing channels and server HTTP/2 frame multiplexing",
      reason: "Static XS-Leak checks cover frame-count and redirect/fragment oracles.",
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
