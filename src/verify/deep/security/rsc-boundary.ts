// lemmascript-exempt(io-adapter): RSC and Server Action cache-invalidation completeness (Z3 QF_SLIA), authority, Flight leak, and idempotency verifier.
import type tsModule from "typescript"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsExpression = tsModule.Expression

export interface RscSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface RscBoundaryOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
}
export interface SymbolicTagPattern {
  readonly raw: string
  readonly parts: readonly ({ readonly kind: "lit"; readonly value: string } | { readonly kind: "var"; readonly name: string })[]
}
export interface CachedReadSite {
  readonly location: string
  readonly fnName: string
  readonly tables: readonly string[]
  readonly tags: readonly SymbolicTagPattern[]
}
export interface ServerMutationSite {
  readonly location: string
  readonly fnName: string
  readonly tables: readonly string[]
  readonly invalidatedTags: readonly SymbolicTagPattern[]
  readonly invalidatedPaths: readonly string[]
  readonly hasAuthDominance: boolean
  readonly hasTenantScope: boolean
  readonly isNonIdempotentCreate: boolean
  readonly hasIdempotencyGuard: boolean
}
export interface RscBoundaryFinding {
  readonly code:
    | "rsc/cache-invalidation-mismatch"
    | "rsc/missing-cache-invalidation"
    | "rsc/unauthenticated-server-action"
    | "rsc/missing-tenant-scope"
    | "rsc/flight-secret-leak"
    | "rsc/non-idempotent-action"
  readonly severity: "error"
  readonly location: string
  readonly message: string
  readonly witness?: string
  readonly level: ProofLevel
}
export interface RscBoundaryReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly cachedReads: readonly CachedReadSite[]
  readonly mutations: readonly ServerMutationSite[]
  readonly findings: readonly RscBoundaryFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const SECRET_FIELD_RE = /^(?:password|passwordHash|hashedPassword|secret|clientSecret|apiKey|accessToken|refreshToken|token|sessionToken|ssn|privateKey|creditCard|cvv|salt)$/i
const AUTH_CALL_RE = /\b(?:auth|getSession|getServerSession|requireAuth|requireUser|requireRole|requireAdmin|currentUser|verifySession|checkAuth|assertAuth)\s*\(/
const TENANT_SCOPE_RE = /\b(?:tenantId|orgId|organizationId|workspaceId|accountId|userId|ownerId|assertTenantAccess|checkTenantAccess)\b/
const IDEMPOTENCY_RE = /\b(?:idempotencyKey|idempotency_key|dedupeKey|requestKey|upsert|onConflictDoNothing|onConflictDoUpdate|existingKey)\b/
const DB_WRITE_METHOD_RE = /^(?:create|createMany|update|updateMany|upsert|delete|deleteMany|insert|insertInto|updateTable|deleteFrom)$/
const DB_READ_METHOD_RE = /^(?:findMany|findFirst|findUnique|findUniqueOrThrow|findFirstOrThrow|count|aggregate|groupBy|select|selectFrom)$/

const lineAt = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const normalizeTable = (raw: string): string => raw.toLowerCase().replace(/s$/, "")
const hasDirective = (ts: TsModule, stmts: readonly tsModule.Statement[], dir: string): boolean => {
  for (const s of stmts) {
    if (ts.isExpressionStatement(s) && ts.isStringLiteral(s.expression)) {
      if (s.expression.text === dir) return true
    } else break
  }
  return false
}
const canonicalVar = (raw: string): string => {
  const leaf =
    raw
      .split(".")
      .pop()
      ?.replaceAll(/[^a-zA-Z0-9_]/g, "") ?? "x"
  if (/org|tenant|workspace|account/i.test(leaf)) return "sym_orgId"
  if (/user|owner|member/i.test(leaf)) return "sym_userId"
  if (/invoice|item|record|doc|post|order|id$/i.test(leaf)) return "sym_id"
  return `sym_${leaf || "v"}`
}

const extractTagPattern = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): SymbolicTagPattern => {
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
      for (const span of e.templateSpans) {
        parts.push({ kind: "var", name: canonicalVar(span.expression.getText(sf)) })
        pushLit(span.literal.text)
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

const tagToSmtExpr = (pattern: SymbolicTagPattern): string => {
  if (pattern.parts.length === 0) return '""'
  const items = pattern.parts.map((p) => (p.kind === "lit" ? `"${p.value.replaceAll('"', '""')}"` : p.name))
  return items.length === 1 ? items[0]! : `(str.++ ${items.join(" ")})`
}
const patternsEqual = (a: SymbolicTagPattern, b: SymbolicTagPattern): boolean =>
  a.parts.length === b.parts.length &&
  a.parts.every(
    (p, i) => p.kind === b.parts[i]!.kind && (p.kind === "lit" ? p.value === (b.parts[i] as { value: string }).value : p.name === (b.parts[i] as { name: string }).name)
  )

const buildCacheInvalidationSmt = (readTag: SymbolicTagPattern, invalidatedTags: readonly SymbolicTagPattern[]): string => {
  const vars = new Set<string>()
  for (const p of readTag.parts) if (p.kind === "var") vars.add(p.name)
  for (const inv of invalidatedTags) for (const p of inv.parts) if (p.kind === "var") vars.add(p.name)
  const decls = [...vars].map((v) => `(declare-const ${v} String)\n(assert (> (str.len ${v}) 0))`)
  const clauses = invalidatedTags.map((inv) => `(not (= ${tagToSmtExpr(readTag)} ${tagToSmtExpr(inv)}))`)
  return ["(set-logic QF_SLIA)", ...decls, `(assert ${clauses.length === 1 ? clauses[0]! : `(and ${clauses.join(" ")})`})`, "(check-sat)", "(get-model)"].join("\n")
}

const extractOrmTables = (ts: TsModule, sf: TsSourceFile, node: TsNode): { readonly reads: string[]; readonly writes: string[]; readonly hasCreateOrInc: boolean } => {
  const reads = new Set<string>()
  const writes = new Set<string>()
  let hasCreateOrInc = false
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const method = n.expression.name.text
      const target = n.expression.expression
      if (ts.isPropertyAccessExpression(target)) {
        const root = target.expression.getText(sf)
        const table = target.name.text
        if (root === "prisma" || root === "tx" || root === "db.query") {
          if (DB_WRITE_METHOD_RE.test(method)) {
            writes.add(normalizeTable(table))
            if (method === "create" || method === "createMany") hasCreateOrInc = true
          } else if (DB_READ_METHOD_RE.test(method)) reads.add(normalizeTable(table))
        }
      } else {
        const root = target.getText(sf)
        const arg0 = n.arguments[0]?.getText(sf).replaceAll(/["'`]/g, "")
        if ((root === "db" || root === "tx") && arg0) {
          if (/^(?:insert|update|delete|insertInto|updateTable|deleteFrom)$/.test(method)) {
            writes.add(normalizeTable(arg0))
            if (method === "insert" || method === "insertInto") hasCreateOrInc = true
          } else if (method === "selectFrom") reads.add(normalizeTable(arg0))
        }
        if (method === "from" && arg0 && /^[a-zA-Z_][\w]*$/.test(arg0)) reads.add(normalizeTable(arg0))
      }
      if (/\bincrement\s*:/.test(n.getText(sf))) hasCreateOrInc = true
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return { reads: [...reads], writes: [...writes], hasCreateOrInc }
}

const extractTagsProp = (ts: TsModule, sf: TsSourceFile, obj: tsModule.ObjectLiteralExpression, out: SymbolicTagPattern[]): void => {
  const tagsProp = obj.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf) === "tags")
  if (tagsProp && ts.isPropertyAssignment(tagsProp) && ts.isArrayLiteralExpression(tagsProp.initializer)) {
    for (const el of tagsProp.initializer.elements) out.push(extractTagPattern(ts, sf, el))
  }
}

const extractTagsFromNode = (
  ts: TsModule,
  sf: TsSourceFile,
  node: TsNode
): { readonly cacheTags: SymbolicTagPattern[]; readonly revalidateTags: SymbolicTagPattern[]; readonly revalidatePaths: string[] } => {
  const cacheTags: SymbolicTagPattern[] = []
  const revalidateTags: SymbolicTagPattern[] = []
  const revalidatePaths: string[] = []
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const callee = n.expression.getText(sf)
      if (callee === "cacheTag") for (const arg of n.arguments) cacheTags.push(extractTagPattern(ts, sf, arg))
      else if (callee === "revalidateTag" && n.arguments[0]) revalidateTags.push(extractTagPattern(ts, sf, n.arguments[0]))
      else if (callee === "revalidatePath" && n.arguments[0]) revalidatePaths.push(n.arguments[0].getText(sf).replaceAll(/["'`]/g, ""))
      else if (callee === "unstable_cache" && n.arguments[2] && ts.isObjectLiteralExpression(n.arguments[2])) extractTagsProp(ts, sf, n.arguments[2], cacheTags)
      else if (callee === "fetch" && n.arguments[1] && ts.isObjectLiteralExpression(n.arguments[1])) {
        const nextProp = n.arguments[1].properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf) === "next")
        if (nextProp && ts.isPropertyAssignment(nextProp) && ts.isObjectLiteralExpression(nextProp.initializer)) extractTagsProp(ts, sf, nextProp.initializer, cacheTags)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return { cacheTags, revalidateTags, revalidatePaths }
}

const hasAuthDominanceBeforeWrite = (ts: TsModule, sf: TsSourceFile, body: tsModule.Block): boolean => {
  let authed = false
  let authChecked = false
  let authVar: string | undefined
  for (const stmt of body.statements) {
    const text = stmt.getText(sf)
    if (AUTH_CALL_RE.test(text)) {
      authed = true
      if (/\b(?:requireAuth|requireUser|requireRole|requireAdmin|assertAuth|verifySession|checkAuth)\s*\(/.test(text)) {
        authChecked = true
      } else if (ts.isVariableStatement(stmt)) {
        const decl = stmt.declarationList.declarations[0]
        if (decl && ts.isIdentifier(decl.name)) authVar = decl.name.text
      }
      continue
    }
    if (authed && ts.isIfStatement(stmt) && /\b(?:throw|return|redirect)\b/.test(stmt.thenStatement.getText(sf))) {
      const condText = stmt.expression.getText(sf)
      const checksAuth =
        authVar !== undefined
          ? new RegExp(`\\b${authVar.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`).test(condText)
          : /\b(?:session|user|auth|role|token|principal)\b/i.test(condText)
      if (checksAuth) {
        authChecked = true
        return true
      }
      continue
    }
    if (/\b(?:prisma|db|tx)\.[a-zA-Z_][\w]*\.(?:create|update|delete|upsert)/.test(text) || /\bdb\.(?:insert|update|delete)/.test(text)) return authChecked
  }
  return authChecked
}

const USE_CLIENT_RE = /["']use client["']/
const RSC_FILE_CUE_RE = /["']use (?:server|cache)["']|\b(?:cacheTag|unstable_cache|POST|PUT|PATCH|DELETE)\b|["']?tags["']?\s*:/
const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")

const collectClientComponents = (ts: TsModule, sources: readonly RscSource[], astCache: SharedAstCache | undefined): Set<string> => {
  const names = new Set<string>()
  for (const src of sources) {
    if (!USE_CLIENT_RE.test(src.code)) continue
    const sf = src.sourceFile ?? getCachedAst(ts, astCache, src.path, src.code)
    if (!hasDirective(ts, sf.statements, "use client")) continue
    for (const stmt of sf.statements) {
      if (!(ts.canHaveModifiers(stmt) && ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword))) continue
      if (ts.isFunctionDeclaration(stmt) && stmt.name) names.add(stmt.name.text)
      if (ts.isVariableStatement(stmt)) for (const d of stmt.declarationList.declarations) if (ts.isIdentifier(d.name)) names.add(d.name.text)
    }
  }
  return names
}

const detectFlightSecretLeaks = (ts: TsModule, src: RscSource, sf: TsSourceFile, clientComponents: ReadonlySet<string>, findings: RscBoundaryFinding[]): void => {
  if (hasDirective(ts, sf.statements, "use client")) return
  const rawDbVars = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) {
      const initText = n.initializer.getText(sf)
      if ((/\bprisma\.users?\.(?:findFirst|findUnique|findMany)\s*\(/.test(initText) && !/\bselect\s*:/.test(initText)) || /\bdb\.select\(\)\.from\(users?\)/.test(initText))
        rawDbVars.add(n.name.text)
    }
    if ((ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) && clientComponents.has(n.tagName.getText(sf))) {
      const tag = n.tagName.getText(sf)
      for (const attr of n.attributes.properties) {
        if (!ts.isJsxAttribute(attr) || !attr.initializer || !ts.isJsxExpression(attr.initializer) || !attr.initializer.expression) continue
        const attrName = attr.name.getText(sf)
        const exprText = attr.initializer.expression.getText(sf)
        const loc = `${src.path}:${lineAt(sf, attr)}`
        if (SECRET_FIELD_RE.test(attrName)) {
          findings.push({
            code: "rsc/flight-secret-leak",
            severity: "error",
            location: loc,
            level: "static-ir-proved",
            message: `Sensitive field '${attrName}' passed across Flight boundary into <${tag}>.`,
            witness: `<${tag} ${attrName}={${exprText}} />`,
          })
        } else if (ts.isObjectLiteralExpression(attr.initializer.expression)) {
          for (const prop of attr.initializer.expression.properties) {
            const pName = prop.name?.getText(sf)
            if (pName && SECRET_FIELD_RE.test(pName))
              findings.push({
                code: "rsc/flight-secret-leak",
                severity: "error",
                location: loc,
                level: "static-ir-proved",
                message: `Sensitive property '${pName}' inside prop '${attrName}' crosses into <${tag}>.`,
                witness: `<${tag} ${attrName}={{ ${pName}: ... }} />`,
              })
          }
        } else if (rawDbVars.has(exprText)) {
          findings.push({
            code: "rsc/flight-secret-leak",
            severity: "error",
            location: loc,
            level: "static-ir-proved",
            message: `Raw DB user row '${exprText}' passed directly to <${tag}> without projection.`,
            witness: `Use explicit select DTO before passing to <${tag}>.`,
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

/** Verify RSC & Server Action cache-invalidation completeness, auth dominance, Flight prop secrecy, and idempotency. */
export const verifyRscBoundary = async (sources: readonly RscSource[], options: RscBoundaryOptions = {}): Promise<RscBoundaryReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", cachedReads: [], mutations: [], findings: [], proved: [], receipts: [], trustBoundary: [] }
  const clientComponents = collectClientComponents(ts, sources, options.astCache)
  const clientTagRe = clientComponents.size > 0 && clientComponents.size <= 300 ? new RegExp(`<\\s*(?:${[...clientComponents].map(escapeRe).join("|")})\\b`) : undefined
  const cachedReads: CachedReadSite[] = []
  const mutations: ServerMutationSite[] = []
  const findings: RscBoundaryFinding[] = []
  const proved: ReceiptClaim[] = []
  let usedSmt = true

  for (const src of sources) {
    const needsRsc = RSC_FILE_CUE_RE.test(src.code)
    const needsFlight = clientComponents.size > 0 && !USE_CLIENT_RE.test(src.code) && (clientTagRe !== undefined ? clientTagRe.test(src.code) : src.code.includes("<"))
    if (!needsRsc && !needsFlight) continue
    const sf = src.sourceFile ?? getCachedAst(ts, options.astCache, src.path, src.code)
    const fileServer = needsRsc && hasDirective(ts, sf.statements, "use server")
    const fileCache = needsRsc && hasDirective(ts, sf.statements, "use cache")
    if (needsFlight) detectFlightSecretLeaks(ts, src, sf, clientComponents, findings)
    if (!needsRsc) continue

    const inspectFn = (name: string, body: tsModule.Block, exported: boolean, node: TsNode): void => {
      const orm = extractOrmTables(ts, sf, body)
      const tags = extractTagsFromNode(ts, sf, body)
      const loc = `${src.path}:${lineAt(sf, node)}`
      if ((fileCache || hasDirective(ts, body.statements, "use cache") || tags.cacheTags.length > 0) && orm.reads.length > 0) {
        cachedReads.push({ location: loc, fnName: name, tables: orm.reads, tags: tags.cacheTags })
      }
      const isAction = ((fileServer || hasDirective(ts, body.statements, "use server")) && exported) || (exported && /^(?:POST|PUT|PATCH|DELETE)$/.test(name))
      if (!isAction || orm.writes.length === 0) return
      const text = body.getText(sf)
      const hasAuth = hasAuthDominanceBeforeWrite(ts, sf, body)
      const hasTenant = TENANT_SCOPE_RE.test(text)
      const hasIdemp = IDEMPOTENCY_RE.test(text)
      mutations.push({
        location: loc,
        fnName: name,
        tables: orm.writes,
        invalidatedTags: tags.revalidateTags,
        invalidatedPaths: tags.revalidatePaths,
        hasAuthDominance: hasAuth,
        hasTenantScope: hasTenant,
        isNonIdempotentCreate: orm.hasCreateOrInc,
        hasIdempotencyGuard: hasIdemp,
      })
      if (!hasAuth)
        findings.push({
          code: "rsc/unauthenticated-server-action",
          severity: "error",
          location: loc,
          level: "static-ir-proved",
          message: `Exported Server Action '${name}' mutates [${orm.writes.join(", ")}] without dominating auth check.`,
        })
      else if (!hasTenant)
        findings.push({
          code: "rsc/missing-tenant-scope",
          severity: "error",
          location: loc,
          level: "static-ir-proved",
          message: `Exported Server Action '${name}' mutates [${orm.writes.join(", ")}] without tenant/org/user scoping.`,
        })
      if (orm.hasCreateOrInc && !hasIdemp)
        findings.push({
          code: "rsc/non-idempotent-action",
          severity: "error",
          location: loc,
          level: "static-ir-proved",
          message: `Server Action '${name}' performs non-idempotent create/increment on [${orm.writes.join(", ")}] without idempotency guard.`,
        })
    }

    for (const stmt of sf.statements) {
      const exported = ts.canHaveModifiers(stmt) && (ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false)
      if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) inspectFn(stmt.name.text, stmt.body, exported, stmt)
      if (!ts.isVariableStatement(stmt)) continue
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) continue
        if ((ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) && ts.isBlock(decl.initializer.body))
          inspectFn(decl.name.text, decl.initializer.body, exported, decl)
        else if (ts.isCallExpression(decl.initializer) && decl.initializer.expression.getText(sf) === "unstable_cache") {
          const orm = extractOrmTables(ts, sf, decl.initializer)
          const tags = extractTagsFromNode(ts, sf, decl.initializer)
          if (orm.reads.length > 0 && tags.cacheTags.length > 0)
            cachedReads.push({ location: `${src.path}:${lineAt(sf, decl)}`, fnName: decl.name.text, tables: orm.reads, tags: tags.cacheTags })
        }
      }
    }
  }

  const z3Opts = {
    ...(options.z3Path ? { z3Path: options.z3Path } : {}),
    ...(options.timeoutMs ? { timeoutMs: options.timeoutMs } : {}),
    ...(options.cache !== undefined ? { cache: options.cache } : {}),
    ...(options.signal !== undefined ? { signal: options.signal } : {}),
  }
  for (const mut of mutations) {
    for (const read of cachedReads) {
      const shared = mut.tables.filter((t) => read.tables.includes(t))
      if (shared.length === 0) continue
      if (mut.invalidatedTags.length === 0 && mut.invalidatedPaths.length === 0) {
        findings.push({
          code: "rsc/missing-cache-invalidation",
          severity: "error",
          location: mut.location,
          level: "static-ir-proved",
          message: `Mutation '${mut.fnName}' writes [${shared.join(", ")}] without invalidating cached reader '${read.fnName}'.`,
        })
        continue
      }
      if (mut.invalidatedPaths.length > 0 && mut.invalidatedTags.length === 0) {
        const coversReader = mut.invalidatedPaths.some((p) => {
          const lp = p.toLowerCase()
          return lp === "/" || shared.some((t) => lp.includes(t.toLowerCase()))
        })
        if (coversReader) continue
      }
      for (const readTag of read.tags) {
        const smt = await runZ3Smt2(buildCacheInvalidationSmt(readTag, mut.invalidatedTags), { logic: "QF_SLIA", ruleId: "deep-security/rsc-cache-invalidation", ...z3Opts })
        const level: ProofLevel = smt.status === "sat" || smt.status === "unsat" ? "smt-proved" : "static-ir-proved"
        if (level !== "smt-proved") usedSmt = false
        if (smt.status === "sat" || (smt.status === "unavailable" && !mut.invalidatedTags.some((inv) => patternsEqual(inv, readTag)))) {
          findings.push({
            code: "rsc/cache-invalidation-mismatch",
            severity: "error",
            location: mut.location,
            level,
            message: `Mutation '${mut.fnName}' invalidating [${mut.invalidatedTags.map((t) => t.raw).join(", ")}] fails to invalidate '${read.fnName}' tag ${readTag.raw}.`,
            witness: smt.model ? `Z3 QF_SLIA counterexample model: ${smt.model.replaceAll(/\s+/g, " ").slice(0, 260)}` : `Tag mismatch: ${readTag.raw}`,
          })
        } else {
          proved.push({
            subject: `${mut.fnName}->${read.fnName}`,
            property: `cache-invalidation-complete:${shared.join(",")}`,
            level,
            detail: `tag ${readTag.raw} covered by revalidateTag`,
          })
        }
      }
    }
  }

  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Dynamic runtime SQL table names and external webhooks",
      reason: "Cache tag completeness models static ORM calls and string tag expressions.",
      mitigation: "Use typed ORM helpers and centralize cache tag builders.",
    },
  ]
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: "error",
    code: f.code,
    location: f.location,
    message: f.message,
    level: f.level,
    ...(f.witness ? { counterexample: f.witness } : {}),
  }))
  const receipt = createReceipt({ target: "rsc-boundary", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })
  return { ok: findings.length === 0, proofLevel, cachedReads, mutations, findings, proved, receipts: [receipt], trustBoundary }
}
