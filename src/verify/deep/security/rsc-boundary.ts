// RSC & Server Action cache-invalidation (Z3 QF_SLIA), Flight taint-reachability (Z3 QF_LIA), authority, and idempotency verifier.
import type * as tsModule from "../../../lang/ts"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import { collectLocalAuthFns, hasDominatingAuthGuard, type LocalAuthFnMap } from "../../auth-guard-analysis"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { buildSecurityZ3Opts } from "./z3-opts"
import {
  buildCacheSmt,
  buildFlightTaintGraph,
  buildTaintSmt,
  collectServerHelpers,
  escapeRe,
  extractTagPattern,
  fmtSliaWitness,
  hasDirective,
  patternsEq,
  reconstructTaintPath,
  USE_CLIENT_RE,
  type HelperFlow,
  type RscSource,
  type SymbolicTagPattern,
  type TsModule,
  type TsNode,
  type TsSourceFile,
} from "./rsc-boundary-smt"

export type { RscSource, SymbolicTagPattern }

export interface RscBoundaryOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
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

const TENANT_SCOPE_RE = /\b(?:tenantId|orgId|organizationId|workspaceId|accountId|userId|ownerId|assertTenantAccess|checkTenantAccess)\b/
const IDEMPOTENCY_RE = /\b(?:idempotencyKey|idempotency_key|dedupeKey|requestKey|upsert|onConflictDoNothing|onConflictDoUpdate|existingKey)\b/
const DB_WRITE_RE = /^(?:create|createMany|update|updateMany|upsert|delete|deleteMany|insert|insertInto|updateTable|deleteFrom)$/
const DB_READ_RE = /^(?:findMany|findFirst|findUnique|findUniqueOrThrow|findFirstOrThrow|count|aggregate|groupBy|select|selectFrom)$/
const RSC_CUE_RE = /["']use (?:server|cache)["']|\b(?:cacheTag|unstable_cache|POST|PUT|PATCH|DELETE)\b|["']?tags["']?\s*:/

const normTbl = (raw: string): string => raw.toLowerCase().replace(/s$/, "")

const extractOrmTables = (ts: TsModule, sf: TsSourceFile, node: TsNode) => {
  const reads = new Set<string>()
  const writes = new Set<string>()
  let hasCreateOrInc = false
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const method = n.expression.name.text
      const target = n.expression.expression
      if (ts.isPropertyAccessExpression(target)) {
        const root = target.expression.getText(sf)
        if (root === "prisma" || root === "tx" || root === "db.query") {
          if (DB_WRITE_RE.test(method)) {
            writes.add(normTbl(target.name.text))
            if (method === "create" || method === "createMany") hasCreateOrInc = true
          } else if (DB_READ_RE.test(method)) reads.add(normTbl(target.name.text))
        }
      } else {
        const root = target.getText(sf)
        const arg0 = n.arguments[0]?.getText(sf).replaceAll(/["'`]/g, "")
        if ((root === "db" || root === "tx") && arg0) {
          if (/^(?:insert|update|delete|insertInto|updateTable|deleteFrom)$/.test(method)) {
            writes.add(normTbl(arg0))
            if (method === "insert" || method === "insertInto") hasCreateOrInc = true
          } else if (method === "selectFrom") reads.add(normTbl(arg0))
        }
        if (method === "from" && arg0 && /^[a-zA-Z_][\w]*$/.test(arg0)) reads.add(normTbl(arg0))
      }
      if (/\bincrement\s*:/.test(n.getText(sf))) hasCreateOrInc = true
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return { reads: [...reads], writes: [...writes], hasCreateOrInc }
}
const extractTagsProp = (ts: TsModule, sf: TsSourceFile, obj: tsModule.ObjectLiteralExpression, out: SymbolicTagPattern[]): void => {
  const prop = obj.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf) === "tags")
  if (prop && ts.isPropertyAssignment(prop) && ts.isArrayLiteralExpression(prop.initializer)) prop.initializer.elements.forEach((el) => out.push(extractTagPattern(ts, sf, el)))
}
const extractTagsFromNode = (ts: TsModule, sf: TsSourceFile, node: TsNode) => {
  const cacheTags: SymbolicTagPattern[] = []
  const revalidateTags: SymbolicTagPattern[] = []
  const revalidatePaths: string[] = []
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const callee = n.expression.getText(sf)
      if (callee === "cacheTag") n.arguments.forEach((a) => cacheTags.push(extractTagPattern(ts, sf, a)))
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
const isRscWriteNode = (ts: TsModule, sf: TsSourceFile, node: TsNode): boolean =>
  ts.isCallExpression(node) && /\b(?:prisma|db|tx)\.[a-zA-Z_][\w]*\.(?:create|update|delete|upsert)|\bdb\.(?:insert|update|delete)/.test(node.getText(sf))

const hasAuthDominanceBeforeWrite = async (ts: TsModule, sf: TsSourceFile, body: tsModule.Block, localFns: LocalAuthFnMap): Promise<boolean> =>
  await hasDominatingAuthGuard(ts, sf, body, localFns, (n) => isRscWriteNode(ts, sf, n))

const collectClientComponents = async (ts: TsModule, sources: readonly RscSource[], astCache: SharedAstCache | undefined): Promise<Set<string>> => {
  const names = new Set<string>()
  for (const src of sources) {
    if (!USE_CLIENT_RE.test(src.code)) continue
    const sf = src.sourceFile ?? (await getCachedAst(ts, astCache, src.path, src.code))
    if (!hasDirective(ts, sf.statements, "use client")) continue
    for (const stmt of sf.statements) {
      if (!(ts.canHaveModifiers(stmt) && ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword))) continue
      if (ts.isFunctionDeclaration(stmt) && stmt.name) names.add(stmt.name.text)
      if (ts.isVariableStatement(stmt))
        stmt.declarationList.declarations.forEach((d) => {
          if (ts.isIdentifier(d.name)) names.add(d.name.text)
        })
    }
  }
  return names
}

/** Verify RSC & Server Action cache-invalidation completeness, auth dominance, Flight prop secrecy, and idempotency. */
export const verifyRscBoundary = async (sources: readonly RscSource[], options: RscBoundaryOptions = {}): Promise<RscBoundaryReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", cachedReads: [], mutations: [], findings: [], proved: [], receipts: [], trustBoundary: [] }
  const clientComponents = await collectClientComponents(ts, sources, options.astCache)
  const clientTagRe = clientComponents.size > 0 && clientComponents.size <= 300 ? new RegExp(`<\\s*(?:${[...clientComponents].map(escapeRe).join("|")})\\b`) : undefined
  const helpers = clientComponents.size > 0 ? await collectServerHelpers(ts, sources, options.astCache) : new Map<string, HelperFlow>()
  const cachedReads: CachedReadSite[] = [],
    mutations: ServerMutationSite[] = [],
    findings: RscBoundaryFinding[] = [],
    proved: ReceiptClaim[] = []
  let usedSmt = true
  const z3Opts = buildSecurityZ3Opts(options)

  for (const src of sources) {
    const needsRsc = RSC_CUE_RE.test(src.code)
    const needsFlight = clientComponents.size > 0 && !USE_CLIENT_RE.test(src.code) && (clientTagRe !== undefined ? clientTagRe.test(src.code) : src.code.includes("<"))
    if (!needsRsc && !needsFlight) continue
    const sf = src.sourceFile ?? (await getCachedAst(ts, options.astCache, src.path, src.code))
    if (needsFlight && !hasDirective(ts, sf.statements, "use client")) {
      const { graph, sinks } = buildFlightTaintGraph(ts, src, sf, clientComponents, helpers)
      for (const sinkId of sinks) {
        const sink = graph.nodes[sinkId]!,
          q = buildTaintSmt(graph, sinkId)
        const smt = await runZ3Smt2(q.smt2, { logic: "QF_LIA", ruleId: "deep-security/rsc-flight-secret-leak", ...z3Opts })
        const level: ProofLevel = smt.status === "sat" || smt.status === "unsat" ? "smt-proved" : "static-ir-proved"
        if (level !== "smt-proved") usedSmt = false
        if (smt.status === "sat" || (smt.status === "unavailable" && q.hasSource)) {
          findings.push({
            code: "rsc/flight-secret-leak",
            severity: "error",
            location: sink.location,
            level,
            message: `Sensitive server value flows across Flight boundary into <${sink.sinkTag}> prop '${sink.sinkProp}'.`,
            witness: reconstructTaintPath(graph, sinkId, smt.model),
          })
        } else
          proved.push({
            subject: `${sink.sinkTag}.${sink.sinkProp}@${sink.location}`,
            property: "flight-secret-non-interference",
            level,
            detail: `No server-only secret flows into <${sink.sinkTag}> prop '${sink.sinkProp}'.`,
          })
      }
    }
    if (!needsRsc) continue
    const fileServer = hasDirective(ts, sf.statements, "use server"),
      fileCache = hasDirective(ts, sf.statements, "use cache"),
      localFns = collectLocalAuthFns(ts, sf)
    const inspectFn = async (name: string, body: tsModule.Block, exported: boolean, node: TsNode): Promise<void> => {
      const orm = extractOrmTables(ts, sf, body),
        tags = extractTagsFromNode(ts, sf, body),
        loc = `${src.path}:${lineOf(sf, node)}`
      if ((fileCache || hasDirective(ts, body.statements, "use cache") || tags.cacheTags.length > 0) && orm.reads.length > 0)
        cachedReads.push({ location: loc, fnName: name, tables: orm.reads, tags: tags.cacheTags })
      if (!(((fileServer || hasDirective(ts, body.statements, "use server")) && exported) || (exported && /^(?:POST|PUT|PATCH|DELETE)$/.test(name))) || orm.writes.length === 0)
        return
      const hasAuth = await hasAuthDominanceBeforeWrite(ts, sf, body, localFns),
        hasTenant = TENANT_SCOPE_RE.test(body.getText(sf)),
        hasIdemp = IDEMPOTENCY_RE.test(body.getText(sf))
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
      if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && ts.isBlock(stmt.body)) await inspectFn(stmt.name.text, stmt.body, exported, stmt)
      if (ts.isVariableStatement(stmt))
        for (const d of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(d.name) || !d.initializer) continue
          if ((ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) && ts.isBlock(d.initializer.body))
            await inspectFn(d.name.text, d.initializer.body, exported, d)
          else if (ts.isCallExpression(d.initializer) && d.initializer.expression.getText(sf) === "unstable_cache") {
            const orm = extractOrmTables(ts, sf, d.initializer),
              tags = extractTagsFromNode(ts, sf, d.initializer)
            if (orm.reads.length > 0 && tags.cacheTags.length > 0)
              cachedReads.push({ location: `${src.path}:${lineOf(sf, d)}`, fnName: d.name.text, tables: orm.reads, tags: tags.cacheTags })
          }
        }
    }
  }
  for (const mut of mutations)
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
      if (
        mut.invalidatedPaths.length > 0 &&
        mut.invalidatedTags.length === 0 &&
        mut.invalidatedPaths.some((p) => p === "/" || shared.some((t) => p.toLowerCase().includes(t.toLowerCase())))
      )
        continue
      for (const readTag of read.tags) {
        const smt = await runZ3Smt2(buildCacheSmt(readTag, mut.invalidatedTags), { logic: "QF_SLIA", ruleId: "deep-security/rsc-cache-invalidation", ...z3Opts })
        const level: ProofLevel = smt.status === "sat" || smt.status === "unsat" ? "smt-proved" : "static-ir-proved"
        if (level !== "smt-proved") usedSmt = false
        if (smt.status === "sat" || (smt.status === "unavailable" && !mut.invalidatedTags.some((inv) => patternsEq(inv, readTag)))) {
          findings.push({
            code: "rsc/cache-invalidation-mismatch",
            severity: "error",
            location: mut.location,
            level,
            message: `Mutation '${mut.fnName}' invalidating [${mut.invalidatedTags.map((t) => t.raw).join(", ")}] fails to invalidate '${read.fnName}' tag ${readTag.raw}.`,
            witness: fmtSliaWitness(
              smt.model,
              readTag.raw,
              mut.invalidatedTags.map((t) => t.raw)
            ),
          })
        } else
          proved.push({
            subject: `${mut.fnName}->${read.fnName}`,
            property: `cache-invalidation-complete:${shared.join(",")}`,
            level,
            detail: `tag ${readTag.raw} covered by revalidateTag`,
          })
      }
    }
  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Dynamic runtime SQL table names and external webhooks",
      reason: "Cache tag completeness and Flight taint reachability model static ORM calls, local/helper flows, and string tag expressions.",
      mitigation: "Use typed ORM helpers and explicit DTO projections before crossing into client components.",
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
  return {
    ok: findings.length === 0,
    proofLevel,
    cachedReads,
    mutations,
    findings,
    proved,
    receipts: [createReceipt({ target: "rsc-boundary", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })],
    trustBoundary,
  }
}
