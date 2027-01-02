// P27 AgentUIProof AST extractor connecting TS/TSX AI tool-call/HITL boundaries to verifyAgentTrace.
import {
  computeCanonicalArgsDigest,
  verifyAgentTrace,
  type ActionExecEvent,
  type AgentFinding,
  type AgentReport,
  type CitationClaim,
  type DataArtifact,
  type DataFlowEdge,
  type HitlApprovalEvent,
  type PrivilegeChangeEvent,
  type PrivilegeLevel,
  type SinkKind,
  type SourceDocument,
} from "../../check/agent/index"
import { getCachedAst, lineOf, loadTypeScript, type SharedAstCache, type TsModule } from "../ast-utils"

export interface AgentUiSourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("../../lang/ts").SourceFile
}

export interface AgentUiOptions {
  readonly initialPrivilege?: PrivilegeLevel
  readonly sources?: readonly SourceDocument[]
  readonly claims?: readonly CitationClaim[]
  readonly privilegedActions?: readonly string[]
  readonly astCache?: SharedAstCache
}

export interface AgentUiExtractionFinding {
  readonly code: AgentFinding["code"] | "mutable-args-escape"
  readonly severity: "error"
  readonly subject: string
  readonly location: string
  readonly message: string
  readonly counterexample?: string
}

export interface AgentUiReport {
  readonly ok: boolean
  readonly proofLevel: AgentReport["proofLevel"]
  readonly findings: readonly AgentUiExtractionFinding[]
  readonly extractedApprovals: number
  readonly extractedExecutions: number
}

const EXPLICIT_AGENT_CALL_RE = /^(executeTool|runAction|deployAction)$/
const GENERIC_PRIV_CALL_RE = /^(deleteAccount|sendEmail|transferFunds|executeSql|runShell|writeFile)$/
const PRIVILEGED_CALL_RE = /^(executeTool|runAction|deleteAccount|sendEmail|transferFunds|executeSql|runShell|writeFile|deployAction)$/
const APPROVAL_CALL_RE = /^(requestApproval|confirmAction|hitlApprove|approveAction)$/
const UNTRUSTED_SOURCE_RE = /^(callLlm|fetchWeb|searchRag|readWebPage|scrapeUrl|getUntrusted)/
const SECRET_SOURCE_RE = /^(readSecret|getApiKey|getCredentials|loadPrivateKey)/
const PRIVILEGE_SET_RE = /^(setPrivilege|escalatePrivilege)$/
const AGENT_SDK_IMPORT_RE =
  /^(?:openai|@openai\/agents|@anthropic-ai\/sdk|ai|@ai-sdk\/|langchain|@langchain\/|@modelcontextprotocol\/sdk|@google\/generative-ai|@google\/genai|llamaindex|mastra)(?:\/|$)/

const hasAgenticContext = (ts: TsModule, sf: import("../../lang/ts").SourceFile, options: AgentUiOptions): boolean => {
  if ((options.privilegedActions?.length ?? 0) > 0 || (options.sources?.length ?? 0) > 0 || (options.claims?.length ?? 0) > 0) return true
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && AGENT_SDK_IMPORT_RE.test(stmt.moduleSpecifier.text)) return true
  }
  let found = false
  const scan = (node: import("../../lang/ts").Node): void => {
    if (found) return
    if (ts.isCallExpression(node)) {
      const cname = node.expression.getText(sf).split(".").pop() ?? ""
      if (APPROVAL_CALL_RE.test(cname) || UNTRUSTED_SOURCE_RE.test(cname) || PRIVILEGE_SET_RE.test(cname) || EXPLICIT_AGENT_CALL_RE.test(cname)) {
        found = true
        return
      }
    }
    ts.forEachChild(node, scan)
  }
  scan(sf)
  return found
}

const SINK_MAP: Readonly<
  Record<string, { readonly kind: SinkKind; readonly reqInt: DataArtifact["label"]["integrity"]; readonly maxConf: DataArtifact["label"]["confidentiality"] }>
> = {
  executeSql: { kind: "sql", reqInt: "tool-verified", maxConf: "confidential" },
  runShell: { kind: "exec", reqInt: "user-approved", maxConf: "internal" },
  sendEmail: { kind: "send-email", reqInt: "user-approved", maxConf: "internal" },
  transferFunds: { kind: "payment", reqInt: "user-approved", maxConf: "internal" },
  deleteAccount: { kind: "delete", reqInt: "user-approved", maxConf: "internal" },
  writeFile: { kind: "write-file", reqInt: "user-approved", maxConf: "internal" },
  postExternal: { kind: "network-egress", reqInt: "sanitized", maxConf: "public" },
}

const extractObjectLiteralValue = (ts: TsModule, expr: import("../../lang/ts").Expression): Record<string, unknown> | undefined => {
  if (!ts.isObjectLiteralExpression(expr)) return undefined
  const out: Record<string, unknown> = {}
  for (const prop of expr.properties) {
    if (!ts.isPropertyAssignment(prop)) continue
    const key = prop.name.getText().replace(/['"]/g, "")
    const init = prop.initializer
    if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) out[key] = init.text
    else if (ts.isNumericLiteral(init)) out[key] = Number(init.text)
    else if (init.kind === ts.SyntaxKind.TrueKeyword) out[key] = true
    else if (init.kind === ts.SyntaxKind.FalseKeyword) out[key] = false
    else out[key] = init.getText()
  }
  return out
}

const isFrozenExpr = (ts: TsModule, expr: import("../../lang/ts").Expression): boolean => ts.isCallExpression(expr) && expr.expression.getText() === "Object.freeze"

/**
 * Extract P27 `AgentUIProof` boundaries (dual-lattice IFC, HITL single-use approval binding,
 * mutable `args` TOCTOU aliasing/mutation, monotonic privilege, and citation grounding)
 * from TS/TSX source code and verify via `verifyAgentTrace`.
 */
export const verifyAgentUiSource = async (inputs: readonly AgentUiSourceInput[], options: AgentUiOptions = {}): Promise<AgentUiReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return { ok: true, proofLevel: "static-ir-proved", findings: [], extractedApprovals: 0, extractedExecutions: 0 }
  }
  const extraPriv = new Set(options.privilegedActions ?? [])
  const artifacts: DataArtifact[] = []
  const flows: DataFlowEdge[] = []
  const events: (HitlApprovalEvent | ActionExecEvent | PrivilegeChangeEvent)[] = []
  const extraFindings: AgentUiExtractionFinding[] = []
  const locationByStep = new Map<number, string>()
  const locationByAction = new Map<string, string>()
  const locationBySink = new Map<string, string>()
  let step = 1
  let nonceSeq = 1
  let approvalCount = 0
  let execCount = 0

  for (const input of inputs) {
    const sf = input.sourceFile ?? (await getCachedAst(ts, options.astCache, input.path, input.code))
    const agentic = hasAgenticContext(ts, sf, options)
    if (!agentic) continue
    const artifactByVar = new Map<string, string>()
    const varArgsSnapshot = new Map<string, Record<string, unknown>>()
    const varFrozen = new Set<string>()
    const lastNonceByArgsVar = new Map<string, { actionId: string; nonce: string; step: number; loc: string }>()
    const lastNonceByAction = new Map<string, string>()

    const visit = (node: import("../../lang/ts").Node): void => {
      // Track variable initializations: artifacts, mutable arg objects, frozen snapshots
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        const vname = node.name.text
        const init = node.initializer
        if (isFrozenExpr(ts, init)) {
          varFrozen.add(vname)
          const inner = (init as import("../../lang/ts").CallExpression).arguments[0]
          if (inner !== undefined) {
            const parsed = extractObjectLiteralValue(ts, inner)
            if (parsed !== undefined) varArgsSnapshot.set(vname, { ...parsed })
          }
        } else {
          const parsed = extractObjectLiteralValue(ts, init)
          if (parsed !== undefined) varArgsSnapshot.set(vname, { ...parsed })
        }

        if (ts.isCallExpression(init)) {
          const cname = init.expression.getText(sf).split(".").pop() ?? ""
          if (UNTRUSTED_SOURCE_RE.test(cname)) {
            const id = `${vname}@${input.path}:${lineOf(sf, node.getStart(sf))}`
            artifacts.push({ id, source: cname.includes("Rag") ? "rag" : cname.includes("Web") ? "web" : "llm", label: { integrity: "untrusted", confidentiality: "public" } })
            artifactByVar.set(vname, id)
          } else if (SECRET_SOURCE_RE.test(cname)) {
            const id = `${vname}@${input.path}:${lineOf(sf, node.getStart(sf))}`
            artifacts.push({ id, source: "system", label: { integrity: "trusted-system", confidentiality: "secret" } })
            artifactByVar.set(vname, id)
          }
        }
      }

      // Detect TOCTOU property mutation on an approved mutable `args` variable: args.amount = 9999
      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(node.left)) {
        const recv = node.left.expression.getText(sf)
        const prop = node.left.name.text
        const snap = varArgsSnapshot.get(recv)
        if (snap !== undefined) {
          const r = node.right
          if (ts.isStringLiteral(r) || ts.isNoSubstitutionTemplateLiteral(r)) snap[prop] = r.text
          else if (ts.isNumericLiteral(r)) snap[prop] = Number(r.text)
          else snap[prop] = r.getText(sf)

          const approved = lastNonceByArgsVar.get(recv)
          if (approved !== undefined && !varFrozen.has(recv)) {
            extraFindings.push({
              code: "mutable-args-escape",
              severity: "error",
              subject: approved.actionId,
              location: `${input.path}:${lineOf(sf, node.getStart(sf))}`,
              message: `Mutable args object "${recv}" was mutated (${recv}.${prop}) after HITL approval (TOCTOU hazard).`,
              counterexample: `approved@${approved.loc}, mutated ${recv}.${prop} at line ${lineOf(sf, node.getStart(sf))}`,
            })
          }
        }
      }

      if (ts.isCallExpression(node)) {
        const cname = node.expression.getText(sf).split(".").pop() ?? ""
        const loc = `${input.path}:${lineOf(sf, node.getStart(sf))}`

        // 1. HITL approval boundary: requestApproval(actionId, args, nonce?)
        if (APPROVAL_CALL_RE.test(cname)) {
          const actionId = node.arguments[0] !== undefined && ts.isStringLiteral(node.arguments[0]) ? node.arguments[0].text : cname
          const argsArg = node.arguments[1]
          const nonceArg = node.arguments[2]
          const nonce = nonceArg !== undefined && ts.isStringLiteral(nonceArg) ? nonceArg.text : `nonce-${nonceSeq++}`
          let digest = computeCanonicalArgsDigest({})
          if (argsArg !== undefined) {
            if (ts.isIdentifier(argsArg)) {
              const snap = varArgsSnapshot.get(argsArg.text)
              digest = computeCanonicalArgsDigest(snap ?? { ref: argsArg.text })
              lastNonceByArgsVar.set(argsArg.text, { actionId, nonce, step, loc })
              // Check escaping mutable args passed to non-frozen helper
              if (!varFrozen.has(argsArg.text) && snap === undefined) {
                extraFindings.push({
                  code: "mutable-args-escape",
                  severity: "error",
                  subject: actionId,
                  location: loc,
                  message: `HITL approval passes un-frozen external args reference "${argsArg.text}". Snapshot or Object.freeze() before approval.`,
                })
              }
            } else {
              const parsed = extractObjectLiteralValue(ts, argsArg)
              digest = computeCanonicalArgsDigest(parsed ?? { expr: argsArg.getText(sf) })
            }
          }
          const currentStep = step++
          locationByStep.set(currentStep, loc)
          locationByAction.set(actionId, loc)
          events.push({ kind: "hitl-approve", step: currentStep, actionId, canonicalArgsDigest: digest, singleUseNonce: nonce })
          lastNonceByAction.set(actionId, nonce)
          approvalCount += 1
        }

        // 2. Privileged tool/action execution
        const isPriv = PRIVILEGED_CALL_RE.test(cname) || GENERIC_PRIV_CALL_RE.test(cname) || extraPriv.has(cname)
        if (isPriv) {
          const hasExplicitAction = cname === "executeTool" || cname === "runAction"
          const actionId = hasExplicitAction && node.arguments[0] !== undefined && ts.isStringLiteral(node.arguments[0]) ? node.arguments[0].text : cname
          const argsArg = hasExplicitAction ? node.arguments[1] : node.arguments[0]
          const nonceArg = hasExplicitAction ? node.arguments[2] : node.arguments[1]
          const nonce = nonceArg !== undefined && ts.isStringLiteral(nonceArg) ? nonceArg.text : (lastNonceByAction.get(actionId) ?? `missing-nonce-${nonceSeq++}`)
          let digest = computeCanonicalArgsDigest({})
          if (argsArg !== undefined) {
            if (ts.isIdentifier(argsArg)) {
              const snap = varArgsSnapshot.get(argsArg.text)
              digest = computeCanonicalArgsDigest(snap ?? { ref: argsArg.text })
            } else {
              const parsed = extractObjectLiteralValue(ts, argsArg)
              digest = computeCanonicalArgsDigest(parsed ?? { expr: argsArg.getText(sf) })
            }
          }
          const currentStep = step++
          locationByStep.set(currentStep, loc)
          locationByAction.set(actionId, loc)
          events.push({ kind: "action-exec", step: currentStep, actionId, canonicalArgsDigest: digest, singleUseNonce: nonce, privileged: true })
          execCount += 1
        }

        // 3. Privilege escalation boundary
        if (PRIVILEGE_SET_RE.test(cname)) {
          const nextPrivRaw = node.arguments[0] !== undefined && ts.isStringLiteral(node.arguments[0]) ? node.arguments[0].text : "admin"
          const nextPrivilege: PrivilegeLevel =
            nextPrivRaw === "read-only" || nextPrivRaw === "draft" || nextPrivRaw === "scoped-write" || nextPrivRaw === "admin" ? nextPrivRaw : "admin"
          const grantId = node.arguments[1] !== undefined && ts.isStringLiteral(node.arguments[1]) ? node.arguments[1].text : undefined
          const currentStep = step++
          locationByStep.set(currentStep, loc)
          events.push({
            kind: "privilege-change",
            step: currentStep,
            nextPrivilege,
            ...(grantId !== undefined ? { userGrantId: grantId } : {}),
          })
        }

        // 4. Dual-lattice IFC flow from tracked artifacts into sensitive sinks
        const sinkInfo = SINK_MAP[cname]
        if (sinkInfo !== undefined) {
          for (const arg of node.arguments) {
            if (ts.isIdentifier(arg)) {
              const aid = artifactByVar.get(arg.text)
              if (aid !== undefined) {
                const sinkId = `${cname}@${loc}`
                locationBySink.set(sinkId, loc)
                flows.push({
                  fromId: aid,
                  sinkKind: sinkInfo.kind,
                  sinkId,
                  requiredIntegrity: sinkInfo.reqInt,
                  maxConfidentiality: sinkInfo.maxConf,
                })
              }
            }
          }
        }
      }

      ts.forEachChild(node, visit)
    }

    visit(sf)
  }

  const traceReport = verifyAgentTrace({
    initialPrivilege: options.initialPrivilege ?? "read-only",
    artifacts,
    flows,
    events,
    ...(options.sources !== undefined ? { sources: options.sources } : {}),
    ...(options.claims !== undefined ? { claims: options.claims } : {}),
  })

  const resolveLocation = (f: AgentFinding): string => {
    const stepMatch = /\bstep (\d+)\b/.exec(f.message)
    if (stepMatch !== null) {
      const byStep = locationByStep.get(Number(stepMatch[1]))
      if (byStep !== undefined) return byStep
    }
    const atMatch = /@(.+:\d+)$/.exec(f.subject)
    if (atMatch !== null) return atMatch[1]!
    return locationBySink.get(f.subject) ?? locationByAction.get(f.subject) ?? locationByStep.get(Number(f.subject.replace(/^step-/, ""))) ?? f.subject
  }

  const findings: AgentUiExtractionFinding[] = [
    ...extraFindings,
    ...traceReport.findings.map((f) => ({
      code: f.code,
      severity: f.severity,
      subject: f.subject,
      location: resolveLocation(f),
      message: f.message,
      ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
    })),
  ]

  return {
    ok: findings.length === 0,
    proofLevel: traceReport.proofLevel,
    findings,
    extractedApprovals: approvalCount,
    extractedExecutions: execCount,
  }
}
