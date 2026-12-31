// lemmascript-exempt(io-adapter): Exception-aware resource typestate, Transferable detach ownership, and SharedArrayBuffer JSMM verifier.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsStatement = import("typescript").Statement
type TsExpression = import("typescript").Expression

export interface ResourceTypestateInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly isWorker?: boolean
}

export type ResourceTypestateFindingCode =
  | "resource-leak-early-return"
  | "resource-leak-throw-path"
  | "resource-leak-missing-cleanup"
  | "resource-leak-use-effect"
  | "transferable-use-after-detach"
  | "sab-wait-on-main-thread"
  | "sab-non-atomic-shared-write"

export interface ResourceTypestateFinding {
  readonly code: ResourceTypestateFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly resource: string
  readonly message: string
  readonly counterexample?: string
}

export interface ResourceTypestateReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly ResourceTypestateFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

type ResourceKind = "objectURL" | "observer" | "mediaStream" | "mediaTrack" | "gpuResource" | "audioContext" | "socket" | "streamReader"
interface ResourceEntry {
  readonly kind: ResourceKind
  readonly line: number
  readonly derivedFrom?: string
  released: boolean
  returnedOrEscaped: boolean
}
interface TransferEntry {
  readonly line: number
  detached: boolean
  detachedAtLine?: number
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Dynamic aliasing and cross-module resource lifetimes",
    reason: "Intra-module exception-aware typestate tracks local bindings, derived tracks, and local helper summaries.",
    mitigation: "Avoid escaping unowned handles through untyped collections or global singletons.",
  },
]

const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const detectAcquire = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): ResourceKind | undefined => {
  const inner = ts.isAwaitExpression(expr) ? expr.expression : expr
  if (ts.isCallExpression(inner) && ts.isPropertyAccessExpression(inner.expression)) {
    const obj = inner.expression.expression.getText(sf)
    const m = inner.expression.name.text
    if (obj === "URL" && m === "createObjectURL") return "objectURL"
    if (m === "getUserMedia" || m === "getDisplayMedia") return "mediaStream"
    if (m === "createBuffer" || m === "createTexture") return "gpuResource"
    if (m === "getReader") return "streamReader"
  }
  if (ts.isNewExpression(inner)) {
    const name = inner.expression.getText(sf)
    if (name === "ResizeObserver" || name === "IntersectionObserver" || name === "MutationObserver") return "observer"
    if (name === "AudioContext" || name === "webkitAudioContext") return "audioContext"
    if (name === "WebSocket" || name === "EventSource") return "socket"
  }
  return undefined
}

const isDerivedTracks = (ts: TsModule, expr: TsExpression): string | undefined => {
  if (!ts.isCallExpression(expr) || !ts.isPropertyAccessExpression(expr.expression)) return undefined
  const m = expr.expression.name.text
  return (m === "getTracks" || m === "getVideoTracks" || m === "getAudioTracks") && ts.isIdentifier(expr.expression.expression) ? expr.expression.expression.text : undefined
}

const collectReleasedVars = (ts: TsModule, sf: TsSourceFile, node: TsNode, helperReleases: ReadonlyMap<string, number>): ReadonlySet<string> => {
  const out = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      if (ts.isPropertyAccessExpression(n.expression)) {
        const objText = n.expression.expression.getText(sf)
        const m = n.expression.name.text
        if (objText === "URL" && m === "revokeObjectURL" && n.arguments[0] && ts.isIdentifier(n.arguments[0])) out.add(n.arguments[0].text)
        if ((m === "disconnect" || m === "destroy" || m === "close" || m === "releaseLock" || m === "stop") && ts.isIdentifier(n.expression.expression))
          out.add(n.expression.expression.text)
        if (m === "forEach" && ts.isPropertyAccessExpression(n.expression.expression)) {
          const innerM = n.expression.expression.name.text
          if (
            (innerM === "getTracks" || innerM === "getVideoTracks" || innerM === "getAudioTracks") &&
            ts.isIdentifier(n.expression.expression.expression) &&
            /\.\s*stop\s*\(/.test(n.arguments[0]?.getText(sf) ?? "")
          ) {
            out.add(n.expression.expression.expression.text)
          }
        }
        if (ts.isPropertyAccessExpression(n.expression.expression) && m === "stop" && ts.isIdentifier(n.expression.expression.expression))
          out.add(n.expression.expression.expression.text)
      } else if (ts.isIdentifier(n.expression)) {
        const idx = helperReleases.get(n.expression.text)
        if (idx !== undefined && n.arguments[idx] && ts.isIdentifier(n.arguments[idx]!)) out.add(n.arguments[idx]!.text)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return out
}

const markReleased = (env: Map<string, ResourceEntry>, released: ReadonlySet<string>): void => {
  for (const name of released) {
    const entry = env.get(name)
    if (entry) entry.released = true
    for (const [k, v] of env) {
      if (v.derivedFrom === name || (v.kind === "mediaTrack" && k === name)) {
        v.released = true
        if (v.derivedFrom && env.get(v.derivedFrom)) env.get(v.derivedFrom)!.released = true
      }
    }
  }
}

const cloneEnv = (env: Map<string, ResourceEntry>): Map<string, ResourceEntry> => new Map([...env].map(([k, v]) => [k, { ...v }]))

const hasAwaitOrThrowRisk = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || ts.isFunctionLike(n)) return
    if (ts.isAwaitExpression(n) || ts.isThrowStatement(n)) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

const collectHelperReleases = (ts: TsModule, sf: TsSourceFile): Map<string, number> => {
  const map = new Map<string, number>()
  const inspect = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode): void => {
    params.forEach((p, i) => {
      if (ts.isIdentifier(p.name) && collectReleasedVars(ts, sf, body, new Map()).has(p.name.text)) map.set(name, i)
    })
  }
  ts.forEachChild(sf, (s) => {
    if (ts.isFunctionDeclaration(s) && s.name && s.body) inspect(s.name.text, s.parameters, s.body)
    if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) {
          inspect(d.name.text, d.initializer.parameters, d.initializer.body)
        }
      }
    }
  })
  return map
}

const analyzeResourceBlock = (
  ts: TsModule,
  sf: TsSourceFile,
  stmts: readonly TsStatement[],
  env: Map<string, ResourceEntry>,
  protectedVars: ReadonlySet<string>,
  helperReleases: ReadonlyMap<string, number>,
  findings: ResourceTypestateFinding[],
  inUseEffect: boolean
): { readonly returnedCleanupVars: ReadonlySet<string>; readonly terminated: boolean } => {
  let returnedCleanupVars = new Set<string>()
  let terminated = false
  const emitLeak = (name: string, entry: ResourceEntry, code: ResourceTypestateFindingCode, detail: string): void => {
    if (!findings.some((f) => f.line === entry.line && f.resource === name && f.code === code)) {
      findings.push({ code, severity: "error", line: entry.line, resource: name, message: `${entry.kind} '${name}' acquired at line ${entry.line} leaks: ${detail}` })
    }
  }
  const flagLive = (code: ResourceTypestateFindingCode, detail: string): void => {
    for (const [k, v] of env) if (!v.released && !v.returnedOrEscaped && !protectedVars.has(k)) emitLeak(k, v, code, detail)
  }

  for (const stmt of stmts) {
    if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) continue
        const kind = detectAcquire(ts, sf, decl.initializer)
        if (kind) {
          env.set(decl.name.text, { kind, line: lineOf(sf, decl), released: false, returnedOrEscaped: false })
          continue
        }
        const srcStream = isDerivedTracks(ts, decl.initializer)
        if (srcStream && env.has(srcStream))
          env.set(decl.name.text, { kind: "mediaTrack", line: lineOf(sf, decl), derivedFrom: srcStream, released: false, returnedOrEscaped: false })
        if (ts.isAwaitExpression(decl.initializer)) flagLive("resource-leak-throw-path", `await at line ${lineOf(sf, decl)} may throw before release`)
      }
    } else if (ts.isExpressionStatement(stmt)) {
      markReleased(env, collectReleasedVars(ts, sf, stmt.expression, helperReleases))
      if (hasAwaitOrThrowRisk(ts, stmt.expression)) flagLive("resource-leak-throw-path", `await/throw at line ${lineOf(sf, stmt)} may throw before release`)
    } else if (ts.isTryStatement(stmt)) {
      const localProt = new Set(protectedVars)
      if (stmt.finallyBlock) for (const r of collectReleasedVars(ts, sf, stmt.finallyBlock, helperReleases)) localProt.add(r)
      if (stmt.catchClause) for (const r of collectReleasedVars(ts, sf, stmt.catchClause.block, helperReleases)) localProt.add(r)
      analyzeResourceBlock(ts, sf, stmt.tryBlock.statements, env, localProt, helperReleases, findings, inUseEffect)
      if (stmt.finallyBlock) markReleased(env, collectReleasedVars(ts, sf, stmt.finallyBlock, helperReleases))
    } else if (ts.isIfStatement(stmt)) {
      const thenEnv = cloneEnv(env)
      const elseEnv = cloneEnv(env)
      const thenRes = analyzeResourceBlock(
        ts,
        sf,
        ts.isBlock(stmt.thenStatement) ? stmt.thenStatement.statements : [stmt.thenStatement],
        thenEnv,
        protectedVars,
        helperReleases,
        findings,
        inUseEffect
      )
      const elseRes = stmt.elseStatement
        ? analyzeResourceBlock(
            ts,
            sf,
            ts.isBlock(stmt.elseStatement) ? stmt.elseStatement.statements : [stmt.elseStatement],
            elseEnv,
            protectedVars,
            helperReleases,
            findings,
            inUseEffect
          )
        : { returnedCleanupVars: new Set<string>(), terminated: false }
      for (const [k, v] of env) {
        if (
          (thenRes.terminated || (thenEnv.get(k)?.released ?? false)) &&
          (elseRes.terminated || (elseEnv.get(k)?.released ?? false)) &&
          !(thenRes.terminated && elseRes.terminated)
        )
          v.released = true
      }
    } else if (ts.isReturnStatement(stmt)) {
      terminated = true
      if (stmt.expression && ts.isIdentifier(stmt.expression) && env.get(stmt.expression.text)) env.get(stmt.expression.text)!.returnedOrEscaped = true
      else if (stmt.expression && (ts.isArrowFunction(stmt.expression) || ts.isFunctionExpression(stmt.expression))) {
        returnedCleanupVars = new Set(collectReleasedVars(ts, sf, stmt.expression.body, helperReleases))
        markReleased(env, returnedCleanupVars)
      } else flagLive(inUseEffect ? "resource-leak-use-effect" : "resource-leak-early-return", `early return at line ${lineOf(sf, stmt)} skips release`)
    } else if (ts.isThrowStatement(stmt)) {
      terminated = true
      flagLive("resource-leak-throw-path", `throw at line ${lineOf(sf, stmt)} skips release`)
    }
  }
  return { returnedCleanupVars, terminated }
}

const findDetachedUses = (
  ts: TsModule,
  sf: TsSourceFile,
  stmts: readonly TsStatement[],
  findings: ResourceTypestateFinding[],
  transfers: Map<string, TransferEntry> = new Map()
): void => {
  const checkUse = (n: TsNode): void => {
    if (ts.isIdentifier(n)) {
      const tr = transfers.get(n.text)
      if (!tr?.detached || (ts.isVariableDeclaration(n.parent) && n.parent.name === n)) return
      if (ts.isBinaryExpression(n.parent) && n.parent.left === n && n.parent.operatorToken.kind === ts.SyntaxKind.EqualsToken) return
      const line = lineOf(sf, n)
      if (!findings.some((f) => f.line === line && f.resource === n.text && f.code === "transferable-use-after-detach")) {
        findings.push({
          code: "transferable-use-after-detach",
          severity: "error",
          line,
          resource: n.text,
          message: `Transferable '${n.text}' is used at line ${line} after being detached at line ${tr.detachedAtLine}.`,
          counterexample: `line ${tr.detachedAtLine} transfer -> line ${line} use`,
        })
      }
      return
    }
    ts.forEachChild(n, checkUse)
  }
  const extractTransferList = (call: import("typescript").CallExpression): string[] => {
    const names: string[] = []
    const arg = call.arguments[1]
    if (!arg) return names
    const isPost = ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "postMessage"
    const isClone = ts.isIdentifier(call.expression) && call.expression.text === "structuredClone"
    if (isPost && ts.isArrayLiteralExpression(arg)) for (const el of arg.elements) if (ts.isIdentifier(el)) names.push(el.text)
    if ((isPost || isClone) && ts.isObjectLiteralExpression(arg)) {
      const tp = arg.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf) === "transfer")
      if (tp && ts.isPropertyAssignment(tp) && ts.isArrayLiteralExpression(tp.initializer)) for (const el of tp.initializer.elements) if (ts.isIdentifier(el)) names.push(el.text)
    }
    return names
  }
  const applyTransferCall = (call: import("typescript").CallExpression, stmtLine: number): boolean => {
    const list = extractTransferList(call)
    if (list.length === 0) return false
    for (const name of list) {
      if (transfers.get(name)?.detached) checkUse(call)
      transfers.set(name, { line: transfers.get(name)?.line ?? stmtLine, detached: true, detachedAtLine: stmtLine })
    }
    return true
  }
  for (const stmt of stmts) {
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || !d.initializer) continue
        if (ts.isCallExpression(d.initializer) && applyTransferCall(d.initializer, lineOf(sf, stmt))) continue
        checkUse(d.initializer)
        if (ts.isNewExpression(d.initializer) && /^(ArrayBuffer|Uint8Array|Int32Array|Float32Array|Float64Array)$/.test(d.initializer.expression.getText(sf))) {
          transfers.set(d.name.text, { line: lineOf(sf, d), detached: false })
        }
      }
    } else if (ts.isExpressionStatement(stmt)) {
      if (ts.isBinaryExpression(stmt.expression) && stmt.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(stmt.expression.left)) {
        checkUse(stmt.expression.right)
        transfers.set(stmt.expression.left.text, { line: lineOf(sf, stmt), detached: false })
      } else if (!(ts.isCallExpression(stmt.expression) && applyTransferCall(stmt.expression, lineOf(sf, stmt)))) checkUse(stmt.expression)
    } else if (ts.isReturnStatement(stmt) && stmt.expression) checkUse(stmt.expression)
    else if (ts.isIfStatement(stmt)) {
      checkUse(stmt.expression)
      const thenTr = new Map([...transfers].map(([k, v]) => [k, { ...v }]))
      const elseTr = new Map([...transfers].map(([k, v]) => [k, { ...v }]))
      findDetachedUses(ts, sf, ts.isBlock(stmt.thenStatement) ? stmt.thenStatement.statements : [stmt.thenStatement], findings, thenTr)
      if (stmt.elseStatement) findDetachedUses(ts, sf, ts.isBlock(stmt.elseStatement) ? stmt.elseStatement.statements : [stmt.elseStatement], findings, elseTr)
      for (const branch of [thenTr, elseTr]) {
        for (const [k, v] of branch) {
          if (v.detached && !transfers.get(k)?.detached) transfers.set(k, { ...v })
        }
      }
    } else if (ts.isBlock(stmt)) findDetachedUses(ts, sf, stmt.statements, findings, transfers)
  }
}

/** Verify browser resource typestate, Transferable detach ownership, and SharedArrayBuffer concurrency rules. */
export const verifyResourceTypestate = async (input: ResourceTypestateInput): Promise<ResourceTypestateReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "module.ts"
  const sf = input.sourceFile ?? ts.createSourceFile(fileName, input.source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const findings: ResourceTypestateFinding[] = []
  const helperReleases = collectHelperReleases(ts, sf)
  const isWorker = input.isWorker ?? (/worker/i.test(fileName) || /\b(?:DedicatedWorkerGlobalScope|importScripts)\b/.test(input.source))
  const sabVars = new Set<string>()
  const sharedViews = new Set<string>()
  const atomicViews = new Set<string>()

  const checkFnBody = (stmts: readonly TsStatement[], inUseEffect: boolean): void => {
    const env = new Map<string, ResourceEntry>()
    const res = analyzeResourceBlock(ts, sf, stmts, env, new Set(), helperReleases, findings, inUseEffect)
    if (!res.terminated || inUseEffect) {
      for (const [k, v] of env) {
        if (v.released || v.returnedOrEscaped || res.returnedCleanupVars.has(k)) continue
        const code: ResourceTypestateFindingCode = inUseEffect ? "resource-leak-use-effect" : "resource-leak-missing-cleanup"
        if (!findings.some((f) => f.line === v.line && f.resource === k && f.code === code)) {
          findings.push({
            code,
            severity: "error",
            line: v.line,
            resource: k,
            message: `${v.kind} '${k}' acquired at line ${v.line} is not released${inUseEffect ? " in useEffect cleanup" : " before function exit"}.`,
          })
        }
      }
    }
    findDetachedUses(ts, sf, stmts, findings)
  }

  const visit = (n: TsNode): void => {
    if (
      ts.isCallExpression(n) &&
      ts.isIdentifier(n.expression) &&
      n.expression.text === "useEffect" &&
      n.arguments[0] &&
      (ts.isArrowFunction(n.arguments[0]) || ts.isFunctionExpression(n.arguments[0])) &&
      ts.isBlock(n.arguments[0].body)
    ) {
      checkFnBody(n.arguments[0].body.statements, true)
      return
    }
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) && n.body && ts.isBlock(n.body)) checkFnBody(n.body.statements, false)
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.isNewExpression(n.initializer)) {
      const ctor = n.initializer.expression.getText(sf)
      if (ctor === "SharedArrayBuffer") sabVars.add(n.name.text)
      else if (n.initializer.arguments?.[0] && ts.isIdentifier(n.initializer.arguments[0]) && sabVars.has(n.initializer.arguments[0].text)) sharedViews.add(n.name.text)
    }
    if (ts.isParameter(n) && ts.isIdentifier(n.name) && n.type?.getText(sf).includes("SharedArrayBuffer")) sabVars.add(n.name.text)
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.expression.getText(sf) === "Atomics") {
      if (n.expression.name.text === "wait" && !isWorker) {
        findings.push({
          code: "sab-wait-on-main-thread",
          severity: "error",
          line: lineOf(sf, n),
          resource: "Atomics.wait",
          message: `Atomics.wait() called on main thread at line ${lineOf(sf, n)} always throws TypeError.`,
        })
      }
      if (n.arguments[0] && ts.isIdentifier(n.arguments[0])) atomicViews.add(n.arguments[0].text)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)

  const checkNonAtomic = (n: TsNode): void => {
    if (ts.isBinaryExpression(n) && ts.isElementAccessExpression(n.left) && ts.isIdentifier(n.left.expression)) {
      const target = n.left.expression.text
      const isAssign =
        n.operatorToken.kind === ts.SyntaxKind.EqualsToken || n.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken || n.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken
      if (isAssign && (sharedViews.has(target) || atomicViews.has(target))) {
        findings.push({
          code: "sab-non-atomic-shared-write",
          severity: "error",
          line: lineOf(sf, n),
          resource: target,
          message: `Non-atomic write to shared buffer view '${target}' at line ${lineOf(sf, n)} races with Atomics operations.`,
        })
      }
    }
    ts.forEachChild(n, checkNonAtomic)
  }
  checkNonAtomic(sf)

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: "static-ir-proved", findings, receipts: [], trustBoundary: TRUST_BOUNDARY }
}
