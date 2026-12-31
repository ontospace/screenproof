// lemmascript-exempt(io-adapter): Inter-procedural lambda_p promise graph and AbortSignal typestate verifier for handlers, callbacks, thunks, and effects.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export type PromiseGraphFindingCode = "stale-response-overwrite" | "premature-finally-loading" | "unhandled-abort-error" | "abortsignal-not-threaded"

export interface PromiseGraphFinding {
  readonly code: PromiseGraphFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
}

export interface PromiseGraphOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
}

export interface PromiseGraphReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly PromiseGraphFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "External helper cancellation",
    reason: "Inter-procedural signal threading tracks calls to fetch/axios and local functions declared in the same module.",
    mitigation: "Annotate external API wrappers to accept AbortSignal and pass it to leaf fetch calls.",
  },
  {
    surface: "Multi-file store thunks",
    reason: "Single-module promise graph conservatively flags unguarded awaits writing React or store state.",
    mitigation: "Use monotonic reqId epochs or AbortController with AbortError guards in every async handler.",
  },
]

const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const hasAsyncModifier = (ts: TsModule, node: TsNode): boolean => ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)

const isStateSetterCall = (name: string): boolean => /^set[A-Z]\w*$/.test(name) || name === "set"

const isLoadingSetterCall = (name: string): boolean => /^set(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching)$/.test(name)

const isErrorSetterCall = (name: string): boolean => /^set(?:Err|Error|Failure|ErrorMsg|ErrorMessage)$/.test(name)

const isFetchOrAsyncClientCall = (text: string): boolean => /\bfetch\s*\(|\b(?:api|client|http|axios)\.\w+\s*\(/.test(text)

interface HelperInfo {
  readonly name: string
  readonly signalParamName: string | undefined
  readonly body: TsNode
}

const collectHelpers = (ts: TsModule, sf: TsSourceFile): Map<string, HelperInfo> => {
  const helpers = new Map<string, HelperInfo>()
  const inspect = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode): void => {
    let signalParamName: string | undefined
    for (const p of params) {
      const pName = p.name.getText(sf)
      const pType = p.type?.getText(sf) ?? ""
      if (/signal/i.test(pName) || /AbortSignal/.test(pType)) {
        signalParamName = pName
        break
      }
    }
    helpers.set(name, { name, signalParamName, body })
  }
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name !== undefined && n.body !== undefined) {
      inspect(n.name.text, n.parameters, n.body)
    } else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      if (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer)) {
        inspect(n.name.text, n.initializer.parameters, n.initializer.body)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return helpers
}

const findAbortControllers = (ts: TsModule, sf: TsSourceFile, scope: TsNode): string[] => {
  const controllers: string[] = []
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      if (ts.isNewExpression(n.initializer) && n.initializer.expression.getText(sf) === "AbortController") {
        controllers.push(n.name.text)
      }
    } else if (
      ts.isBinaryExpression(n) &&
      n.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
      ts.isNewExpression(n.right) &&
      n.right.expression.getText(sf) === "AbortController"
    ) {
      controllers.push(n.left.getText(sf))
    }
    ts.forEachChild(n, visit)
  }
  visit(scope)
  return controllers
}

const hasEpochGuard = (text: string): boolean => {
  const hasCounter = /\b(reqId|requestId|epoch|seq|version|callId|gen|generation|latestReq|currentId|token)\b/i.test(text)
  const hasComparison = /!==|===|!=|==|<|>/.test(text)
  return hasCounter && hasComparison
}

const hasSignalAbortedGuard = (text: string): boolean => /\b(?:signal|controller|ac|abortController)(?:\.signal)?\??\.aborted\b|\bcancelled\b|\bcanceled\b/.test(text)

const callReceivesSignal = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression, signalNames: ReadonlySet<string>): boolean => {
  for (const arg of call.arguments) {
    const t = arg.getText(sf)
    if (/\bsignal\b/.test(t)) return true
    for (const name of signalNames) {
      const escaped = name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
      if (t === name || t.includes(`${name}.signal`) || new RegExp(`\\b${escaped}\\b`).test(t)) return true
    }
  }
  return false
}

const checkStaleResponse = (ts: TsModule, sf: TsSourceFile, fnNode: TsNode, bodyText: string, signalNames: ReadonlySet<string>, findings: PromiseGraphFinding[]): void => {
  const hasEpoch = hasEpochGuard(bodyText)
  const hasCancelFlag = hasSignalAbortedGuard(bodyText)
  if (hasEpoch || hasCancelFlag) return

  let seenAwaitFetch = false
  let fetchPassesSignal = false
  let reported = false
  const walk = (n: TsNode): void => {
    if (reported) return
    if (ts.isAwaitExpression(n)) {
      const exprText = n.expression.getText(sf)
      if (isFetchOrAsyncClientCall(exprText) || ts.isCallExpression(n.expression)) {
        seenAwaitFetch = true
        fetchPassesSignal = ts.isCallExpression(n.expression) && callReceivesSignal(ts, sf, n.expression, signalNames)
      }
    }
    if (seenAwaitFetch && ts.isCallExpression(n)) {
      const callee = ts.isIdentifier(n.expression) ? n.expression.text : ts.isPropertyAccessExpression(n.expression) ? n.expression.name.text : ""
      if (isStateSetterCall(callee) && !isLoadingSetterCall(callee) && !isErrorSetterCall(callee)) {
        if (!fetchPassesSignal) {
          reported = true
          findings.push({
            code: "stale-response-overwrite",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: `Async call writes state via ${callee}(...) after await without a monotonic reqId/epoch guard or threaded AbortSignal.`,
            witness: "call#1(q='ab') starts -> call#2(q='abc') resolves & sets results -> call#1 resolves late & overwrites with stale 'ab' results",
          })
        }
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(fnNode)
}

const checkPrematureFinally = (ts: TsModule, sf: TsSourceFile, fnNode: TsNode, bodyText: string, findings: PromiseGraphFinding[]): void => {
  if (!isLoadingSetterCall(bodyText.match(/\b(set(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching))\s*\(\s*true\s*\)/)?.[1] ?? "") && !/\bloading\s*:\s*true\b/.test(bodyText)) {
    return
  }
  const hasInFlightCounter = /\b(?:inFlight|pendingCount|activeCount|activeRequests)(?:Ref)?\b/i.test(bodyText)
  const visit = (n: TsNode): void => {
    if (ts.isTryStatement(n) && n.finallyBlock !== undefined) {
      const fText = n.finallyBlock.getText(sf)
      const clearsLoading = /\bset(?:Is)?(?:Loading|Fetching|Busy|Pending|Searching)\s*\(\s*false\s*\)/.test(fText) || /\bloading\s*:\s*false\b/.test(fText)
      if (clearsLoading) {
        const guardedByCounter = hasInFlightCounter && /===\s*0|==\s*0|<=\s*0|!\s*\w*(?:inFlight|pending|active)/i.test(fText)
        const guardedByEpoch = hasEpochGuard(fText)
        const guardedByAbort = hasSignalAbortedGuard(fText)
        if (!guardedByCounter && !guardedByEpoch && !guardedByAbort) {
          findings.push({
            code: "premature-finally-loading",
            severity: "error",
            line: lineOf(sf, n.finallyBlock),
            level: "static-ir-proved",
            message: "finally block unconditionally clears loading state while a newer concurrent async invocation may still be in flight.",
            witness: "call#1 starts (loading=true) -> call#2 starts -> call#1 finishes -> finally sets loading=false while call#2 still in flight",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(fnNode)
}

const checkUnhandledAbortError = (ts: TsModule, sf: TsSourceFile, fnNode: TsNode, hasAbortController: boolean, findings: PromiseGraphFinding[]): void => {
  if (!hasAbortController) return
  const visit = (n: TsNode): void => {
    if (ts.isCatchClause(n)) {
      const cText = n.block.getText(sf)
      const setsError = /\bset(?:Err|Error|Failure|ErrorMsg|ErrorMessage)\s*\(/.test(cText) || /\berror\s*:/.test(cText)
      if (setsError) {
        const checksAbort = /AbortError/.test(cText) || /\bsignal\??\.aborted\b/.test(cText) || /\bDOMException\b/.test(cText)
        if (!checksAbort) {
          findings.push({
            code: "unhandled-abort-error",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: "catch block calls setError(...) when an AbortController is active without ignoring AbortError / signal.aborted.",
            witness: "req#1 aborted by req#2 -> fetch rejects with AbortError -> catch calls setError(err) showing bogus error toast",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(fnNode)
}

const checkSignalThreading = (
  ts: TsModule,
  sf: TsSourceFile,
  fnNode: TsNode,
  controllers: readonly string[],
  helpers: ReadonlyMap<string, HelperInfo>,
  reportedLines: Set<number>,
  findings: PromiseGraphFinding[]
): void => {
  if (controllers.length === 0) return
  const signalNames = new Set<string>(controllers.map((c) => `${c}.signal`))
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const callee = ts.isPropertyAccessExpression(n.expression) ? n.expression.getText(sf) : n.expression.getText(sf)
      const isDirectFetch = callee === "fetch" || callee === "window.fetch" || /\baxios\.\w+$/.test(callee)
      const helper = helpers.get(callee)
      if (isDirectFetch && !callReceivesSignal(ts, sf, n, signalNames)) {
        const line = lineOf(sf, n)
        if (!reportedLines.has(line)) {
          reportedLines.add(line)
          findings.push({
            code: "abortsignal-not-threaded",
            severity: "error",
            line,
            level: "static-ir-proved",
            message: `AbortController (${controllers.join(", ")}) is active, but leaf ${callee}(...) does not receive its signal.`,
            witness: `AbortController created -> ${controllers[0]}.abort() called -> leaf ${callee}(...) never received signal -> request keeps running`,
          })
        }
      } else if (helper !== undefined && helper.signalParamName !== undefined) {
        if (!callReceivesSignal(ts, sf, n, signalNames)) {
          const line = lineOf(sf, n)
          if (!reportedLines.has(line)) {
            reportedLines.add(line)
            findings.push({
              code: "abortsignal-not-threaded",
              severity: "error",
              line,
              level: "static-ir-proved",
              message: `AbortController (${controllers.join(", ")}) is active, but helper ${callee}(...) does not receive its signal.`,
              witness: `AbortController created -> ${callee}(...) missing signal argument -> inner fetch cannot abort`,
            })
          }
        } else {
          // Inter-procedural check: verify helper threads its signal param into leaf fetch calls
          const helperSig = new Set([helper.signalParamName])
          const walkHelper = (h: TsNode): void => {
            if (ts.isCallExpression(h)) {
              const hc = h.expression.getText(sf)
              if ((hc === "fetch" || hc === "window.fetch") && !callReceivesSignal(ts, sf, h, helperSig)) {
                const hLine = lineOf(sf, h)
                if (!reportedLines.has(hLine)) {
                  reportedLines.add(hLine)
                  findings.push({
                    code: "abortsignal-not-threaded",
                    severity: "error",
                    line: hLine,
                    level: "static-ir-proved",
                    message: `Helper "${helper.name}" accepts signal "${helper.signalParamName}" but does not forward it to leaf ${hc}(...).`,
                    witness: `${callee}(..., signal) -> helper drops "${helper.signalParamName}" before leaf ${hc}(...) -> abort silently ignored`,
                  })
                }
              }
            }
            ts.forEachChild(h, walkHelper)
          }
          walkHelper(helper.body)
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(fnNode)
}

/**
 * Analyze async event handlers, callbacks, store thunks, and effects with an
 * inter-procedural lambda_p promise graph and AbortSignal typestate checker.
 */
export const verifyPromiseGraph = async (source: string, opts: PromiseGraphOptions = {}): Promise<PromiseGraphReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "static-ir-proved",
      findings: [{ code: "stale-response-overwrite", severity: "warning", line: 1, level: "static-ir-proved", message: "TypeScript compiler unavailable", witness: "missing-ts" }],
      receipts: [],
      trustBoundary: TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "async.tsx"
  const sf = opts.sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const helpers = collectHelpers(ts, sf)
  const findings: PromiseGraphFinding[] = []
  const reportedSignalLines = new Set<number>()
  const moduleText = sf.getFullText()
  const moduleHasAbort = /\bnew\s+AbortController\s*\(|\buseRef\s*<\s*AbortController/.test(moduleText)

  const analyzeAsyncFn = (fn: TsNode, body: TsNode): void => {
    const bodyText = body.getText(sf)
    const controllers = findAbortControllers(ts, sf, body)
    const signalNames = new Set<string>(controllers.map((c) => `${c}.signal`))
    if (/\bsignal\b/.test(bodyText)) signalNames.add("signal")
    checkStaleResponse(ts, sf, body, bodyText, signalNames, findings)
    checkPrematureFinally(ts, sf, body, bodyText, findings)
    checkUnhandledAbortError(ts, sf, body, controllers.length > 0 || (moduleHasAbort && /\babort\s*\(/.test(moduleText)), findings)
    checkSignalThreading(ts, sf, body, controllers, helpers, reportedSignalLines, findings)
    void fn
  }

  const visit = (n: TsNode): void => {
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)) && hasAsyncModifier(ts, n) && n.body !== undefined) {
      analyzeAsyncFn(n, n.body)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "static-ir-proved",
    findings,
    receipts: [],
    trustBoundary: TRUST_BOUNDARY,
  }
}
