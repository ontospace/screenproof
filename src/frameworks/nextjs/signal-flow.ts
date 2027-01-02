// Next.js control signals are exception objects. Preserve their allocation identity through JavaScript unwinding.
import { flatMapAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { describePath, emitServerFlowMethod, thrownAtBoundary } from "../server-flow/evidence"
import { executeServerFunction } from "../server-flow/execute"
import { freshInput } from "../server-flow/expressions"
import { moduleExportOf, resolveSourceFn } from "../server-flow/source"
import { asEval, event, fileOfSite, isFunction, lineOfNode, lit, siteOf, type FlowFunction, type ServerFlow, type ServerFlowSpec, type Value } from "../server-flow/types"
import type { NextjsObligation, NextjsSignalKind } from "./extract-helpers"

const SIGNALS: Readonly<Record<string, NextjsSignalKind>> = {
  redirect: "RedirectSignal",
  permanentRedirect: "RedirectSignal",
  notFound: "NotFoundSignal",
  forbidden: "ForbiddenSignal",
  unauthorized: "UnauthorizedSignal",
}

const SIGNAL_PREDICATES: Readonly<Record<string, NextjsSignalKind>> = {
  isRedirectError: "RedirectSignal",
  isNotFoundError: "NotFoundSignal",
  isForbiddenError: "ForbiddenSignal",
  isUnauthorizedError: "UnauthorizedSignal",
}

const PREDICATE_MODULES = new Set([
  "next/dist/client/components/redirect-error",
  "next/dist/client/components/not-found",
  "next/dist/client/components/http-access-fallback/http-access-fallback",
])

export const importedNextSignal = async (prog: DataflowProgram, call: ts.CallExpression): Promise<{ readonly name: string; readonly kind: NextjsSignalKind } | undefined> => {
  const api = await moduleExportOf(prog, call.expression)
  if (api?.module !== "next/navigation") return undefined
  const kind = SIGNALS[api.name]
  return kind === undefined ? undefined : { name: api.name, kind }
}

const nextBinding = async (prog: DataflowProgram, id: ts.Identifier): Promise<Value | undefined> => {
  const api = await moduleExportOf(prog, id)
  if (api?.module === "next/navigation") return { kind: "host", role: "next-navigation", id: api.name }
  if (api !== undefined && PREDICATE_MODULES.has(api.module)) return { kind: "host", role: "next-predicate", id: api.name }
  return undefined
}

const findRethrown = (value: Value | undefined): Value | undefined => {
  if (value?.kind !== "exception") return undefined
  return value.signal !== undefined ? value : findRethrown(value.cause)
}

export const signalServerSpec = (prog: DataflowProgram): ServerFlowSpec => ({
  binding: async (id) => await nextBinding(prog, id),
  member: async (v, name) => {
    if (v.kind === "host" && (v.role === "next-navigation" || v.role === "next-predicate") && v.id === "*") return { ...v, id: name }
    return undefined
  },
  call: async (call, state) => {
    const callee = call.callee
    if (callee.kind !== "host") return undefined
    if (callee.role === "next-navigation" && SIGNALS[callee.id] !== undefined) {
      const site = siteOf(call.node)
      const id = `${site}@${state.steps}`
      const value = { kind: "exception" as const, id, signal: SIGNALS[callee.id] }
      const raised = event(state, "next-signal", call.node, `${callee.id}() raises a Next.js control exception`, id)
      return [asEval({ ...raised, completion: { kind: "throw", value } })]
    }
    if (callee.role === "next-navigation" && callee.id === "unstable_rethrow") {
      const rethrown = findRethrown(call.args[0])
      return [asEval(rethrown === undefined ? state : { ...state, completion: { kind: "throw", value: rethrown } })]
    }
    if (callee.role === "next-predicate" && SIGNAL_PREDICATES[callee.id] !== undefined) {
      const arg = call.args[0]
      return [asEval(state, arg?.kind === "exception" ? lit(arg.signal === SIGNAL_PREDICATES[callee.id]) : freshInput(call.node, state, `${callee.id} result`, true))]
    }
    return undefined
  },
})

type Root = FlowFunction | ts.SourceFile

const exported = (prog: DataflowProgram, fn: FlowFunction): boolean => {
  const { ts } = prog
  const owner = ts.isVariableDeclaration(fn.parent) && ts.isVariableDeclarationList(fn.parent.parent) ? fn.parent.parent.parent : fn
  return ts.canHaveModifiers(owner) && ts.getModifiers(owner)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) === true
}

const rootsFor = (prog: DataflowProgram, owner: Root, callers: ReadonlyMap<FlowFunction, ReadonlySet<Root>>): readonly Root[] => {
  const roots = new Set<Root>()
  const seen = new Set<Root>()
  const visit = (fn: Root): void => {
    if (seen.has(fn)) return
    seen.add(fn)
    if (prog.ts.isSourceFile(fn)) {
      roots.add(fn)
      return
    }
    const parents = callers.get(fn)
    if (exported(prog, fn) || parents === undefined || parents.size === 0) roots.add(fn)
    for (const caller of parents ?? []) visit(caller)
  }
  visit(owner)
  return roots.size === 0 ? [owner] : [...roots]
}

const params = (prog: DataflowProgram, fn: Root): readonly Value[] => {
  if (prog.ts.isSourceFile(fn)) return []
  return fn.parameters.map((p) => ({
    kind: "input",
    id: siteOf(p),
    label: p.name.getText(),
    ...(p.type?.kind === prog.ts.SyntaxKind.BooleanKeyword ? { boolean: true } : {}),
  }))
}

interface SignalCandidate {
  readonly site: ts.CallExpression
  readonly owner: Root
  readonly sig: { readonly name: string; readonly kind: NextjsSignalKind }
}

interface SignalGraph {
  readonly candidates: readonly SignalCandidate[]
  readonly callers: ReadonlyMap<FlowFunction, ReadonlySet<Root>>
  readonly flowCache: Map<Root, ServerFlow>
}

const signalGraphs = new WeakMap<DataflowProgram, Promise<SignalGraph>>()

const reverseImporters = (prog: DataflowProgram, sourceFiles: readonly ts.SourceFile[]): Map<ts.SourceFile, Set<ts.SourceFile>> => {
  const { ts } = prog
  const rev = new Map<ts.SourceFile, Set<ts.SourceFile>>()
  for (const sf of sourceFiles) {
    for (const spec of sf.imports) {
      if (!ts.isStringLiteralLike(spec)) continue
      const target = prog.resolveSourceFile(sf.fileName, spec.text)
      if (target === undefined) continue
      const set = rev.get(target) ?? new Set<ts.SourceFile>()
      set.add(sf)
      rev.set(target, set)
    }
  }
  return rev
}

const backwardReachable = (seeds: readonly ts.SourceFile[], rev: ReadonlyMap<ts.SourceFile, ReadonlySet<ts.SourceFile>>): Set<ts.SourceFile> => {
  const visited = new Set<ts.SourceFile>()
  const queue = [...seeds]
  while (queue.length > 0) {
    const cur = queue.pop()!
    if (visited.has(cur)) continue
    visited.add(cur)
    for (const imp of rev.get(cur) ?? []) if (!visited.has(imp)) queue.push(imp)
  }
  return visited
}

const isResolvableFnArg = (ts: typeof import("../../lang/ts"), arg: ts.Expression): boolean => {
  const n = unwrapExpr(ts, arg)
  return isFunction(ts, n) || ts.isIdentifier(n) || ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)
}

const buildSignalGraph = async (prog: DataflowProgram): Promise<SignalGraph> => {
  const { ts } = prog
  const candidates: SignalCandidate[] = []
  const callers = new Map<FlowFunction, Set<Root>>()
  const sourceFiles = prog.program.getSourceFiles().filter((s) => !s.isDeclarationFile)
  const rev = reverseImporters(prog, sourceFiles)
  const navSeeds = sourceFiles.filter((sf) => sf.imports.some((spec) => ts.isStringLiteralLike(spec) && spec.text === "next/navigation"))
  const canReachNav = backwardReachable(navSeeds, rev)
  if (canReachNav.size === 0) return { candidates, callers, flowCache: new Map() }
  const findCandidates = async (n: ts.Node, owner: Root): Promise<void> => {
    const scope = isFunction(ts, n) ? n : owner
    if (ts.isCallExpression(n) && (isResolvableFnArg(ts, n.expression) || ts.isCallExpression(unwrapExpr(ts, n.expression)))) {
      const sig = await importedNextSignal(prog, n)
      if (sig !== undefined) candidates.push({ site: n, owner: scope, sig })
    }
    await forEachChildAsync(n, async (child) => await findCandidates(child, scope))
  }
  for (const source of canReachNav) await findCandidates(source, source)
  if (candidates.length === 0) return { candidates, callers, flowCache: new Map() }
  const canReachCandidates = backwardReachable(
    candidates.map((c) => c.site.getSourceFile()),
    rev
  )
  const findCallers = async (n: ts.Node, owner: Root): Promise<void> => {
    const scope = isFunction(ts, n) ? n : owner
    if (ts.isCallExpression(n)) {
      for (const arg of [n.expression, ...n.arguments]) {
        if (!isResolvableFnArg(ts, arg)) continue
        const called = await resolveSourceFn(prog, arg)
        if (called !== undefined) {
          const parents = callers.get(called) ?? new Set<Root>()
          parents.add(scope)
          callers.set(called, parents)
        }
      }
    }
    await forEachChildAsync(n, async (child) => await findCallers(child, scope))
  }
  for (const source of canReachCandidates) await findCallers(source, source)
  return { candidates, callers, flowCache: new Map() }
}

const getSignalGraph = (prog: DataflowProgram): Promise<SignalGraph> => {
  const cached = signalGraphs.get(prog)
  if (cached !== undefined) return cached
  const pending = buildSignalGraph(prog)
  signalGraphs.set(prog, pending)
  pending.catch(() => {
    if (signalGraphs.get(prog) === pending) signalGraphs.delete(prog)
  })
  return pending
}

export const collectNextSignals = async (prog: DataflowProgram, sf: ts.SourceFile, file: string): Promise<readonly NextjsObligation[]> => {
  const { candidates, callers, flowCache } = await getSignalGraph(prog)
  if (candidates.length === 0) return []
  const spec = signalServerSpec(prog)
  const flowFor = async (root: Root): Promise<ServerFlow> => {
    const prior = flowCache.get(root)
    if (prior !== undefined) return prior
    const flow = await executeServerFunction(prog, root, params(prog, root), spec)
    flowCache.set(root, flow)
    return flow
  }
  return await flatMapAsync(candidates, async ({ site, owner, sig }) => {
    const identity = siteOf(site)
    const roots = rootsFor(prog, owner, callers)
    const source = site.getSourceFile()
    const relevant = roots.filter((root) => root.getSourceFile() === sf)
    if (source !== sf && relevant.length === 0) return []
    const runs = await mapAsync(source === sf ? roots : relevant, flowFor)
    const flow = { paths: runs.flatMap((run) => run.paths), reasons: [...new Set(runs.flatMap((run) => run.reasons))] }
    const reached = flow.paths.some((p) => p.events.some((e) => e.kind === "next-signal" && e.site === identity))
    if (!reached && flow.reasons.length === 0) return []
    const failed = flow.paths.find((p) => {
      if (p.completion.kind === "incomplete") return false
      const delivered = thrownAtBoundary(p)
      return p.events.some((e) => e.kind === "next-signal" && e.site === identity && (delivered?.kind !== "exception" || delivered.id !== e.token))
    })
    const line = lineOfNode(site)
    const counterexample =
      failed === undefined
        ? undefined
        : describePath(
            failed,
            `${sig.name}() raises its exception at line ${line}; the boundary receives ${thrownAtBoundary(failed) === undefined ? "a normal or return completion" : "a different exception"}`
          )
    const message =
      failed === undefined
        ? `${sig.name}() delivers the same Next.js control-flow exception to the function boundary whenever it runs.`
        : `${sig.name}() may have its Next.js control-flow exception swallowed or replaced before it reaches the function boundary.`
    return [
      {
        ruleId: "nextjs/redirect-swallowed" as const,
        file: fileOfSite(file, identity),
        line,
        subject: sig.name,
        safe: failed === undefined && flow.reasons.length === 0,
        targetLine: line,
        signalKind: sig.kind,
        signalFlow: { flow, site: identity },
        message,
        ...(counterexample === undefined ? {} : { counterexample }),
        ...(flow.reasons.length === 0 ? {} : { incompleteReason: flow.reasons.join("; ") }),
      },
    ]
  })
}

export interface SignalFlow {
  readonly flow: ServerFlow
  readonly site: string
}

export const emitNextSignalMethod = (name: string, { flow, site }: SignalFlow): string =>
  emitServerFlowMethod(name, flow, (path) => {
    if (path.completion.kind === "incomplete") return undefined
    const raised = path.events.filter((e) => e.kind === "next-signal" && e.token !== undefined)
    if (!raised.some((e) => e.site === site)) return undefined
    const indexes = new Map(raised.map((e, i) => [e.token!, i]))
    const delivered = thrownAtBoundary(path)
    const token = delivered?.kind === "exception" ? (indexes.get(delivered.id) ?? raised.length) : undefined
    const entries = raised.map((e) => `sig := StepSourceSignal(sig, RaisedSourceSignal(${indexes.get(e.token!)}));`)
    const exit = token === undefined ? "FinishSourceNormally" : `FinishSourceThrow(${token})`
    return [
      "var sig := InitSourceSignal();",
      ...entries,
      `sig := StepSourceSignal(sig, ${exit});`,
      ...raised.filter((e) => e.site === site).map((e) => `assert SourceSignalPreserved(sig, ${indexes.get(e.token!)});`),
    ]
  })
