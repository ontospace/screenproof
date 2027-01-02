// Next.js control signals are exception objects. Preserve their allocation identity through JavaScript unwinding.
import { flatMapAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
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

export const collectNextSignals = async (prog: DataflowProgram, sf: ts.SourceFile, file: string): Promise<readonly NextjsObligation[]> => {
  const { ts } = prog
  const candidates: { readonly site: ts.CallExpression; readonly owner: Root; readonly sig: { readonly name: string; readonly kind: NextjsSignalKind } }[] = []
  const callers = new Map<FlowFunction, Set<Root>>()
  const visit = async (n: ts.Node, owner: Root): Promise<void> => {
    const scope = isFunction(ts, n) ? n : owner
    if (ts.isCallExpression(n)) {
      const sig = await importedNextSignal(prog, n)
      if (sig !== undefined) candidates.push({ site: n, owner: scope, sig })
      for (const arg of [n.expression, ...n.arguments]) {
        const called = await resolveSourceFn(prog, arg)
        if (called !== undefined) {
          const parents = callers.get(called) ?? new Set<Root>()
          parents.add(scope)
          callers.set(called, parents)
        }
      }
    }
    await forEachChildAsync(n, async (child) => await visit(child, scope))
  }
  for (const source of prog.program.getSourceFiles()) {
    if (!source.isDeclarationFile) await visit(source, source)
  }
  const spec = signalServerSpec(prog)
  const cached = new Map<Root, ServerFlow>()
  const flowFor = async (root: Root): Promise<ServerFlow> => {
    const prior = cached.get(root)
    if (prior !== undefined) return prior
    const flow = await executeServerFunction(prog, root, params(prog, root), spec)
    cached.set(root, flow)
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
