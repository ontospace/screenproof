// Authenticate actual writes by executing the declared policy through source control flow.
import type * as ts from "../../lang/ts"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { callIdentityContract, absenceFor, declaredNonIdentity, persistentRead, writeContract } from "./auth-policy"
import { describePath, emitServerFlowMethod } from "./evidence"
import { freshInput } from "./expressions"
import { isTrue, truth } from "./conditions"
import { declarationOf, hasContractTag } from "./source"
import { asEval, event, lineOfNode, siteOf, UNDEFINED, type FlowEvent, type FlowState, type ServerFlow, type ServerFlowSpec, type Value } from "./types"
import { accepts, domain } from "./values"

const candidateName = (prog: DataflowProgram, node: ts.Node): string | undefined => {
  const { ts } = prog
  return ts.isPropertyAccessExpression(node) ? node.name.text : undefined
}

export const declaredMemberIdentity = async (prog: DataflowProgram, node: ts.Node, value: Value): Promise<Value | undefined> => {
  const { ts } = prog
  if (value.kind !== "input" || !ts.isPropertyAccessExpression(node)) return undefined
  const decl = await declarationOf(prog, node.name)
  if (hasContractTag(prog, decl, "screenproof-identity")) {
    return { ...value, identity: absenceFor(prog, await prog.checker.getTypeAtLocation(node)) }
  }
  const name = candidateName(prog, node)
  return name === "user" || name === "session" || name === "auth" ? { ...value, unknownIdentity: node.getText() } : undefined
}

const issueEvent = (node: ts.Node, label: string): FlowEvent => ({ kind: "identity-verified", line: lineOfNode(node), site: siteOf(node), label })

export const authSourceSpec = (prog: DataflowProgram, config: ReadonlySet<string>): ServerFlowSpec => ({
  unknownIdentity: true,
  call: async ({ node, awaited }, state) => {
    if (!prog.ts.isCallExpression(node)) return undefined
    const write = await writeContract(prog, node.expression)
    if (write !== undefined) {
      const kind = write === "write" ? "persistent-write" : "unresolved-write"
      return await undefinedWriteResult(prog, event(state, kind, node, node.expression.getText()), node, awaited)
    }
    if ((await persistentRead(prog, node.expression)) || (await declaredNonIdentity(prog, node.expression))) return await undefinedWriteResult(prog, state, node, awaited)
    const contract = await callIdentityContract(prog, node, config)
    if (contract === undefined) return undefined
    const t = await prog.checker.getTypeAtLocation(node)
    const isAsync = (await prog.isPromiseType(t)) || (t.flags & (prog.ts.TypeFlags.Any | prog.ts.TypeFlags.Unknown)) !== 0
    const source = node.expression.getText()
    const observed = freshInput(node, state, source)
    const value = { ...observed, identity: contract.absent, ...(contract.boolean ? { identityBoolean: true as const } : {}) }
    const awaitedType = (await prog.checker.getAwaitedType(t)) ?? t
    const returnsVoid = (awaitedType.flags & (prog.ts.TypeFlags.Void | prog.ts.TypeFlags.Undefined)) !== 0
    const output = returnsVoid ? UNDEFINED : observed
    if (contract.kind === "nullable") {
      return [asEval(state, isAsync ? { kind: "promise", value, rejected: false } : value)]
    }
    const approved = freshInput(node, state, `${source} verifies identity`, true)
    return truth(approved, state, node).map((tested) => {
      if (isTrue(tested.value)) {
        const evidence = issueEvent(node, source)
        return isAsync
          ? asEval(tested.state, { kind: "promise", value: output, rejected: false, resolvedEvents: [evidence] })
          : asEval({ ...tested.state, events: [...tested.state.events, evidence] }, output)
      }
      const rejected = { kind: "exception" as const, id: `${siteOf(node)}@${state.steps}` }
      return isAsync ? asEval(tested.state, { kind: "promise", value: rejected, rejected: true }) : asEval({ ...tested.state, completion: { kind: "throw", value: rejected } })
    })
  },
})

const undefinedWriteResult = async (prog: DataflowProgram, state: FlowState, node: ts.CallExpression, awaited: boolean) => {
  const result = freshInput(node, state, `${node.expression.getText()} result`)
  const choice = freshInput(node, state, `${node.expression.getText()} completes`, true)
  const promise = awaited || (await prog.isPromiseType(node))
  return truth(choice, state, node).map((tested) => {
    if (isTrue(tested.value)) return asEval(tested.state, promise ? { kind: "promise", value: result, rejected: false } : result)
    const error = { kind: "exception" as const, id: `${siteOf(node)}@${state.steps}` }
    return promise ? asEval(tested.state, { kind: "promise", value: error, rejected: true }) : asEval({ ...tested.state, completion: { kind: "throw", value: error } })
  })
}

export const combineServerSpecs = (...specs: readonly ServerFlowSpec[]): ServerFlowSpec => ({
  unknownIdentity: specs.some((spec) => spec.unknownIdentity === true),
  binding: async (id) => {
    for (const spec of specs) {
      const binding = await spec.binding?.(id)
      if (binding !== undefined) return binding
    }
    return undefined
  },
  call: async (call, state, ctx) => {
    for (const spec of specs) {
      const result = await spec.call?.(call, state, ctx)
      if (result !== undefined) return result
    }
    return undefined
  },
  member: async (receiver, member, state, node) => {
    for (const spec of specs) {
      const result = await spec.member?.(receiver, member, state, node)
      if (result !== undefined) return result
    }
    return undefined
  },
})

const hasLogicalIdentity = (path: FlowState, e: FlowEvent): boolean => {
  const input = e.identityInput
  if (input === undefined) return false
  // Look only at source tests evaluated by the time this particular identity test was made.
  const tests = path.tests.filter((t) => t.input.id === input.id).slice(0, e.testOrdinal)
  const possible = domain(input, tests).filter((v) => tests.every((t) => accepts(t, v)))
  // Keep the full runtime domain for path exploration. A presence check on an
  // opaque nullable object can only make identity uncertain, never verified.
  if (e.kind === "unknown-identity-test" && input.nullableObjectResult) {
    return possible.some(Boolean) && possible.every((v) => v !== null && v !== undefined)
  }
  return possible.length > 0 && possible.every(Boolean)
}

interface AuthEventOutcome {
  readonly event: FlowEvent
  readonly order: number
  readonly verdict: "verified" | "unverified" | "inconclusive"
}

const inspectPath = (path: FlowState): readonly AuthEventOutcome[] => {
  const verified = new Set<string>()
  let unknown = false
  const out: AuthEventOutcome[] = []
  for (const [order, e] of path.events.entries()) {
    if (e.kind === "identity-verified") verified.add(e.site)
    else if (e.kind === "identity-test" && e.identityInput !== undefined && hasLogicalIdentity(path, e)) verified.add(e.identityInput.id)
    else if (e.kind === "identity-mutated" && e.identityInput !== undefined) {
      verified.delete(e.identityInput.id)
      unknown = true
    } else if (e.kind === "unknown-identity-test" && e.identityInput?.unknownIdentity !== undefined && hasLogicalIdentity(path, e)) unknown = true
    else if (e.kind === "unresolved-write") out.push({ event: e, order, verdict: "inconclusive" })
    else if (e.kind === "persistent-write") out.push({ event: e, order, verdict: verified.size > 0 ? "verified" : unknown ? "inconclusive" : "unverified" })
  }
  return out
}

export interface AuthFlowEvidence {
  readonly flow: ServerFlow
  readonly status: "proved" | "refuted" | "inconclusive"
  readonly reason?: string
  readonly counterexample?: string
  readonly line?: number
  readonly site?: string
}

export const summarizeAuthFlow = (flow: ServerFlow, candidate = false): AuthFlowEvidence | undefined => {
  const visits = flow.paths.map((path) => ({ path, writes: inspectPath(path) }))
  const failing = visits.find(({ writes }) => writes.some((item) => item.verdict === "unverified"))
  if (failing !== undefined) {
    const write = failing.writes.find((item) => item.verdict === "unverified")!.event
    return {
      flow,
      status: "refuted",
      line: write.line,
      site: write.site,
      counterexample: describePath(
        { ...failing.path, tests: failing.path.tests.slice(0, write.testsAt) },
        `line ${write.line} ${write.label} begins without verified caller identity`
      ),
    }
  }
  const unresolved = visits.flatMap((v) => v.writes).find((out) => out.verdict === "inconclusive")
  const anyWrites = visits.some((v) => v.writes.length > 0)
  if (!anyWrites && !candidate) return undefined
  if (unresolved !== undefined || flow.reasons.length > 0) {
    const reason =
      unresolved === undefined
        ? flow.reasons.join("; ")
        : unresolved.event.kind === "unresolved-write"
          ? `${unresolved.event.label} does not resolve to a declared persistent write`
          : `a branch tests an unrecognized identity source (${[...new Set(flow.paths.flatMap((p) => p.events.filter((e) => e.kind === "unknown-identity-test").map((e) => e.identityInput?.unknownIdentity ?? e.label)))].join(", ")}); declare the identity provider or configure authFunctions`
    return { flow, status: "inconclusive", reason, ...(unresolved === undefined ? {} : { line: unresolved.event.line, site: unresolved.event.site }) }
  }
  if (!anyWrites) return undefined
  return { flow, status: "proved" }
}

export const emitAuthSourceMethod = (name: string, flow: ServerFlow): string =>
  emitServerFlowMethod(name, flow, (path, truthy) => {
    const writes = inspectPath(path)
    const unresolvedWriteOrders = new Set(writes.filter((write) => write.verdict === "inconclusive").map((w) => w.order))
    if (!writes.some((write) => write.verdict !== "inconclusive")) return undefined
    const known = new Map<string, number>()
    const token = (e: FlowEvent): number => {
      const id = e.identityInput?.id ?? e.site
      const prior = known.get(id)
      if (prior !== undefined) return prior
      const next = known.size
      known.set(id, next)
      return next
    }
    const operations = path.events.flatMap((e, index) => {
      if (e.kind === "identity-verified") return [`auth := StepSourceAuth(auth, SourceIdentityCheck(${token(e)}, true));`]
      if (e.kind === "identity-test" && e.identityInput !== undefined)
        return [`auth := StepSourceAuth(auth, SourceIdentityCheck(${token(e)}, ${truthy(e.identityInput, e.testOrdinal ?? 0)}));`]
      if (e.kind === "identity-mutated") return [`auth := StepSourceAuth(auth, SourceIdentityChanged(${token(e)}));`]
      if (e.kind === "persistent-write" && !unresolvedWriteOrders.has(index)) return ["auth := StepSourceAuth(auth, SourcePersistentWrite);"]
      return []
    })
    return ["var auth := InitSourceAuth();", ...operations, "assert SourceWritesAuthorized(auth);"]
  })
