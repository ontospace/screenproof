// Explicit reachability over two finite roles and their ordered asynchronous channels.
import { isDualDirection, isQueueCapExceeded } from "./rules"
import type { ProtocolFinding, ProtocolReport, ProtocolTraceStep, SessionProtocolOptions, SessionRole, SessionStep } from "./types"

interface QueuedMessage {
  readonly message: string
  readonly payloadType?: string
}

interface TraceNode {
  readonly previous: TraceNode | undefined
  readonly step: ProtocolTraceStep
}

interface ProductState {
  readonly stateA: string
  readonly stateB: string
  readonly qAB: readonly QueuedMessage[]
  readonly qBA: readonly QueuedMessage[]
  readonly trace?: TraceNode
}

interface IndexedStep {
  readonly index: number
  readonly step: SessionStep
}

interface RoleModel {
  readonly role: SessionRole
  readonly partner: SessionRole
  readonly side: ProtocolTraceStep["role"]
  readonly outgoing: ReadonlyMap<string, readonly IndexedStep[]>
  readonly terminals: ReadonlySet<string>
  readonly seenStates: Set<string>
  readonly usedSteps: Set<number>
}

const DEFAULT_MAX_QUEUE_DEPTH = 4
const DEFAULT_MAX_PRODUCT_STATES = 2000

const fmtMsg = (m: QueuedMessage): string => (m.payloadType !== undefined ? `${m.message}:${m.payloadType}` : m.message)

const productKey = ({ stateA, stateB, qAB, qBA }: ProductState): string => {
  const encodeQueue = (queue: readonly QueuedMessage[]) => queue.map(({ message, payloadType }) => [message, payloadType ?? null])
  return JSON.stringify([stateA, stateB, encodeQueue(qAB), encodeQueue(qBA)])
}

const matchesPayload = (sent: QueuedMessage, received: QueuedMessage): boolean =>
  received.payloadType === undefined || sent.payloadType === undefined || sent.payloadType === received.payloadType

const modelRole = (role: SessionRole, partner: SessionRole, side: RoleModel["side"], findings: ProtocolFinding[]): RoleModel => {
  const states = new Set(role.states)
  const terminals = new Set(role.terminalStates)
  const outgoing = new Map<string, IndexedStep[]>()
  if (states.size !== role.states.length) {
    findings.push({ severity: "error", code: "duplicate-state", location: role.name, message: `Role "${role.name}" declares duplicate state IDs.` })
  }
  if (!states.has(role.initial)) {
    findings.push({
      severity: "error",
      code: "invalid-initial",
      location: role.name,
      message: `Role "${role.name}" initial state "${role.initial}" is not declared.`,
    })
  }
  for (const id of terminals) {
    if (states.has(id)) continue
    findings.push({
      severity: "error",
      code: "invalid-terminal",
      location: `${role.name}:${id}`,
      message: `Role "${role.name}" terminal state "${id}" is not declared.`,
    })
  }
  for (const [index, step] of role.steps.entries()) {
    const location = `${role.name}:${step.from}->${step.to}`
    if (!states.has(step.from) || !states.has(step.to)) {
      findings.push({ severity: "error", code: "invalid-target", location, message: `Step "${step.message}" references an undeclared state.` })
    }
    if (terminals.has(step.from)) {
      findings.push({ severity: "error", code: "invalid-terminal", location, message: `Terminal state "${step.from}" declares an outgoing step.` })
    }
    if (step.direction !== "send" && step.direction !== "recv") {
      findings.push({ severity: "error", code: "invalid-step", location, message: `Step "${step.message}" must send or receive.` })
    }
    const available = outgoing.get(step.from) ?? []
    available.push({ index, step })
    outgoing.set(step.from, available)
  }
  return { role, partner, side, outgoing, terminals, seenStates: new Set(), usedSteps: new Set() }
}

const witness = (trace: TraceNode | undefined, roleA: SessionRole, roleB: SessionRole): Pick<ProtocolFinding, "trace" | "steps"> => {
  const steps: ProtocolTraceStep[] = []
  for (let node = trace; node !== undefined; node = node.previous) steps.push(node.step)
  steps.reverse()
  return {
    steps,
    trace: steps.map(({ role, index }) => {
      const actor = role === "A" ? roleA : roleB
      const step = actor.steps[index]!
      return `${actor.name}${step.direction === "send" ? "!" : "?"}${fmtMsg(step)}`
    }),
  }
}

const unreachableStates = (m: RoleModel, findings: ProtocolFinding[]): string[] => {
  const unreachable = m.role.states.filter((state) => !m.seenStates.has(state)).sort()
  for (const state of unreachable) {
    findings.push({
      severity: "error",
      code: "unreachable-branch",
      location: `${m.role.name}:${state}`,
      message: `Role "${m.role.name}" state "${state}" is never reached in paired composition.`,
    })
  }
  for (const [index, step] of m.role.steps.entries()) {
    if (m.usedSteps.has(index) || !m.seenStates.has(step.from) || !m.seenStates.has(step.to)) continue
    findings.push({
      severity: "error",
      code: "unreachable-branch",
      location: `${m.role.name}:${step.from}`,
      message: `Role "${m.role.name}" step "${step.id ?? index}" (${step.direction} ${fmtMsg(step)}) never executes in paired composition.`,
    })
  }
  return unreachable
}

/** Verify FIFO composition for duality, deadlock, orphan messages, and branch reachability. */
export const verifySessionProtocol = (roleA: SessionRole, roleB: SessionRole, options?: SessionProtocolOptions): ProtocolReport => {
  const maxQueueDepth = options?.maxQueueDepth ?? DEFAULT_MAX_QUEUE_DEPTH
  const maxProductStates = options?.maxProductStates ?? DEFAULT_MAX_PRODUCT_STATES
  const findings: ProtocolFinding[] = []
  const a = modelRole(roleA, roleB, "A", findings)
  const b = modelRole(roleB, roleA, "B", findings)
  const productLocation = `${roleA.name}×${roleB.name}`
  for (const [name, value] of [
    ["maxQueueDepth", maxQueueDepth],
    ["maxProductStates", maxProductStates],
  ] as const) {
    if (!Number.isSafeInteger(value) || value < 0) {
      findings.push({ severity: "inconclusive", code: "invalid-bound", location: productLocation, message: `${name} must be a nonnegative safe integer.` })
    }
  }
  if (findings.length > 0) {
    return { ok: false, inconclusive: true, exploredStates: 0, unreachableStatesA: [], unreachableStatesB: [], findings }
  }

  const visited = new Set<string>()
  const queue: ProductState[] = []
  const caps = new Set<"queue-cap-exceeded" | "state-cap-exceeded">()
  const reportCap = (code: "queue-cap-exceeded" | "state-cap-exceeded", location: string, message: string, trace: TraceNode | undefined): void => {
    if (caps.has(code)) return
    caps.add(code)
    findings.push({ severity: "inconclusive", code, location, message, ...witness(trace, roleA, roleB) })
  }
  const enqueue = (next: ProductState): void => {
    const key = productKey(next)
    if (visited.has(key)) return
    if (visited.size >= maxProductStates) {
      reportCap("state-cap-exceeded", productLocation, `Protocol exploration reached maxProductStates=${maxProductStates}.`, next.trace)
      return
    }
    visited.add(key)
    a.seenStates.add(next.stateA)
    b.seenStates.add(next.stateB)
    queue.push(next)
  }
  enqueue({ stateA: roleA.initial, stateB: roleB.initial, qAB: [], qBA: [] })

  const stepRole = (cur: ProductState, m: RoleModel): { readonly moved: boolean; readonly blocked: boolean } => {
    const isA = m.side === "A"
    const state = isA ? cur.stateA : cur.stateB
    const out = isA ? cur.qAB : cur.qBA
    const incoming = isA ? cur.qBA : cur.qAB
    const head = incoming[0]
    const location = `${m.role.name}:${state}`
    if (m.terminals.has(state)) {
      if (head === undefined) return { moved: false, blocked: false }
      findings.push({
        severity: "error",
        code: "orphan-message",
        location,
        message: `Role "${m.role.name}" terminated with message "${fmtMsg(head)}" still in its incoming queue.`,
        ...witness(cur.trace, roleA, roleB),
      })
      return { moved: false, blocked: true }
    }

    const available = m.outgoing.get(state) ?? []
    let moved = false
    for (const { index, step } of available) {
      const isSend = step.direction === "send"
      if (!isSend && (head === undefined || head.message !== step.message || !matchesPayload(head, step))) continue
      moved = true
      m.usedSteps.add(index)
      const trace: TraceNode = { previous: cur.trace, step: { role: m.side, index } }
      if (isSend && isQueueCapExceeded(out.length + 1, maxQueueDepth)) {
        reportCap("queue-cap-exceeded", location, `Channel ${m.role.name}->${m.partner.name} reached maxQueueDepth=${maxQueueDepth}.`, trace)
        continue
      }

      const newOut = isSend ? [...out, { message: step.message, ...(step.payloadType !== undefined ? { payloadType: step.payloadType } : {}) }] : out
      const newIncoming = isSend ? incoming : incoming.slice(1)
      enqueue({
        stateA: isA ? step.to : cur.stateA,
        stateB: isA ? cur.stateB : step.to,
        qAB: isA ? newOut : newIncoming,
        qBA: isA ? newIncoming : newOut,
        trace,
      })
    }

    // A receive-only role cannot move past an incompatible FIFO head.
    if (!moved && head !== undefined && available.length > 0) {
      const expected = available.map(({ step }) => step)
      const named = expected.filter((step) => step.message === head.message)
      const typeMismatch = named.length > 0
      findings.push({
        severity: "error",
        code: typeMismatch ? "type-mismatch" : "unexpected-message",
        location,
        message: typeMismatch
          ? `Message "${head.message}" payload type "${head.payloadType}" matches none of the expected types [${named.map((step) => step.payloadType).join(", ")}].`
          : `Role "${m.role.name}" cannot receive "${head.message}" before [${[...new Set(expected.map((step) => step.message))].join(", ")}].`,
        ...witness(cur.trace, roleA, roleB),
      })
      return { moved: false, blocked: true }
    }
    return { moved, blocked: false }
  }

  for (let head = 0; head < queue.length; head += 1) {
    const cur = queue[head]!
    const resA = stepRole(cur, a)
    const resB = stepRole(cur, b)
    if (resA.moved || resB.moved || resA.blocked || resB.blocked || (a.terminals.has(cur.stateA) && b.terminals.has(cur.stateB))) continue
    findings.push({
      severity: "error",
      code: "deadlock",
      location: `${cur.stateA}|${cur.stateB}`,
      message: `Session deadlock at (${roleA.name}=${cur.stateA}, ${roleB.name}=${cur.stateB}) with pending A->B=${cur.qAB.length}, B->A=${cur.qBA.length}.`,
      ...witness(cur.trace, roleA, roleB),
    })
  }

  const inconclusive = caps.size > 0
  const unreachableStatesA = inconclusive ? [] : unreachableStates(a, findings)
  const unreachableStatesB = inconclusive ? [] : unreachableStates(b, findings)
  return {
    ok: !inconclusive && findings.every((f) => f.severity !== "error"),
    inconclusive,
    exploredStates: visited.size,
    unreachableStatesA,
    unreachableStatesB,
    findings,
  }
}

/** Check direct syntactic duality of two single-step session labels. */
export const areDualSteps = (stepA: SessionStep, stepB: SessionStep): boolean =>
  isDualDirection(stepA.direction, stepB.direction) && stepA.message === stepB.message && matchesPayload(stepA, stepB)
