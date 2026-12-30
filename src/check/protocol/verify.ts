// lemmascript-exempt(io-adapter): P6 declarative async session-type FSM verifier (dual send/recv, deadlock, orphan messages, completeness).
import { isDualDirection, isProtocolClean, isQueueCapExceeded } from "./rules"
import type { ProtocolFinding, ProtocolReport, SessionProtocolOptions, SessionRole, SessionStep } from "./types"

interface QueuedMessage {
  readonly message: string
  readonly payloadType?: string
}

interface ProductState {
  readonly stateA: string
  readonly stateB: string
  readonly qAB: readonly QueuedMessage[]
  readonly qBA: readonly QueuedMessage[]
  readonly trace: readonly string[]
}

const DEFAULT_MAX_QUEUE_DEPTH = 4
const DEFAULT_MAX_PRODUCT_STATES = 2000

const fmtMsg = (m: QueuedMessage): string => (m.payloadType !== undefined ? `${m.message}:${m.payloadType}` : m.message)

const productKey = (s: ProductState): string => `${s.stateA}|${s.stateB}|[${s.qAB.map(fmtMsg).join(",")}]|[${s.qBA.map(fmtMsg).join(",")}]`

const buildOutgoing = (role: SessionRole): Map<string, SessionStep[]> => {
  const map = new Map<string, SessionStep[]>()
  for (const st of role.states) map.set(st, [])
  for (const step of role.steps) {
    const list = map.get(step.from)
    if (list !== undefined) list.push(step)
  }
  return map
}

const validateRole = (role: SessionRole, findings: ProtocolFinding[]): void => {
  const stateSet = new Set(role.states)
  if (!stateSet.has(role.initial)) {
    findings.push({
      severity: "error",
      code: "invalid-initial",
      location: role.name,
      message: `Role "${role.name}" initial state "${role.initial}" is not in states.`,
    })
  }
  for (const step of role.steps) {
    if (!stateSet.has(step.from) || !stateSet.has(step.to)) {
      findings.push({
        severity: "error",
        code: "invalid-target",
        location: `${role.name}:${step.from}->${step.to}`,
        message: `Role "${role.name}" step "${step.message}" references unknown state.`,
      })
    }
  }
}

const checkRecvMatch = (
  expected: SessionStep,
  head: QueuedMessage,
  receiverName: string,
  trace: readonly string[],
  findings: ProtocolFinding[]
): boolean => {
  if (expected.message !== head.message) {
    findings.push({
      severity: "error",
      code: "unexpected-message",
      location: `${receiverName}:${expected.from}`,
      message: `Role "${receiverName}" expects "${expected.message}" but received "${head.message}".`,
      trace,
    })
    return false
  }
  if (expected.payloadType !== undefined && head.payloadType !== undefined && expected.payloadType !== head.payloadType) {
    findings.push({
      severity: "error",
      code: "type-mismatch",
      location: `${receiverName}:${expected.from}`,
      message: `Message "${head.message}" payload type "${head.payloadType}" does not match expected "${expected.payloadType}".`,
      trace,
    })
    return false
  }
  return true
}

/** Verify composition of two async session-type FSM roles for duality, deadlock, orphan messages, and completeness. */
export const verifySessionProtocol = (roleA: SessionRole, roleB: SessionRole, options?: SessionProtocolOptions): ProtocolReport => {
  const maxQueueDepth = options?.maxQueueDepth ?? DEFAULT_MAX_QUEUE_DEPTH
  const maxProductStates = options?.maxProductStates ?? DEFAULT_MAX_PRODUCT_STATES
  const findings: ProtocolFinding[] = []
  validateRole(roleA, findings)
  validateRole(roleB, findings)

  const outA = buildOutgoing(roleA)
  const outB = buildOutgoing(roleB)
  const termA = new Set(roleA.terminalStates)
  const termB = new Set(roleB.terminalStates)
  const seenA = new Set<string>([roleA.initial])
  const seenB = new Set<string>([roleB.initial])
  const deadlockedKeys = new Set<string>()
  const orphanKeys = new Set<string>()
  let inconclusive = false

  const start: ProductState = { stateA: roleA.initial, stateB: roleB.initial, qAB: [], qBA: [], trace: [] }
  const visited = new Set<string>([productKey(start)])
  const queue: ProductState[] = [start]
  let head = 0

  const enqueue = (next: ProductState): boolean => {
    const key = productKey(next)
    if (visited.has(key)) return true
    if (visited.size >= maxProductStates) {
      inconclusive = true
      findings.push({
        severity: "inconclusive",
        code: "state-cap-exceeded",
        location: `${roleA.name}×${roleB.name}`,
        message: `Protocol exploration hit maxProductStates=${maxProductStates}; result is inconclusive.`,
      })
      return false
    }
    visited.add(key)
    seenA.add(next.stateA)
    seenB.add(next.stateB)
    queue.push(next)
    return true
  }

  while (head < queue.length && !inconclusive) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) break
    const curKey = productKey(cur)
    const stepsA = outA.get(cur.stateA) ?? []
    const stepsB = outB.get(cur.stateB) ?? []
    const isEndA = termA.has(cur.stateA)
    const isEndB = termB.has(cur.stateB)

    // Both terminal with pending messages => orphan message!
    if (isEndA && isEndB && (cur.qAB.length > 0 || cur.qBA.length > 0)) {
      if (!orphanKeys.has(curKey)) {
        orphanKeys.add(curKey)
        const pending = [...cur.qAB.map((m) => `A->B:${fmtMsg(m)}`), ...cur.qBA.map((m) => `B->A:${fmtMsg(m)}`)]
        findings.push({
          severity: "error",
          code: "orphan-message",
          location: `${cur.stateA}|${cur.stateB}`,
          message: `Protocol terminated with unconsumed message(s): ${pending.join(", ")}.`,
          trace: cur.trace,
        })
      }
      continue
    }

    let moved = false
    let recvMismatchOnA = false
    let recvMismatchOnB = false

    // Role A steps.
    for (const step of stepsA) {
      if (step.direction === "send") {
        const nextLen = cur.qAB.length + 1
        if (isQueueCapExceeded(nextLen, maxQueueDepth)) {
          inconclusive = true
          findings.push({
            severity: "inconclusive",
            code: "queue-cap-exceeded",
            location: `${roleA.name}:${step.from}`,
            message: `Channel ${roleA.name}->${roleB.name} exceeded maxQueueDepth=${maxQueueDepth}.`,
            trace: cur.trace,
          })
          break
        }
        moved = true
        const msg: QueuedMessage = { message: step.message, ...(step.payloadType !== undefined ? { payloadType: step.payloadType } : {}) }
        if (!enqueue({ stateA: step.to, stateB: cur.stateB, qAB: [...cur.qAB, msg], qBA: cur.qBA, trace: [...cur.trace, `${roleA.name}!${fmtMsg(msg)}`] })) break
      } else if (cur.qBA.length > 0) {
        const incoming = cur.qBA[0]
        if (incoming !== undefined && incoming.message === step.message) {
          if (checkRecvMatch(step, incoming, roleA.name, cur.trace, findings)) {
            moved = true
            if (!enqueue({ stateA: step.to, stateB: cur.stateB, qAB: cur.qAB, qBA: cur.qBA.slice(1), trace: [...cur.trace, `${roleA.name}?${fmtMsg(incoming)}`] })) break
          } else {
            recvMismatchOnA = true
          }
        }
      }
    }

    // If A has a waiting message and none of its recv steps matched the message name, flag unexpected-message.
    if (!inconclusive && cur.qBA.length > 0) {
      const incoming = cur.qBA[0]
      const recvSteps = stepsA.filter((s) => s.direction === "recv")
      if (incoming !== undefined && recvSteps.length > 0 && !recvSteps.some((s) => s.message === incoming.message) && !recvMismatchOnA) {
        if (isEndB || !stepsA.some((s) => s.direction === "send")) {
          const firstRecv = recvSteps[0]
          if (firstRecv !== undefined) {
            checkRecvMatch(firstRecv, incoming, roleA.name, cur.trace, findings)
            recvMismatchOnA = true
          }
        }
      } else if (incoming !== undefined && isEndA && !orphanKeys.has(curKey)) {
        orphanKeys.add(curKey)
        findings.push({
          severity: "error",
          code: "orphan-message",
          location: `${roleA.name}:${cur.stateA}`,
          message: `Role "${roleA.name}" terminated while message "${fmtMsg(incoming)}" remained unconsumed.`,
          trace: cur.trace,
        })
      }
    }

    // Role B steps.
    for (const step of stepsB) {
      if (inconclusive) break
      if (step.direction === "send") {
        const nextLen = cur.qBA.length + 1
        if (isQueueCapExceeded(nextLen, maxQueueDepth)) {
          inconclusive = true
          findings.push({
            severity: "inconclusive",
            code: "queue-cap-exceeded",
            location: `${roleB.name}:${step.from}`,
            message: `Channel ${roleB.name}->${roleA.name} exceeded maxQueueDepth=${maxQueueDepth}.`,
            trace: cur.trace,
          })
          break
        }
        moved = true
        const msg: QueuedMessage = { message: step.message, ...(step.payloadType !== undefined ? { payloadType: step.payloadType } : {}) }
        if (!enqueue({ stateA: cur.stateA, stateB: step.to, qAB: cur.qAB, qBA: [...cur.qBA, msg], trace: [...cur.trace, `${roleB.name}!${fmtMsg(msg)}`] })) break
      } else if (cur.qAB.length > 0) {
        const incoming = cur.qAB[0]
        if (incoming !== undefined && incoming.message === step.message) {
          if (checkRecvMatch(step, incoming, roleB.name, cur.trace, findings)) {
            moved = true
            if (!enqueue({ stateA: cur.stateA, stateB: step.to, qAB: cur.qAB.slice(1), qBA: cur.qBA, trace: [...cur.trace, `${roleB.name}?${fmtMsg(incoming)}`] })) break
          } else {
            recvMismatchOnB = true
          }
        }
      }
    }

    if (!inconclusive && cur.qAB.length > 0) {
      const incoming = cur.qAB[0]
      const recvSteps = stepsB.filter((s) => s.direction === "recv")
      if (incoming !== undefined && recvSteps.length > 0 && !recvSteps.some((s) => s.message === incoming.message) && !recvMismatchOnB) {
        if (isEndA || !stepsB.some((s) => s.direction === "send")) {
          const firstRecv = recvSteps[0]
          if (firstRecv !== undefined) {
            checkRecvMatch(firstRecv, incoming, roleB.name, cur.trace, findings)
            recvMismatchOnB = true
          }
        }
      } else if (incoming !== undefined && isEndB && !orphanKeys.has(curKey)) {
        orphanKeys.add(curKey)
        findings.push({
          severity: "error",
          code: "orphan-message",
          location: `${roleB.name}:${cur.stateB}`,
          message: `Role "${roleB.name}" terminated while message "${fmtMsg(incoming)}" remained unconsumed.`,
          trace: cur.trace,
        })
      }
    }

    // Deadlock: no progress possible and not both terminal.
    if (!moved && !recvMismatchOnA && !recvMismatchOnB && !(isEndA && isEndB) && !deadlockedKeys.has(curKey) && !orphanKeys.has(curKey)) {
      deadlockedKeys.add(curKey)
      findings.push({
        severity: "error",
        code: "deadlock",
        location: `${cur.stateA}|${cur.stateB}`,
        message: `Session deadlock at (${roleA.name}=${cur.stateA}, ${roleB.name}=${cur.stateB}) with pending A->B=${cur.qAB.length}, B->A=${cur.qBA.length}.`,
        trace: cur.trace,
      })
    }
  }

  const unreachableStatesA = inconclusive ? [] : roleA.states.filter((s) => !seenA.has(s)).sort()
  const unreachableStatesB = inconclusive ? [] : roleB.states.filter((s) => !seenB.has(s)).sort()
  for (const s of unreachableStatesA) {
    findings.push({
      severity: "error",
      code: "unreachable-branch",
      location: `${roleA.name}:${s}`,
      message: `Role "${roleA.name}" state "${s}" is never reached in paired composition (incomplete protocol).`,
    })
  }
  for (const s of unreachableStatesB) {
    findings.push({
      severity: "error",
      code: "unreachable-branch",
      location: `${roleB.name}:${s}`,
      message: `Role "${roleB.name}" state "${s}" is never reached in paired composition (incomplete protocol).`,
    })
  }

  const errorCount = findings.filter((f) => f.severity === "error").length
  return {
    ok: !inconclusive && isProtocolClean(errorCount),
    inconclusive,
    exploredStates: visited.size,
    unreachableStatesA,
    unreachableStatesB,
    findings,
  }
}

/** Check direct syntactic duality of two single-step session labels. */
export const areDualSteps = (stepA: SessionStep, stepB: SessionStep): boolean =>
  isDualDirection(stepA.direction, stepB.direction) &&
  stepA.message === stepB.message &&
  (stepA.payloadType === undefined || stepB.payloadType === undefined || stepA.payloadType === stepB.payloadType)
