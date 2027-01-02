import { onlyPresence } from "../../react/ref-presence"
import { heapKey } from "../../react/bindings"
import { sameValueZero, MAP_DATA } from "./map-host"
import { runTreePass } from "./pass"
import { line, type RunState, type RuntimeEvent, type Value } from "../../react/model"
import { calc, concrete } from "../../react/values"
import { lowerCommitRead, workFrame, type CommitAccess } from "./commit-composition"
import { mountTree, refAddress, type CommitPath } from "./commit-runtime"
import { type DeepEvidence, withInputs } from "./evidence"
import { apiName, calls, sourcePath, type Fiber, type TreePath } from "./runtime"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"

const ATTACH = "commit-order-layout-reads-unattached-ref"
const CHILD = "commit-order-child-reads-parent-layout"
const PASSIVE = "commit-order-layout-reads-passive"
const RENDER = "commit-order-render-reads-uncommitted-ref"
const FLUSH = "commit-order-flush-sync-in-lifecycle"

type CommitPhase = CommitAccess["phase"]
interface Access {
  readonly source: "render" | "layout" | "insertion" | "passive" | "attach" | "handle"
  readonly key?: Value
  readonly id: number
  readonly fiber: Fiber
  readonly phase: CommitPhase
  readonly event: Extract<RuntimeEvent, { kind: "read" | "write" }>
}

const inParent = (parent: Fiber, child: Fiber): boolean => {
  for (let next = child.parent; next !== undefined; next = next.parent) if (next === parent) return true
  return false
}

const classify = (read: Access, writer: Access): string | undefined => {
  if (read.phase === "render" && writer.phase !== "render") return RENDER
  if (read.phase === "layout" && writer.phase === "passive") return PASSIVE
  if (read.phase === "layout" && writer.source === "attach") return ATTACH
  if (read.phase === "layout" && writer.phase === "layout" && inParent(writer.fiber, read.fiber)) return CHILD
  return undefined
}

const accessEvents = (tree: TreePath, mounted: CommitPath): readonly Access[] => {
  const output: Access[] = []
  const push = (events: readonly RuntimeEvent[], phase: CommitPhase, fiber: Fiber, source: Access["source"] = phase) => {
    for (const event of events) {
      if (event.kind === "map-entry") {
        const address = heapKey(event.receiver, MAP_DATA)
        const access = event.operation === "lookup" ? { ...event, kind: "read" as const, address } : { ...event, kind: "write" as const, address }
        output.push({ id: output.length + 1, source, phase, fiber, key: event.key, event: access })
      } else if (event.kind === "read" || event.kind === "write") {
        if (event.address.startsWith("[") && (JSON.parse(event.address) as string[])[1] === MAP_DATA) continue
        output.push({ id: output.length + 1, source, phase, fiber, event })
      }
    }
  }
  for (const fiber of tree.fibers) push(fiber.renderEvents, "render", fiber)
  for (const stage of mounted.stages) {
    if (stage.kind === "detach" || stage.kind === "cleanup") continue
    const phase = stage.kind === "attach" ? "layout" : stage.kind
    const handle = stage.kind === "layout" && calls(stage.fiber.renderEvents).some((c) => c.node === stage.node && apiName(c.target) === "react:useImperativeHandle")
    push(stage.events, phase, stage.fiber, handle ? "handle" : stage.kind)
  }
  return output
}

const referenceAddresses = (tree: TreePath, accesses: readonly Access[]): ReadonlySet<string> => {
  const ids = new Set<string>()
  for (const row of tree.state.refs) if (row.ref.kind === "heap") ids.add(row.ref.id)
  for (let size = -1; size < ids.size;) {
    size = ids.size
    for (const [key, value] of tree.state.heap) {
      const [receiver] = JSON.parse(key) as [string, string]
      if (ids.has(receiver) && value.kind === "heap") ids.add(value.id)
    }
    for (const row of accesses) {
      if (!row.event.address.startsWith("[")) continue
      const [receiver] = JSON.parse(row.event.address) as [string, string]
      const value = concrete(row.event.value)
      if (ids.has(receiver) && value.kind === "heap") ids.add(value.id)
    }
  }
  return new Set(
    accesses.flatMap((row) => {
      if (!row.event.address.startsWith("[")) return []
      const [id, key] = JSON.parse(row.event.address) as [string, string]
      return ids.has(id) && (key === "current" ? row.event.address === refAddress(id) : true) ? [row.event.address] : []
    })
  )
}

const available = (value: Value): boolean | undefined => {
  const tested = calc("nullish", value)
  return tested.kind === "literal" ? !tested.value : undefined
}

const phaseLabel = (row: Access): string => {
  const phase = {
    render: " render",
    layout: ".useLayoutEffect",
    passive: ".useEffect",
    insertion: ".useInsertionEffect",
    handle: ".useImperativeHandle",
    attach: " ref attachment",
  }
  return row.fiber.rt.component.name + phase[row.source]
}

const checkRead = async (
  read: Access,
  addresses: readonly Access[],
  writer: Access,
  state: RunState,
  code: string,
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions
): Promise<void> => {
  const { event, fiber } = read
  const firstWrite = addresses.find((entry) => entry.event.kind === "write")
  const initial = firstWrite?.event.kind === "write" ? available(firstWrite.event.before) : available(event.value)
  const transfers = addresses.flatMap((entry): CommitAccess[] => {
    if (entry.event.kind === "read") return [{ id: entry.id, phase: entry.phase, access: "read" }]
    const published = available(entry.event.value)
    return published === undefined ? [] : [{ id: entry.id, phase: entry.phase, access: published ? "publish" : "clear" }]
  })
  const consumer = `${phaseLabel(read)} (${sourcePath(event.node)}:${line(event.node)})`
  const producer = `${phaseLabel(writer)} (${sourcePath(writer.event.node)}:${line(writer.event.node)})`
  const probe = read.phase === "render" && event.kind === "read" && onlyPresence(event, fiber.renderEvents)
  const detail = probe
    ? "The render tests for an empty ref and does not consume the absent payload."
    : "The scheduled read observes an available ref or registry slot on initial commit."
  const describe = (inputs: string) => ({
    message: `${consumer} reads ${event.node.getText()} before ${producer} publishes it.`,
    counterexample: withInputs(`Mount -> ${consumer} sees an empty ref or registry slot -> ${producer} fills the same location.`, inputs),
    witness: [`${consumer} reads ${event.node.getText()}`, `${producer} writes the same location`],
  })
  const keyMatch = read.key && writer.key ? sameValueZero(read.key, writer.key) : true
  if (keyMatch === false) return
  if (initial !== undefined && transfers.length === addresses.length && keyMatch === true) {
    const proposition = lowerCommitRead(transfers, read.id, initial, probe)
    await evidence.project(fiber.rt, opts, code, event.node, state, "react/RenderCommit", proposition, detail, describe)
  } else {
    // A symbolic candidate is only a publisher on paths where it actually
    // writes a present value, including paths guarded by a sibling fiber.
    let conflict = probe ? calc("!", calc("nullish", event.value)) : calc("and", calc("nullish", event.value), calc("!", calc("nullish", writer.event.value)))
    if (read.key && writer.key && keyMatch === undefined) {
      const equal = calc("or", calc("same", read.key, writer.key), calc("===", read.key, writer.key))
      conflict = calc("and", equal, conflict)
    }
    await evidence.obligation(fiber.rt, opts, code, event.node, state, conflict, detail, describe)
  }
}

const verifyOrder = async (path: TreePath, mount: CommitPath, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const accesses = accessEvents(path, mount)
  const refAddresses = referenceAddresses(path, accesses)
  for (const address of refAddresses) {
    const subject = accesses.filter((a) => a.event.address === address)
    const writes = subject.filter((w) => w.event.kind === "write" && available(w.event.value) !== false)
    for (const read of subject) {
      if (read.event.kind !== "read") continue
      const candidates = writes.flatMap((writer) => {
        const code = classify(read, writer)
        return code === undefined ? [] : [{ writer, code }]
      })
      for (const { writer, code } of candidates) {
        if (read.id > writer.id && available(read.event.value) !== true) continue
        const slot = read.key === undefined ? subject : subject.filter((entry) => entry.key && read.key && sameValueZero(entry.key, read.key) === true)
        await checkRead(read, slot, writer, mount.state, code, evidence, opts)
      }
    }
  }
  for (const fiber of path.fibers) {
    const events = [...fiber.renderEvents, ...mount.stages.filter((s) => s.fiber === fiber).flatMap((s) => s.events)]
    for (const call of calls(events)) {
      if (apiName(call.target) !== "host:flushSync" || call.phase === "callback") continue
      await evidence.project(
        fiber.rt,
        opts,
        FLUSH,
        call.node,
        mount.state,
        "react/RenderCommit",
        "FlushAllowed(" + workFrame(call.phase) + ")",
        "The flushSync call runs outside a React lifecycle phase.",
        (inputs) => ({
          message: `flushSync executes during React ${call.phase}.`,
          counterexample: withInputs(`${fiber.rt.component.name} enters ${call.phase} -> flushSync attempts a nested synchronous commit.`, inputs),
        })
      )
    }
  }
}

export const verifyCommitOrder = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "commit-order", [CHILD, ATTACH, PASSIVE, RENDER, FLUSH], async (source, evidence) => {
    for (const tree of source.paths) {
      if (tree.server && opts.renderEnvironment === "server") continue
      for (const mount of await mountTree(tree)) if (mount.kind === "done") await verifyOrder(tree, mount.value, evidence, opts)
    }
  })
