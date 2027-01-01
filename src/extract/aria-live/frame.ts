import type { AriaLiveEvent, AriaLivePoliteness } from "../../check/aria-live"
import { knownArray } from "../../verify/react/bindings"
import { concrete, knownSame } from "../../verify/react/values"
import { line, type Element, type Value } from "../../verify/react/model"
import { sameLineage } from "../../verify/deep/react-tree/react-keys"
import { sourcePath, type HostElement, type TreePath } from "../../verify/deep/react-tree/runtime"

interface Region {
  readonly host: HostElement
  readonly mode: AriaLivePoliteness
  readonly busy: boolean
  readonly message: string
  readonly stamp: string
}
export interface Observation {
  readonly regions: ReadonlyMap<string, Region>
  readonly events: readonly AriaLiveEvent[]
  readonly issues: readonly string[]
  readonly sites: ReadonlyMap<string, string>
}
export const empty = (): Observation => ({ regions: new Map(), events: [], issues: [], sites: new Map() })
const prop = (el: Element, name: string): string | undefined => {
  const raw = el.props.get(name)
  if (!raw) return ""
  const v = concrete(raw)
  if (v.kind !== "literal") return undefined
  return v.value == null ? "" : String(v.value).toLowerCase()
}

const modeOf = (el: Element): AriaLivePoliteness | undefined => {
  const live = prop(el, "aria-live")
  if (live === "polite" || live === "assertive" || live === "off") return live
  if (live !== "") return undefined
  const role = prop(el, "role")
  if (role === undefined) return undefined
  if (role === "status" || role === "log" || (!role && el.tag === "output")) return "polite"
  return role === "alert" ? "assertive" : "off"
}
const visibility = (node: Element) => {
  const hidden = node.props.get("hidden")
  if (hidden) {
    const value = concrete(hidden)
    if (value.kind !== "literal") return undefined
    if (value.value) return false
  }
  const aria = prop(node, "aria-hidden")
  return aria === undefined ? undefined : aria !== "true" && node.tag !== "script" && node.tag !== "style"
}
const text = (tree: TreePath, el: Element) => {
  const pieces: string[] = []
  const seen = new Set<string>()
  const visit = (raw: Value): boolean => {
    const v = concrete(raw)
    if (v.kind === "literal") {
      if (v.value != null && typeof v.value !== "boolean") pieces.push(String(v.value))
      return true
    }
    if (v.kind === "jsx") {
      const visible = visibility(v)
      if (visible === false) return true
      if (visible === undefined || v.props.has("dangerouslySetInnerHTML") || v.props.has("aria-label")) return false
      const component = tree.fibers.find((f) => f.element === v)
      if (component) return component.hidden || visit(component.view.output)
      if (v.tag !== "Fragment" && v.type?.kind !== "literal") return false
      return children(v)
    }
    const list = v.kind === "list" ? v.materialized : knownArray(tree.state, v)
    if (!list) return false
    if (v.kind === "heap") {
      if (seen.has(v.id)) return false
      seen.add(v.id)
    }
    const complete = list.every(visit)
    if (v.kind === "heap") seen.delete(v.id)
    return complete
  }
  const children = (node: Element): boolean => {
    const supplied = node.props.get("children")
    return node.children.length > 0 ? node.children.every(visit) : !supplied || visit(supplied)
  }
  if (el.props.has("dangerouslySetInnerHTML") || el.props.has("aria-label") || !children(el)) return
  return pieces.join("").trim()
}
const where = (host: HostElement) => sourcePath(host.node.node) + ":" + line(host.node.node)
export const observe = (tree: TreePath, before: Observation, timeMs: number): Observation => {
  const regions = new Map<string, Region>()
  const issues = [...before.issues]
  const events = [...before.events]
  const sites = new Map(before.sites)
  const drop = (r: Region) => events.push({ kind: "unmount", regionId: r.stamp, timeMs })
  for (const host of tree.hosts) {
    if (host.hidden) continue
    const mode = modeOf(host.node)
    if (mode === "off") continue
    const ancestors = host.lineage.filter((el) => el.type?.kind === "literal")
    const visible = ancestors.map(visibility)
    if (visible.includes(false)) continue
    const busyStates = ancestors.map((el) => prop(el, "aria-busy"))
    const busy = busyStates.includes("true")
    const rendered = text(tree, host.node)
    const relevant = prop(host.node, "aria-relevant")
    const old = before.regions.get(host.id)
    const same = old ? knownSame(sameLineage(old.host.lineage, host.lineage), { kind: "literal", value: true }) : false
    if (
      !mode ||
      visible.includes(undefined) ||
      busyStates.includes(undefined) ||
      rendered === undefined ||
      same === undefined ||
      !["", "additions text", "text additions", "all", "text"].includes(relevant ?? "?")
    ) {
      issues.push(where(host) + " has unresolved live-region text, identity or accessibility state.")
      continue
    }
    if (!same && old) drop(old)
    const stamp = same && old ? old.stamp : host.id + "#" + events.length
    sites.set(stamp, where(host))
    if (!same) events.push({ kind: "mount", timeMs, regionId: stamp, politeness: mode })
    const prior = same && old ? old.message : ""
    // A region initially containing text does not establish a separate
    // announcement. Busy regions expose their combined delta when ready.
    if (same && !busy && rendered !== prior && (rendered !== "" || relevant === "all"))
      events.push({ kind: "announce", timeMs, regionId: stamp, politeness: mode, message: rendered })
    regions.set(host.id, { host, mode, busy, message: busy ? prior : rendered, stamp })
  }
  for (const [id, old] of before.regions) if (!regions.has(id)) drop(old)
  return { regions, events, issues, sites }
}
