import type { Mounted, MountResult } from "./mount"
import type { Branch, RenderIssue, Site } from "./render-ir"
import { and, asConstant, collectTerms, equal, equalTerms, FALSE, integerGreater, not, or, textEqual, TRUE, ZERO, type Origin, type Term } from "./terms"

export interface Difference {
  readonly site: Site
  readonly path: string
  readonly description: string
  readonly term: Term
  readonly conditions: readonly Term[]
  readonly origins: readonly Origin[]
  readonly suppressed: boolean
  readonly details?: { readonly server?: Term; readonly client?: Term }
  readonly repeat?: boolean
}

export interface Comparison {
  readonly differences: Difference[]
  readonly issues: (RenderIssue & { readonly conditions: readonly Term[]; readonly external?: string })[]
}

interface Pair {
  readonly output: Comparison
  readonly conditions: readonly Term[]
  readonly origins: readonly Origin[]
  readonly root: Site
  readonly repetition: boolean
}

const originList = (terms: readonly Term[]): Origin[] => collectTerms(terms).variables.flatMap((v) => (v.origin ? [v.origin] : []))

const change = (pair: Pair, site: Site, path: string, description: string, term: Term, suppression = FALSE as Term, details?: Difference["details"]): void => {
  if (asConstant(term) === false) return
  const observedOrigins = originList([term])
  const origins = observedOrigins.length ? observedOrigins : [...originList(pair.conditions), ...pair.origins]
  const active = and(term, not(suppression))
  const unreported = and(term, suppression)
  for (const [condition, suppressed] of [
    [active, false],
    [unreported, true],
  ] as const) {
    if (asConstant(condition) !== false)
      pair.output.differences.push({
        site,
        path,
        description,
        origins,
        term: condition,
        suppressed,
        conditions: pair.conditions,
        details,
        repeat: pair.repetition,
      })
  }
}

const issue = (pair: Pair, site: Site, reason: string, external?: string): void => void pair.output.issues.push({ site, reason, conditions: pair.conditions, external })

const attributes = (pair: Pair, a: Extract<Mounted, { kind: "host" }>, b: Extract<Mounted, { kind: "host" }>, path: string): void => {
  for (const problem of [...a.attrIssues, ...b.attrIssues]) issue(pair, problem.site, problem.reason)
  const oldAttrs = new Map(a.attrs.map((attr) => [attr.name, attr]))
  const newAttrs = new Map(b.attrs.map((attr) => [attr.name, attr]))
  for (const name of new Set([...oldAttrs.keys(), ...newAttrs.keys()])) {
    const old = oldAttrs.get(name)
    const next = newAttrs.get(name)
    const l = old?.present ?? FALSE
    const r = next?.present ?? FALSE
    const changed = or(not(equal(l, r)), old && next && !equalTerms(old.value, next.value) ? and(l, r, not(textEqual(old.value, next.value))) : FALSE)
    change(pair, a.site, path, `Host attribute ${name} differs`, changed, b.suppress, { server: old?.value, client: next?.value })
  }
}

type Repeated = Extract<Mounted, { kind: "repeat" }>
const repeatPair = (pair: Pair, a: Repeated, b: Repeated, path: string): void => {
  // Corresponding occurrences share one index variable. This permits arbitrary
  // shared array lengths and callback control flow without an unroll bound.
  if (a.source.origin !== b.source.origin || !equalTerms(a.source.offset, b.source.offset) || !equalTerms(a.index, b.index)) {
    issue(pair, a.loc, "The two repetition ranges do not share an index model.")
    return
  }
  if (!equalTerms(a.source.length, b.source.length)) {
    issue(pair, a.loc, "Differing symbolic repetition lengths require output sequence alignment.")
  }
  for (const left of a.cases) {
    for (const right of b.cases) {
      const conditions = [...pair.conditions, ...left.state.guards, ...right.state.guards]
      const repeated: Pair = { ...pair, conditions, repetition: true, origins: [...pair.origins, ...left.state.origins, ...right.state.origins] }
      for (const problem of [...left.state.issues, ...right.state.issues]) issue(repeated, problem.site, problem.reason)
      compareSequence(repeated, left.value.nodes, right.value.nodes, `${path}[*]`, FALSE)
    }
  }
}

const nonempty = (pair: Pair, repeat: Repeated, path: string): void => {
  for (const item of repeat.cases) {
    const local: Pair = { ...pair, repetition: true, conditions: [...pair.conditions, ...item.state.guards], origins: [...pair.origins, ...item.state.origins] }
    for (const node of item.value.nodes) {
      if (node.kind === "repeat") nonempty(local, node, path + "[*]")
      else if (node.kind === "opaque") issue(local, node.site, node.reason, node.external)
      else change(local, node.site, path, "One render mounts a repeated child absent from the other render", integerGreater(repeat.source.length, ZERO))
    }
  }
}

const compareSequence = (pair: Pair, ssr: readonly Mounted[], csr: readonly Mounted[], path: string, suppressText: Term): void => {
  for (let i = 0; i < Math.max(ssr.length, csr.length); i++) {
    const a = ssr[i]
    const b = csr[i]
    const current = `${path}/${i}`
    if (a?.kind === "opaque" || b?.kind === "opaque") {
      if (a?.kind === "opaque") issue(pair, a.site, a.reason, a.external)
      if (b?.kind === "opaque") issue(pair, b.site, b.reason, b.external)
      // Unresolved components can emit a fragment of any length.
      return
    }
    if (a?.kind === "repeat" || b?.kind === "repeat") {
      if (a?.kind === "repeat" && b?.kind === "repeat") {
        repeatPair(pair, a, b, current)
        continue
      }
      const repeated = a?.kind === "repeat" ? a : (b as Repeated)
      if ((a === undefined || b === undefined) && i === Math.max(ssr.length, csr.length) - 1) nonempty(pair, repeated, current)
      else issue(pair, repeated.loc, "A repeated sequence cannot yet be aligned with different sibling structure.")
      return
    }
    if (a?.kind === "fault" && b?.kind === "fault") {
      issue(pair, a.site, "Both initial renders can terminate before mounting.")
      continue
    }
    if (!a || !b || a.kind !== b.kind) {
      change(
        pair,
        a?.site ?? b?.site ?? pair.root,
        current,
        a?.kind === "fault" || b?.kind === "fault" ? "One initial render terminates before mounting" : "Initial child structure differs",
        TRUE,
        (!a || !b) && (a?.kind ?? b?.kind) === "text" && ssr.length <= 1 && csr.length <= 1 ? suppressText : FALSE
      )
      continue
    }
    if (a.kind === "text" && b.kind === "text") {
      if (!equalTerms(a.value, b.value)) change(pair, a.site, current, "Initial text differs", not(textEqual(a.value, b.value)), suppressText, { server: a.value, client: b.value })
      continue
    }
    if (a.kind === "host" && b.kind === "host") {
      if (a.tag !== b.tag) {
        change(pair, a.site, current, `Server mounts <${a.tag}> and client mounts <${b.tag}>`, TRUE)
        continue
      }
      attributes(pair, a, b, current + `<${a.tag}>`)
      compareSequence(pair, a.children, b.children, current + `<${a.tag}>`, b.suppress)
    }
  }
}

export const compareMounts = (server: Branch<MountResult>, client: Branch<MountResult>, root: Site, output: Comparison): void => {
  const pair: Pair = {
    root,
    output,
    conditions: [...server.state.guards, ...client.state.guards],
    origins: [...server.state.origins, ...client.state.origins],
    repetition: false,
  }
  for (const problem of [...server.state.issues, ...client.state.issues]) {
    issue({ ...pair, conditions: [...pair.conditions, ...(problem.conditions ?? [])] }, problem.site, problem.reason)
  }
  compareSequence(pair, server.value.nodes, client.value.nodes, "", FALSE)
}
