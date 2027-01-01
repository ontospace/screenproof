import type { Grammar, Pattern, Range } from "./regex-grammar"

interface Link {
  readonly to: number
  readonly ranges?: readonly Range[]
}
interface Edge {
  readonly to: number
  readonly ranges: readonly Range[]
  readonly id: number
}
type Graph = readonly (readonly Edge[])[]
interface Machine {
  readonly graph: Graph
  readonly start: number
  readonly ends: ReadonlySet<number>
  readonly assertionsInLoops: boolean
}
interface Segment {
  readonly start: number
  readonly end: number
}

class Thompson {
  readonly links: Link[][] = []
  assertsInLoop = false
  vertex(): number {
    if (this.links.length >= 240) throw new Error("The pattern automaton exceeds 240 control locations.")
    return this.links.push([]) - 1
  }
  link(from: number, to: number, ranges?: readonly Range[]): void {
    this.links[from]!.push(ranges === undefined ? { to } : { to, ranges })
  }
  nonempty(pattern: Pattern): Segment {
    const base = this.links.length
    const body = this.emit(pattern, true)
    const end = this.links.length
    const copy = new Map<number, number>()
    for (let i = base; i < end; i++) copy.set(i, this.vertex())
    for (let i = base; i < end; i++) {
      const original = this.links[i]!
      this.links[i] = []
      for (const edge of original) {
        const target = copy.get(edge.to)!
        this.link(i, edge.ranges === undefined ? edge.to : target, edge.ranges)
        this.link(copy.get(i)!, target, edge.ranges)
      }
    }
    return { start: body.start, end: copy.get(body.end)! }
  }
  emit(pattern: Pattern, repeated = false): Segment {
    const start = this.vertex()
    const end = this.vertex()
    if (pattern.kind === "char") this.link(start, end, pattern.ranges)
    else if (pattern.kind === "empty" || pattern.kind === "anchor") {
      this.link(start, end)
      if (repeated && pattern.kind === "anchor") this.assertsInLoop = true
    } else if (pattern.kind === "alt") {
      for (const child of pattern.children) {
        const edge = this.emit(child, repeated)
        this.link(start, edge.start)
        this.link(edge.end, end)
      }
    } else if (pattern.kind === "seq") {
      let previous = start
      for (const child of pattern.children) {
        const edge = this.emit(child, repeated)
        this.link(previous, edge.start)
        previous = edge.end
      }
      this.link(previous, end)
    } else if (pattern.kind === "repeat") {
      let previous = start
      for (let i = 0; i < pattern.min; i++) {
        const required = this.emit(pattern.child, repeated || !Number.isFinite(pattern.max))
        this.link(previous, required.start)
        previous = required.end
      }
      this.link(previous, end)
      if (Number.isFinite(pattern.max)) {
        for (let i = pattern.min; i < pattern.max; i++) {
          const body = this.nonempty(pattern.child)
          this.link(previous, body.start)
          previous = body.end
          this.link(previous, end)
        }
      } else {
        const body = this.nonempty(pattern.child)
        this.link(previous, body.start)
        this.link(body.end, previous)
      }
    }
    return { start, end }
  }
  compile(grammar: Grammar): Machine {
    const { start, end } = this.emit(grammar.tree)
    const graph: Edge[][] = []
    const ends = new Set<number>()
    let id = 0
    // Epsilon paths are kept distinct when they reach a consuming edge. An
    // edge records precisely one epsilon prefix and one character transition.
    for (let node = 0; node < this.links.length; node++) {
      const edges: Edge[] = []
      let traversed = 0
      const expand = (at: number, active: ReadonlySet<number>): void => {
        if (++traversed > 2400 || active.has(at)) throw new Error("The epsilon expansion exceeded the finite pattern budget.")
        if (at === end) ends.add(node)
        const visited = new Set([...active, at])
        for (const link of this.links[at]!) {
          if (link.ranges === undefined) expand(link.to, visited)
          else if (link.ranges.length > 0) edges.push({ to: link.to, ranges: link.ranges, id: ++id })
        }
      }
      expand(node, new Set())
      graph.push(edges)
    }
    return { graph, start, ends, assertionsInLoops: this.assertsInLoop }
  }
}

const commonSymbol = (...symbols: readonly (readonly Range[])[]): boolean => {
  const first = symbols[0]
  if (first === undefined) return false
  return first.some((range) => {
    let possible: readonly Range[] = [range]
    for (const next of symbols.slice(1))
      possible = possible.flatMap(([lo, hi]) =>
        next.flatMap(([a, b]) => {
          const from = Math.max(lo, a),
            to = Math.min(hi, b)
          return from <= to ? [[from, to] as const] : []
        })
      )
    return possible.length > 0
  })
}
const consumes = (p: Pattern): boolean =>
  p.kind === "char" || ((p.kind === "seq" || p.kind === "alt") && p.children.some(consumes)) || (p.kind === "repeat" && p.max > 0 && consumes(p.child))
const hasInteriorAssertions = (p: Pattern, prefix = false, suffix = false): boolean => {
  if (p.kind === "anchor") return p.where === "start" ? prefix : p.where === "end" ? suffix : true
  if (p.kind === "seq")
    return p.children.some((child, i) => hasInteriorAssertions(child, prefix || p.children.slice(0, i).some(consumes), suffix || p.children.slice(i + 1).some(consumes)))
  if (p.kind === "alt") return p.children.some((child) => hasInteriorAssertions(child, prefix, suffix))
  if (p.kind === "repeat") return hasInteriorAssertions(p.child, prefix || consumes(p.child), suffix || consumes(p.child))
  return false
}

const reach = (graph: Graph, start: number): Set<number> => {
  const seen = new Set([start])
  for (const at of seen) for (const edge of graph[at]!) seen.add(edge.to)
  return seen
}

interface Pair {
  readonly a: number
  readonly b: number
  readonly split: boolean
  readonly edges: readonly (readonly number[])[]
}
interface Triple {
  readonly a: number
  readonly b: number
  readonly c: number
  readonly edges: readonly (readonly number[])[]
}
export interface CostResult {
  readonly status: "holds" | "violated"
  readonly class: "no overlapping repetition" | "exponential ambiguity" | "polynomial ambiguity"
  readonly automatonStates: number
  readonly productStates: number
  readonly transitionPairs?: readonly (readonly number[])[]
  readonly origin?: readonly number[]
}
export const patternCost = (grammar: Grammar, max = 40000): CostResult | string => {
  try {
    const machine = new Thompson().compile(grammar)
    const { graph } = machine
    const reachable = [...reach(graph, machine.start)]
    const reachableFrom = new Map(reachable.map((vertex) => [vertex, reach(graph, vertex)]))
    const viable = reachable.filter((p) => [...machine.ends].some((end) => reachableFrom.get(p)!.has(end)))
    const cycles = viable.filter((p) => graph[p]!.some((e) => reachableFrom.get(e.to)?.has(p)))
    let productStates = 0,
      expanded = 0
    const tick = (): void => {
      if (++expanded > max * 8) throw new Error("The pattern-product transition budget was exceeded.")
    }
    const process = (): void => {
      if (++productStates > max) throw new Error("The pattern-product state budget was exceeded.")
    }
    const verdict = (cls: CostResult["class"], origin: readonly number[], edges: Pair["edges"]): CostResult | string =>
      machine.assertionsInLoops || hasInteriorAssertions(grammar.tree)
        ? "Interior assertions must be composed with positions before an abstract ambiguity result can be reported."
        : { status: "violated", class: cls, automatonStates: graph.length, productStates, origin, transitionPairs: edges }
    for (const p of cycles) {
      const queue: Pair[] = [{ a: p, b: p, split: false, edges: [] }]
      const seen = new Set([`${p}:${p}:false`])
      for (let i = 0; i < queue.length; i++) {
        const { a, b, split, edges } = queue[i]!
        process()
        if (a === p && b === p && split) return verdict("exponential ambiguity", [p, p], edges)
        for (const left of graph[a]!)
          for (const right of graph[b]!) {
            tick()
            if (!reachableFrom.get(left.to)?.has(p) || !reachableFrom.get(right.to)?.has(p) || !commonSymbol(left.ranges, right.ranges)) continue
            const differs = split || left.id !== right.id
            const key = `${left.to}:${right.to}:${differs}`
            if (!seen.has(key)) {
              seen.add(key)
              queue.push({ a: left.to, b: right.to, split: differs, edges: [...edges, [left.id, right.id]] })
            }
          }
      }
    }
    for (const p of cycles)
      for (const q of cycles) {
        if (p === q || !reachableFrom.get(p)?.has(q) || reachableFrom.get(q)?.has(p)) continue
        const queue: Triple[] = [{ a: p, b: p, c: q, edges: [] }]
        const seen = new Set([`${p}:${p}:${q}`])
        for (let i = 0; i < queue.length; i++) {
          const { a, b, c, edges } = queue[i]!
          process()
          if (a === p && b === q && c === q) return verdict("polynomial ambiguity", [p, p, q], edges)
          for (const left of graph[a]!)
            for (const mid of graph[b]!)
              for (const right of graph[c]!) {
                tick()
                if (
                  !reachableFrom.get(left.to)?.has(p) ||
                  !reachableFrom.get(mid.to)?.has(q) ||
                  !reachableFrom.get(right.to)?.has(q) ||
                  !commonSymbol(left.ranges, mid.ranges, right.ranges)
                )
                  continue
                const key = `${left.to}:${mid.to}:${right.to}`
                if (!seen.has(key)) {
                  seen.add(key)
                  queue.push({ a: left.to, b: mid.to, c: right.to, edges: [...edges, [left.id, mid.id, right.id]] })
                }
              }
        }
      }
    return { status: "holds", class: "no overlapping repetition", automatonStates: graph.length, productStates }
  } catch (error) {
    return error instanceof Error ? error.message : "The regular-pattern product could not be explored."
  }
}

export const replayAmbiguity = (grammar: Grammar, result: CostResult): boolean => {
  if (result.status !== "violated" || result.origin === undefined || result.transitionPairs === undefined) return false
  const machine = new Thompson().compile(grammar)
  if (machine.assertionsInLoops || hasInteriorAssertions(grammar.tree)) return false
  const byId = new Map(machine.graph.flatMap((edges, from) => edges.map((edge) => [edge.id, { from, edge }] as const)))
  const origin = result.origin
  let current = [...origin]
  let distinct = false
  if (result.transitionPairs.length === 0 || !origin.every((state) => reach(machine.graph, machine.start).has(state))) return false
  for (const tuple of result.transitionPairs) {
    if (tuple.length !== current.length) return false
    const edges = tuple.map((id) => byId.get(id))
    if (edges.some((entry, lane) => entry === undefined || entry.from !== current[lane]) || !commonSymbol(...edges.map((entry) => entry!.edge.ranges))) return false
    current = edges.map((entry) => entry!.edge.to)
    distinct ||= new Set(tuple).size > 1
  }
  if (!current.every((state) => [...machine.ends].some((end) => reach(machine.graph, state).has(end)))) return false
  return result.class === "exponential ambiguity"
    ? distinct && current[0] === origin[0] && current[1] === origin[0]
    : result.class === "polynomial ambiguity" && origin[0] !== origin[2] && current[0] === origin[0] && current[1] === origin[2] && current[2] === origin[2]
}

// Ordinary short strings for stateful API replay. This search is only used
// after the ambiguity decision establishes that the pattern is unambiguous.
export const sampleAccepted = (grammar: Grammar, maxLength: number): string | undefined => {
  const { graph, start, ends } = new Thompson().compile(grammar)
  const q: { node: number; text: string }[] = [{ node: start, text: "" }]
  const visited = new Set([start])
  for (let i = 0; i < q.length; i++) {
    const item = q[i]!
    if (ends.has(item.node)) return item.text
    if (item.text.length >= maxLength) continue
    for (const edge of graph[item.node]!) {
      if (visited.has(edge.to)) continue
      visited.add(edge.to)
      const range = edge.ranges[0]!
      const code = range[0] <= 97 && range[1] >= 97 ? 97 : range[0]
      q.push({ node: edge.to, text: item.text + String.fromCodePoint(code) })
    }
  }
  return undefined
}
