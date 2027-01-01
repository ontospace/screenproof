// Boolean guards are pure predicates within one configuration and event. A predicate can
// change on the next event. Never evaluate a caller's source or assume two calls agree.
export type GuardStatus = "always" | "never" | "opaque"
type Operator = "!" | "&&" | "||" | "("
type Binary = "&&" | "||" | "xor"
type Decision = { variable: number; low: number; high: number }

const precedence = { "(": 0, "||": 1, "&&": 2, "!": 3 } as const
const terminal = (id: number): GuardStatus => (id === 0 ? "never" : id === 1 ? "always" : "opaque")
const exhausted = Symbol("Boolean decision diagram budget")

// Reduced ordered binary decision diagrams. Terminals are 0 and 1. All formulas in
// a choice set share one variable order and unique table, including negated aliases.
class Diagram {
  private readonly nodes = new Map<number, Decision>()
  private readonly variables = new Map<string | symbol, number>()
  private readonly unique = new Map<string, number>()
  private readonly results = new Map<string, number>()

  private node(variable: number, low: number, high: number): number {
    if (low === high) return low
    const key = [variable, low, high].join(",")
    const existing = this.unique.get(key)
    if (existing !== undefined) return existing
    if (this.nodes.size >= 100_000) throw exhausted
    const id = this.nodes.size + 2
    this.nodes.set(id, { variable, low, high })
    this.unique.set(key, id)
    return id
  }

  atom(name: string | symbol): number {
    const variable = this.variables.get(name) ?? this.variables.size
    this.variables.set(name, variable)
    return this.node(variable, 0, 1)
  }

  private combine(op: Binary, a: number, b: number): number | undefined {
    if (op === "&&") {
      if (a === 0 || b === 0) return 0
      if (a === 1 || a === b) return b
      if (b === 1) return a
    } else if (op === "||") {
      if (a === 1 || b === 1) return 1
      if (a === 0 || a === b) return b
      if (b === 0) return a
    } else {
      if (a === b) return 0
      if (a === 0) return b
      if (b === 0) return a
    }
    return this.results.get(op + a + "," + b)
  }

  apply(op: Binary, a: number, b: number): number {
    const pending: [number, number][] = [[a, b]]
    while (pending.length > 0) {
      const [u, v] = pending.pop()!
      if (this.combine(op, u, v) !== undefined) continue
      const left = this.nodes.get(u)
      const right = this.nodes.get(v)
      const variable = Math.min(left?.variable ?? Infinity, right?.variable ?? Infinity)
      const x = left?.variable === variable ? left : { low: u, high: u }
      const y = right?.variable === variable ? right : { low: v, high: v }
      const low = this.combine(op, x.low, y.low)
      const high = this.combine(op, x.high, y.high)
      if (low !== undefined && high !== undefined) {
        if (this.results.size >= 200_000) throw exhausted
        this.results.set(op + u + "," + v, this.node(variable, low, high))
      } else {
        pending.push([u, v])
        if (low === undefined) pending.push([x.low, y.low])
        if (high === undefined) pending.push([x.high, y.high])
      }
    }
    return this.combine(op, a, b)!
  }
}

const parse = (diagram: Diagram, guard: string | undefined): number => {
  if (guard === undefined || guard === "") return 1
  const operators: Operator[] = []
  const values: number[] = []
  const reduce = (): void => {
    const op = operators.pop()!
    const right = values.pop()!
    if (op === "!") values.push(diagram.apply("xor", 1, right))
    else if (op !== "(") values.push(diagram.apply(op, values.pop()!, right))
  }
  let needsValue = true
  const tokens = guard.match(/\s+|&&|\|\||[!()]|[A-Za-z_$][\w$]*|[^]/g) ?? []
  for (const token of tokens) {
    if (token.trim() === "") continue
    if (needsValue) {
      if (token === "!" || token === "(") operators.push(token)
      else if (/^[A-Za-z_$][\w$]*$/.test(token)) {
        values.push(token === "true" ? 1 : token === "false" ? 0 : diagram.atom(token))
        needsValue = false
      } else return diagram.atom(Symbol())
    } else if (token === "&&" || token === "||") {
      while (precedence[operators.at(-1) ?? "("] >= precedence[token]) reduce()
      operators.push(token)
      needsValue = true
    } else if (token === ")") {
      while (operators.length > 0 && operators.at(-1) !== "(") reduce()
      if (operators.pop() !== "(") return diagram.atom(Symbol())
    } else return diagram.atom(Symbol())
  }
  if (needsValue || operators.includes("(")) return diagram.atom(Symbol())
  while (operators.length > 0) reduce()
  return values[0]!
}

type Guarded = { readonly guard?: string }

/** Whether some branch, and whether two or more branches, are enabled under each valuation. */
export const choices = (edges: readonly Guarded[]): { enabled: GuardStatus; overlap: GuardStatus } => {
  if (edges.length === 0) return { enabled: "never", overlap: "never" }
  if (edges.every((edge) => edge.guard === undefined)) return { enabled: "always", overlap: edges.length > 1 ? "always" : "never" }
  const diagram = new Diagram()
  try {
    let enabled = 0
    let overlap = 0
    for (const edge of edges) {
      const guard = parse(diagram, edge.guard)
      overlap = diagram.apply("||", overlap, diagram.apply("&&", enabled, guard))
      enabled = diagram.apply("||", enabled, guard)
    }
    return { enabled: terminal(enabled), overlap: terminal(overlap) }
  } catch (err) {
    if (err !== exhausted) throw err
    return { enabled: "opaque", overlap: edges.length > 1 ? "opaque" : "never" }
  }
}

export const classifyGuard = (guard: string | undefined): GuardStatus => choices([{ guard }]).enabled

/** A total choice for one event suffices. Predicates on distinct events can have different values. */
export const guaranteed = (edges: readonly (Guarded & { readonly event: string; readonly guardAbstracted: boolean })[]): boolean => {
  const events = new Map<string, Guarded[]>()
  for (const edge of edges) {
    if (!edge.guardAbstracted) return true
    const group = events.get(edge.event) ?? []
    group.push(edge)
    events.set(edge.event, group)
  }
  return [...events.values()].some((group) => group.length > 1 && choices(group).enabled === "always")
}
