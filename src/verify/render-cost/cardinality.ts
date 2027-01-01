import type { Mounted, MountResult } from "../hydration/mount"
import type { Branch, RenderIssue, Site } from "../hydration/render-ir"
import { evaluate, integerMultiply, integerSum, ONE, ZERO, type Scalar, type Term } from "../hydration/terms"

type Repeat = Extract<Mounted, { kind: "repeat" }>

export interface CostCase {
  readonly conditions: readonly Term[]
  readonly count: Term
  readonly fanOut: readonly { readonly site: Site; readonly repeat: readonly Repeat[] }[]
  readonly reasons: readonly RenderIssue[]
}

const MAX_COST_CASES = 384

const multiply = (a: CostCase, b: CostCase): CostCase => ({
  conditions: [...a.conditions, ...b.conditions],
  count: integerSum(a.count, b.count),
  fanOut: [...a.fanOut, ...b.fanOut],
  reasons: [...a.reasons, ...b.reasons],
})

const single = (count: Term = ZERO, reasons: readonly RenderIssue[] = []): CostCase => ({ count, conditions: [], fanOut: [], reasons })

const sequence = (nodes: readonly Mounted[], ancestors: readonly Repeat[]): CostCase[] => {
  let cases = [single()]
  for (const node of nodes) {
    const alternatives = costNode(node, ancestors)
    const next: CostCase[] = []
    for (const current of cases) {
      for (const following of alternatives) {
        next.push(multiply(current, following))
        if (next.length >= MAX_COST_CASES) break
      }
      if (next.length >= MAX_COST_CASES) break
    }
    if (next.length >= MAX_COST_CASES) {
      const site = node.kind === "repeat" ? node.loc : node.site
      return [single(ZERO, [{ site, reason: "DOM cardinality case-expansion limit exceeded." }])]
    }
    cases = next
  }
  return cases
}

const costNode = (node: Mounted, ancestors: readonly Repeat[]): CostCase[] => {
  if (node.kind === "text") return [single(ONE)]
  if (node.kind === "opaque" || node.kind === "fault") return [single(ZERO, [{ site: node.site, reason: node.reason }])]
  if (node.kind === "host") {
    const through = ancestors.filter((repeat) => !repeat.source.bounded)
    return sequence(node.children, ancestors).map((item) => ({
      ...item,
      count: integerSum(ONE, item.count),
      fanOut: through.length >= 2 ? [...item.fanOut, { site: through.at(-1)!.loc, repeat: through }] : item.fanOut,
    }))
  }
  if (node.kind !== "repeat") return []
  const results = node.cases.flatMap((variant) =>
    sequence(variant.value.nodes, [...ancestors, node]).map((item) => ({
      ...item,
      // One feasible element trace is a candidate for the largest per-item
      // contribution. All alternatives are required to prove the total bound.
      conditions: [...variant.state.guards, ...item.conditions],
      count: integerMultiply(node.source.length, item.count),
      reasons: [...variant.state.issues, ...item.reasons],
    }))
  )
  // A sparse or empty array cannot mount more nodes than the dense bound.
  return results.length ? [single(), ...results] : [single()]
}

export const renderCostCases = (tree: Branch<MountResult>): CostCase[] =>
  sequence(tree.value.nodes, []).map((candidate) => ({
    ...candidate,
    conditions: [...tree.state.guards, ...candidate.conditions],
    reasons: [...tree.state.issues, ...candidate.reasons],
  }))

export interface CostWitness {
  readonly count: bigint
  readonly multiplicative: boolean
}

const add = (a: CostWitness, b: CostWitness): CostWitness => ({ count: a.count + b.count, multiplicative: a.multiplicative || b.multiplicative })

export const replayCost = (nodes: readonly Mounted[], values: ReadonlyMap<string, Scalar>, remaining = { steps: 20_000 }, active = 0): CostWitness | undefined => {
  let result: CostWitness = { count: 0n, multiplicative: false }
  for (const node of nodes) {
    if (--remaining.steps < 0) return undefined
    if (node.kind === "opaque" || node.kind === "fault") return undefined
    if (node.kind === "text") {
      result = add(result, { count: 1n, multiplicative: false })
      continue
    }
    if (node.kind === "host") {
      const descendants = replayCost(node.children, values, remaining, active)
      if (!descendants) return undefined
      result = add(result, { count: descendants.count + 1n, multiplicative: descendants.multiplicative || active >= 2 })
      continue
    }
    if (node.kind !== "repeat") return undefined
    const length = evaluate(node.source.length, values)
    if (typeof length !== "bigint" || length < 0n || node.index.kind !== "variable") return undefined
    if (node.source.selection && (node.source.selection.indexDependent || evaluate(node.source.selection.source.length, values) !== length)) return undefined
    const dimension = node.source.bounded || length < 2n ? 0 : 1
    const scope = active + dimension
    if (length === 0n) continue
    // When no branch depends on the JS index, a dense list of repeated
    // assignments is an explicit concrete input family for the model.
    const witnessed = node.indexUsed ? length : 1n
    if (witnessed > BigInt(remaining.steps)) return undefined
    for (let i = 0n; i < witnessed; i++) {
      const atIndex = new Map(values).set(node.index.id, i)
      const candidate = node.cases.find((item) => item.state.guards.every((guard) => evaluate(guard, atIndex) === true))
      if (!candidate || candidate.state.issues.length) return undefined
      const child = replayCost(candidate.value.nodes, atIndex, remaining, scope)
      if (!child) return undefined
      result = add(result, { count: child.count * (node.indexUsed ? 1n : length), multiplicative: child.multiplicative })
    }
  }
  return result
}
