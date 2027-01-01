import { conditionTests, guardTestId, type ConditionTest, type RouteCondition } from "../../check/routing/condition"

/** Keep the path predicate as a formula over shared inputs in the VC. */
export const routeGuardDafny = (
  condition: RouteCondition,
  represent?: (test: ConditionTest) => string | undefined
): {
  readonly expression: string
  readonly parameters: string
  readonly consistency: string
  readonly tests: ReadonlyMap<string, ConditionTest>
} => {
  const unique = new Map(conditionTests(condition).map((test) => [guardTestId(test), test]))
  const names = new Map([...unique.entries()].map(([key, test], i) => [key, represent?.(test) ?? `guard${i}`]))
  const emitted = new Map([...unique].flatMap(([key, test]) => (represent?.(test) === undefined ? [[names.get(key)!, test] as const] : [])))
  const expr = (c: RouteCondition): string => {
    if (c.kind === "constant") return String(c.value)
    if (c.kind === "input" || c.kind === "equals") return names.get(guardTestId(c))!
    if (c.kind === "not") return `!(${expr(c.operand)})`
    return `(${c.operands.map(expr).join(c.kind === "and" ? " && " : " || ")})`
  }
  const constraints: string[] = []
  const grouped = new Map<string, string[]>()
  for (const [name, test] of emitted) {
    if (test.kind !== "equals") continue
    const previous = grouped.get(test.key) ?? []
    constraints.push(...previous.map((other) => `!(${other} && ${name})`))
    grouped.set(test.key, [...previous, name])
  }
  return { expression: expr(condition), parameters: [...emitted.keys()].map((name) => `${name}: bool`).join(", "), consistency: constraints.join(" && ") || "true", tests: emitted }
}
