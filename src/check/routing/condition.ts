// Boolean availability conditions for layouts. A value test shares one runtime input
// across comparisons, including comparisons to distinct scalar values.
export type RouteGuardValue = boolean | string | number | null | undefined

export type RouteCondition =
  | { readonly kind: "constant"; readonly value: boolean }
  | { readonly kind: "input"; readonly key: string; readonly label?: string }
  | { readonly kind: "equals"; readonly key: string; readonly value: RouteGuardValue; readonly label?: string }
  | { readonly kind: "not"; readonly operand: RouteCondition }
  | { readonly kind: "and" | "or"; readonly operands: readonly RouteCondition[] }

export const always: RouteCondition = { kind: "constant", value: true }
export const never: RouteCondition = { kind: "constant", value: false }

export const negate = (condition: RouteCondition): RouteCondition => {
  if (condition.kind === "constant") return condition.value ? never : always
  if (condition.kind === "not") return condition.operand
  return { kind: "not", operand: condition }
}

const formula = (kind: "and" | "or", terms: readonly RouteCondition[]): RouteCondition => {
  const identity = kind === "and"
  const operands: RouteCondition[] = []
  for (const condition of terms) {
    if (condition.kind === "constant") {
      if (condition.value !== identity) return identity ? never : always
    } else if (condition.kind === kind) {
      operands.push(...condition.operands)
    } else {
      operands.push(condition)
    }
  }
  return operands.length === 0 ? (identity ? always : never) : operands.length === 1 ? operands[0]! : { kind, operands }
}

export const both = (...terms: readonly RouteCondition[]): RouteCondition => formula("and", terms)
export const either = (...terms: readonly RouteCondition[]): RouteCondition => formula("or", terms)

export type ConditionTest = Extract<RouteCondition, { kind: "input" | "equals" }>

export const guardTestId = (condition: ConditionTest): string =>
  condition.kind === "input" ? JSON.stringify([condition.key]) : JSON.stringify([condition.key, typeof condition.value, condition.value])

export const conditionTests = (condition: RouteCondition): ConditionTest[] => {
  if (condition.kind === "constant") return []
  if (condition.kind === "input" || condition.kind === "equals") return [condition]
  if (condition.kind === "not") return conditionTests(condition.operand)
  return condition.operands.flatMap(conditionTests)
}

export const testAssignment = (condition: RouteCondition, assignment: ReadonlyMap<string, boolean>): boolean | undefined => {
  if (condition.kind === "constant") return condition.value
  if (condition.kind === "input" || condition.kind === "equals") return assignment.get(guardTestId(condition))
  if (condition.kind === "not") {
    const value = testAssignment(condition.operand, assignment)
    return value === undefined ? undefined : !value
  }
  const and = condition.kind === "and"
  let uncertain = false
  for (const operand of condition.operands) {
    const value = testAssignment(operand, assignment)
    if (value === !and) return !and
    uncertain ||= value === undefined
  }
  return uncertain ? undefined : and
}

export type ConditionSearch = { readonly status: "sat"; readonly assignment: ReadonlyMap<string, boolean> } | { readonly status: "unsat" | "budget" }

/** Complete finite Boolean search up to the node budget. Distinct equality values of one scalar cannot both hold. */
export const searchCondition = (condition: RouteCondition, maxNodes = 16_384): ConditionSearch => {
  const unique = new Map(conditionTests(condition).map((test) => [guardTestId(test), test]))
  const tests = [...unique.entries()]
  const assignment = new Map<string, boolean>()
  const selectedValue = new Set<string>()
  let nodes = 0

  const search = (index: number): ConditionSearch => {
    if (++nodes > maxNodes) return { status: "budget" }
    const evaluated = testAssignment(condition, assignment)
    if (evaluated === true) return { status: "sat", assignment: new Map(assignment) }
    if (evaluated === false) return { status: "unsat" }
    const [id, test] = tests[index]!
    assignment.set(id, false)
    const left = search(index + 1)
    if (left.status !== "unsat") return left
    if (test.kind === "equals" && selectedValue.has(test.key)) {
      assignment.delete(id)
      return left
    }
    if (test.kind === "equals") selectedValue.add(test.key)
    assignment.set(id, true)
    const right = search(index + 1)
    if (test.kind === "equals") selectedValue.delete(test.key)
    assignment.delete(id)
    return right
  }

  return search(0)
}
