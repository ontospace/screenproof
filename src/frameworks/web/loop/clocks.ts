import type { BinaryExpression, Expression, Node } from "../../../lang/ts"
import { primitive, scalar, isScalar, identityEquals, readsOf, RecordValue, type Primitive, type Run, type Value } from "../storage/values"
import type { Frame } from "../storage/vm"
import { DRIFT, LoopOpaque, type Site } from "./model"
import type { TimerJob } from "./scheduler-model"
import { checkClock, clockCut, invertCut, orders, type ClockOrder, type TimeCheck } from "./time"
import type { LoopVm } from "./vm"

export class ClockNumber extends RecordValue {
  constructor(
    readonly left: number,
    readonly right: number,
    readonly offset: number
  ) {
    super("clock number")
  }
}

export interface TimedComparison {
  readonly site: Site
  readonly timer: TimerJob
  readonly check: TimeCheck
  readonly result: boolean
  readonly nominal: boolean
  readonly choices: readonly boolean[]
  readonly interval: readonly [number, number]
}

const limit = 2 ** 42
const bounded = (value: number): boolean => Number.isFinite(value) && Math.abs(value) <= limit
const exact = (value: number, resolution: number): boolean => bounded(value) && Number.isSafeInteger(value * resolution)
const flip: Readonly<Record<ClockOrder, ClockOrder>> = {
  Less: "Greater",
  LessEqual: "GreaterEqual",
  Equal: "Equal",
  NotEqual: "NotEqual",
  GreaterEqual: "LessEqual",
  Greater: "Less",
}

const ordered = new Set(Object.keys(orders))
export const clockBinary = (operator: string): boolean => operator === "+" || operator === "-" || ordered.has(operator)

const combine = (node: Node, a: Value, b: Value, subtract: boolean, resolution: number): ClockNumber => {
  const aTerm = a instanceof ClockNumber ? a : new ClockNumber(0, 0, Number(primitive(a, node).raw))
  const bTerm = b instanceof ClockNumber ? b : new ClockNumber(0, 0, Number(primitive(b, node).raw))
  const delta = subtract ? -1 : 1
  const coefficients = new Map<number, number>()
  for (const [clock, count] of [
    [aTerm.left, 1],
    [aTerm.right, -1],
    [bTerm.left, delta],
    [bTerm.right, -delta],
  ] as const) {
    if (clock === 0) continue
    coefficients.set(clock, (coefficients.get(clock) ?? 0) + count)
  }
  const positive: number[] = []
  const negative: number[] = []
  for (const [clock, count] of coefficients) {
    if (count === 1) positive.push(clock)
    else if (count === -1) negative.push(clock)
    else if (count !== 0) throw new LoopOpaque(node, "This clock expression is not a difference constraint.", DRIFT)
  }
  const offset = aTerm.offset + delta * bTerm.offset
  if (positive.length > 1 || negative.length > 1 || !exact(offset, resolution))
    throw new LoopOpaque(node, "This clock expression lies outside the exact millisecond arithmetic profile.", DRIFT)
  return new ClockNumber(positive[0] ?? 0, negative[0] ?? 0, offset)
}

const primitiveOp = (op: string, left: Primitive, right: Primitive): Primitive => {
  switch (op) {
    case "+":
      return (left as number) + (right as number)
    case "-":
      return (left as number) - (right as number)
    case "<":
      return (left as number) < (right as number)
    case "<=":
      return (left as number) <= (right as number)
    case ">":
      return (left as number) > (right as number)
    case ">=":
      return (left as number) >= (right as number)
    case "==":
      return left == right
    case "!=":
      return left != right
    default:
      throw new Error("The browser expression did not select a primitive binary operator.")
  }
}

export const evaluateBinary = async function* (vm: LoopVm, node: BinaryExpression, frame: Frame): Run {
  vm.loop.tick()
  const op = node.operatorToken.getText()
  const left = yield* vm.eval(node.left, frame)
  const right = yield* vm.eval(node.right, frame)
  if (!(left instanceof ClockNumber || right instanceof ClockNumber)) {
    if (op === "===" || op === "!==") {
      const equal = identityEquals(left, right, node)
      return scalar(op === "===" ? equal.raw : !equal.raw, equal.reads, equal.weak)
    }
    if ((op === "==" || op === "!=") && ((isScalar(left) && left.raw == null) || (isScalar(right) && right.raw == null))) {
      const equal = isScalar(left) && left.raw == null && isScalar(right) && right.raw == null
      return scalar(op === "==" ? equal : !equal, [...readsOf(left), ...readsOf(right)])
    }
    const a = primitive(left, node)
    const b = primitive(right, node)
    return scalar(primitiveOp(op, a.raw, b.raw), [...a.reads, ...b.reads], a.weak || b.weak)
  }
  const other = left instanceof ClockNumber ? right : left
  if (!(other instanceof ClockNumber) && (!isScalar(other) || typeof other.raw !== "number" || !bounded(other.raw)))
    throw new LoopOpaque(node, "Clock comparisons require a finite millisecond bound in the exact projection.", DRIFT)
  const resolution = vm.loop.time.ticksPerMillisecond
  if (op === "+" || op === "-") {
    if (isScalar(other) && !exact(other.raw as number, resolution))
      throw new LoopOpaque(node, "Clock arithmetic uses an offset outside the selected exact clock-reading lattice.", DRIFT)
    return combine(node, left, right, op === "-", resolution)
  }
  if (left instanceof ClockNumber && right instanceof ClockNumber) {
    const delta = combine(node, left, right, true, resolution)
    return testClock(vm, delta, orders[op]!, node)
  }
  const value = left instanceof ClockNumber ? left : (right as ClockNumber)
  return testClock(vm, value, left instanceof ClockNumber ? orders[op]! : flip[orders[op]!], node, (other as import("../storage/values").Scalar).raw as number)
}

const testClock = (vm: LoopVm, value: ClockNumber, op: ClockOrder, node: Node, limit = 0): Value => {
  const resolution = vm.loop.time.ticksPerMillisecond
  let check = { left: value.left, right: value.right, op, cut: clockCut(limit, value.offset, resolution) }
  const forward = vm.loop.timerFor(check.right)
  const reverse = vm.loop.timerFor(check.left)
  if (forward === undefined && reverse !== undefined) check = { left: check.right, right: check.left, op: flip[op], cut: invertCut(check.cut) }
  const timer = forward ?? reverse
  const site = vm.site(node)
  const interval = vm.loop.time.interval(check.left, check.right)
  const options = vm.loop.time.alternatives(check)
  const selected = vm.loop.choose(options, "clock", `${site.file}:${site.line}:${site.column}@${vm.loop.active?.key}`)
  vm.loop.time.narrow(selected.zone)
  if (timer !== undefined && check.left !== check.right) {
    const choices = [...new Set(options.map(({ result }) => result))]
    const nominal = checkClock(timer.requested * resolution, check.op, check.cut)
    vm.clockChecks.push({ site, timer, check, result: selected.result, nominal, choices, interval })
    vm.loop.mark("evaluate elapsed clock condition", site, { ...check, result: selected.result, timer, nominal })
  } else if (vm.loop.hasTimerAncestor() && check.left !== check.right) {
    vm.clockGaps.push({ site, reason: "The clock expression does not anchor its elapsed time to the causal timer registration." })
  }
  return scalar(selected.result)
}

export const normalizeTest = (vm: LoopVm, value: Value, node: Expression): Value => (value instanceof ClockNumber ? testClock(vm, value, "NotEqual", node) : value)
