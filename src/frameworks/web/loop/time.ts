import { exactBoundValue, intersect, oneTimeUnit, sampleZone, zeroZone, type Difference, type ExactZone } from "../../../check/timing/exact-zone"

export type ClockOrder = "Less" | "LessEqual" | "Equal" | "NotEqual" | "GreaterEqual" | "Greater"

export interface TimeBound {
  readonly left: number
  readonly right: number
  readonly maxTicks: number
}

export interface ClockCut {
  readonly numerator: string
  readonly denominator: string
}

export interface TimeCheck {
  readonly left: number
  readonly right: number
  readonly op: ClockOrder
  readonly cut: ClockCut
}

export const orders: Readonly<Record<string, ClockOrder>> = {
  "<": "Less",
  "<=": "LessEqual",
  "===": "Equal",
  "==": "Equal",
  "!==": "NotEqual",
  "!=": "NotEqual",
  ">=": "GreaterEqual",
  ">": "Greater",
}

export const clockCut = (left: number, right: number, resolution: number): ClockCut => {
  const numerator = (exactBoundValue(left) - exactBoundValue(right)) * BigInt(resolution)
  let a = numerator < 0n ? -numerator : numerator
  let b = oneTimeUnit
  while (b !== 0n) [a, b] = [b, a % b]
  return { numerator: String(numerator / a), denominator: String(oneTimeUnit / a) }
}

export const invertCut = (cut: ClockCut): ClockCut => ({ numerator: String(-BigInt(cut.numerator)), denominator: cut.denominator })

export const checkClock = (elapsedTicks: number, op: ClockOrder, cut: ClockCut): boolean => {
  const elapsed = BigInt(elapsedTicks) * BigInt(cut.denominator)
  const limit = BigInt(cut.numerator)
  switch (op) {
    case "Less":
      return elapsed < limit
    case "LessEqual":
      return elapsed <= limit
    case "Equal":
      return elapsed === limit
    case "NotEqual":
      return elapsed !== limit
    case "GreaterEqual":
      return elapsed >= limit
    case "Greater":
      return elapsed > limit
  }
}

export const requestedDelay = (input: number): number => Math.max(0, input | 0)
export const timerDelay = (requested: number, nesting: number): number => (nesting > 5 && requested < 4 ? 4 : requested)
export const horizonMilliseconds = 2 ** 40

const upper = (left: number, right: number, maxTicks: number): TimeBound => ({ left, right, maxTicks })
const inverse: Readonly<Record<ClockOrder, ClockOrder>> = {
  Less: "GreaterEqual",
  LessEqual: "Greater",
  Equal: "NotEqual",
  NotEqual: "Equal",
  GreaterEqual: "Less",
  Greater: "LessEqual",
}

/** Convert a binary64 threshold to exact cuts on the clock-reading lattice.
 * The elapsed difference is integral in ticks; fractional guard bounds are
 * never rounded to the nearest millisecond or the nearest tick.
 */
const partitions = ({ left, right, op, cut }: TimeCheck, expected: boolean): readonly (readonly TimeBound[])[] => {
  const numerator = BigInt(cut.numerator)
  const denominator = BigInt(cut.denominator)
  const remainder = numerator % denominator
  const floor = Number(numerator / denominator) - Number(remainder < 0n)
  const ceil = floor + Number(remainder !== 0n)
  switch (expected ? op : inverse[op]) {
    case "Less":
      return [[upper(left, right, ceil - 1)]]
    case "LessEqual":
      return [[upper(left, right, floor)]]
    case "Equal":
      return remainder === 0n ? [[upper(left, right, floor), upper(right, left, -floor)]] : []
    case "NotEqual":
      return remainder === 0n ? [[upper(left, right, floor - 1)], [upper(right, left, -floor - 1)]] : [[]]
    case "GreaterEqual":
      return [[upper(right, left, -ceil)]]
    case "Greater":
      return [[upper(right, left, -floor - 1)]]
  }
}

interface ClockZone {
  readonly matrix: ExactZone
  readonly bounds: readonly TimeBound[]
}

const restriction = ({ left, right, maxTicks }: TimeBound): Difference => ({ i: left, j: right, value: exactBoundValue(maxTicks), strict: false })

const withBounds = (zone: ClockZone, bounds: readonly TimeBound[]): ClockZone | undefined => {
  let matrix: ExactZone | undefined = zone.matrix
  for (const bound of bounds) {
    matrix = intersect(matrix, restriction(bound))
    if (matrix === undefined) return undefined
  }
  return { matrix, bounds: [...zone.bounds, ...bounds] }
}

const newVariable = (zone: ExactZone): ExactZone => {
  const size = zone.size + 1
  const bounds: ExactZone["bounds"] = Array<null>(size * size).fill(null)
  for (let row = 0; row < zone.size; row += 1) for (let col = 0; col < zone.size; col += 1) bounds[row * size + col] = zone.bounds[row * zone.size + col]!
  bounds[size * size - 1] = { value: 0n, strict: false }
  return { size, bounds }
}

export interface ClockReplay {
  readonly profile: "integer milliseconds" | "eighth milliseconds"
  readonly ticksPerMillisecond: number
  readonly timestamps: readonly number[]
  readonly ticks: readonly number[]
  readonly constraints: readonly TimeBound[]
}

export class LoopTime {
  current = 0
  private zone: ClockZone = { matrix: zeroZone(1), bounds: [] }

  constructor(
    readonly maxStamps: number,
    readonly ticksPerMillisecond: 1 | 8
  ) {}

  advance(start?: number, min = 0): boolean {
    if (this.zone.matrix.size >= this.maxStamps) return false
    const id = this.zone.matrix.size
    const resolution = this.ticksPerMillisecond
    const conditions = [upper(this.current, id, 0), upper(id, 0, horizonMilliseconds * resolution), ...(start === undefined ? [] : [upper(start, id, -min * resolution)])]
    const next = withBounds({ matrix: newVariable(this.zone.matrix), bounds: this.zone.bounds }, conditions)
    if (next === undefined) return false
    this.current = id
    this.zone = next
    return true
  }

  alternatives(check: TimeCheck): { readonly result: boolean; readonly zone: ClockZone }[] {
    return [false, true].flatMap((result) =>
      partitions(check, result).flatMap((bounds) => {
        const zone = withBounds(this.zone, bounds)
        return zone === undefined ? [] : [{ result, zone }]
      })
    )
  }

  narrow(zone: ClockZone): void {
    this.zone = zone
  }

  interval(left: number, right: number): readonly [number, number] {
    const { size, bounds } = this.zone.matrix
    const minimum = bounds[right * size + left]!
    const maximum = bounds[left * size + right]!
    return [-Number(minimum.value / oneTimeUnit), Number(maximum.value / oneTimeUnit)]
  }

  replay(): ClockReplay | undefined {
    const ticks = [0, ...sampleZone(this.zone.matrix).map(Number)]
    if (ticks.some((time) => !Number.isSafeInteger(time))) return undefined
    if (this.zone.bounds.some(({ left, right, maxTicks }) => ticks[left]! - ticks[right]! > maxTicks)) return undefined
    return {
      profile: this.ticksPerMillisecond === 1 ? "integer milliseconds" : "eighth milliseconds",
      ticksPerMillisecond: this.ticksPerMillisecond,
      timestamps: ticks.map((tick) => tick / this.ticksPerMillisecond),
      ticks,
      constraints: this.zone.bounds,
    }
  }
}
