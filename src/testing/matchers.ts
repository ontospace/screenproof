// lemmascript-exempt(test-harness): Portable 1-line verification assertion matchers with counterexample errors.
import type { UiMachineModule } from "../machine"
import { fuzzUiMachine, type FuzzOptions, type FuzzReport, type MessageGenerator } from "./fuzzer"
import { checkStateProjections, type ProjectedView, type ProjectionOracleOptions, type ProjectionReport } from "./projection-oracle"

/** Error thrown by Screenproof assertion matchers carrying a structured counterexample. */
export class CounterexampleError extends Error {
  readonly matcher: string
  readonly counterexample: unknown
  constructor(matcher: string, message: string, counterexample: unknown) {
    super(`[${matcher}] ${message}`)
    this.name = "CounterexampleError"
    this.matcher = matcher
    this.counterexample = counterexample
  }
}

/** Generic structured check result accepted by report-based matchers. */
export interface CheckOutcome {
  readonly ok: boolean
  readonly issues?: readonly unknown[]
  readonly violations?: readonly unknown[]
  readonly message?: string
  readonly counterexample?: unknown
}

const formatDetail = (value: unknown): string => {
  if (typeof value === "string") return value
  try {
    return JSON.stringify(value)
  } catch {
    return String(value)
  }
}

const assertReportOk = <T extends CheckOutcome>(matcher: string, report: T, label: string): T => {
  if (report.ok) return report
  const detail =
    report.message ??
    (report.counterexample !== undefined
      ? `counterexample=${formatDetail(report.counterexample)}`
      : report.issues !== undefined && report.issues.length > 0
        ? `issues=${formatDetail(report.issues)}`
        : report.violations !== undefined && report.violations.length > 0
          ? `violations=${formatDetail(report.violations)}`
          : `${label} verification failed`)
  throw new CounterexampleError(matcher, detail, report.counterexample ?? report.issues ?? report.violations ?? report)
}

/** Assert that a pure UI machine passes seeded fuzzing without invariant violations. */
export const expectMachine = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  generators: readonly MessageGenerator<M>[],
  options: FuzzOptions<M> = {}
): FuzzReport<S, M> => {
  const report = fuzzUiMachine(mod, generators, options)
  if (!report.ok) {
    const token = report.replayToken !== undefined ? ` replay=${report.replayToken}` : ""
    const reason = report.failure?.reason ?? "Invariant violated."
    throw new CounterexampleError("expectMachine", `${reason}${token}`, report.failure ?? report)
  }
  return report
}

/** Assert that a statechart verification report is clean. */
export const expectStatechart = <
  T extends CheckOutcome & {
    readonly deadEndNodes?: readonly string[]
    readonly unreachableNodes?: readonly string[]
    readonly unrecoverableErrorStates?: readonly string[]
    readonly findings?: readonly unknown[]
  },
>(
  report: T
): T => {
  if (report.ok) return report
  const detail =
    report.findings !== undefined && report.findings.length > 0
      ? `findings=${formatDetail(report.findings)}`
      : formatDetail({
          deadEnds: report.deadEndNodes,
          unreachable: report.unreachableNodes,
          unrecoverable: report.unrecoverableErrorStates,
        })
  throw new CounterexampleError("expectStatechart", detail, report)
}

/** Assert that a DOM/surface layout geometry report has no overlap, occlusion, or overflow. */
export const expectLayout = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectLayout", report, "layout")

/** Assert that rendered discriminated UI states are non-empty, distinct, and recoverable. */
export const expectView = <S>(
  render: (state: S) => ProjectedView,
  states: Readonly<Record<string, S>>,
  options: ProjectionOracleOptions = {}
): ProjectionReport => {
  const report = checkStateProjections(render, states, options)
  if (!report.ok) {
    throw new CounterexampleError("expectView", formatDetail(report.issues), report.issues)
  }
  return report
}

/** Assert that a keyboard/accessibility focus graph has no traps or unreachable controls. */
export const expectFocusGraph = <
  T extends CheckOutcome & {
    readonly traps?: readonly string[]
    readonly unreachable?: readonly string[]
    readonly cycles?: readonly (readonly string[])[]
  },
>(
  report: T
): T => {
  if (report.ok) return report
  const detail = formatDetail({
    traps: report.traps,
    unreachable: report.unreachable,
    cycles: report.cycles,
    issues: report.issues,
  })
  throw new CounterexampleError("expectFocusGraph", detail, report)
}

/** Assert that algebraic UI laws (idempotence, commutativity, associativity) hold. */
export const expectAlgebra = <T extends CheckOutcome & { readonly law?: string }>(report: T): T => {
  if (report.ok) return report
  const law = report.law !== undefined ? `law="${report.law}" ` : ""
  throw new CounterexampleError(
    "expectAlgebra",
    `${law}${formatDetail(report.counterexample ?? report.violations ?? report.issues ?? report)}`,
    report.counterexample ?? report
  )
}

/** Assert that a network/sync protocol model has no deadlocks or sequence violations. */
export const expectProtocol = <T extends CheckOutcome & { readonly trace?: readonly unknown[] }>(report: T): T => {
  if (report.ok) return report
  throw new CounterexampleError(
    "expectProtocol",
    `trace=${formatDetail(report.trace ?? report.violations ?? report.issues ?? report)}`,
    report.trace ?? report.counterexample ?? report
  )
}

/** Assert that route manifest checks found no broken, duplicate, or unprotected routes. */
export const expectRoutes = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectRoutes", report, "routes")

/** Assert that internationalization checks found no missing keys, truncation, or RTL issues. */
export const expectI18n = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectI18n", report, "i18n")

/** Contrast measurement accepted by `expectContrast`. */
export type ContrastInput =
  | CheckOutcome
  | { readonly ratio: number; readonly isLargeText?: boolean; readonly label?: string }

/** Assert that measured color contrast meets WCAG AA (4.5:1 normal text, 3.0:1 large text). */
export const expectContrast = (input: ContrastInput, minRatio?: number): ContrastInput => {
  if ("ratio" in input) {
    const required = minRatio ?? (input.isLargeText === true ? 3.0 : 4.5)
    if (input.ratio < required) {
      const label = input.label !== undefined ? ` (${input.label})` : ""
      throw new CounterexampleError(
        "expectContrast",
        `Contrast ratio ${input.ratio.toFixed(2)}:1 is below required ${required.toFixed(2)}:1${label}.`,
        { ratio: input.ratio, required, label: input.label }
      )
    }
    return input
  }
  return assertReportOk("expectContrast", input, "contrast")
}

/** Assert that a compliance policy check (for example WCAG, SOC2, GDPR) passed. */
export const expectCompliance = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectCompliance", report, "compliance")

const DEFAULT_REQUIRED_HEADERS = ["content-security-policy", "x-content-type-options", "strict-transport-security"] as const

/** Assert that required security headers are present or a header audit report passed. */
export const expectHeaders = (
  headersOrReport: CheckOutcome | Readonly<Record<string, string | undefined>>,
  required: readonly string[] = DEFAULT_REQUIRED_HEADERS
): CheckOutcome | Readonly<Record<string, string | undefined>> => {
  if (typeof (headersOrReport as CheckOutcome).ok === "boolean" && !("content-security-policy" in headersOrReport)) {
    return assertReportOk("expectHeaders", headersOrReport as CheckOutcome, "headers")
  }
  const map = new Map<string, string>()
  for (const [k, v] of Object.entries(headersOrReport as Readonly<Record<string, string | undefined>>)) {
    if (typeof v === "string" && v.trim() !== "") map.set(k.toLowerCase(), v)
  }
  const missing = required.filter((name) => !map.has(name.toLowerCase()))
  if (missing.length > 0) {
    throw new CounterexampleError(
      "expectHeaders",
      `Missing required security header(s): ${missing.join(", ")}.`,
      { missing }
    )
  }
  return headersOrReport
}

/** Assert that reactive signal/subscription checks found no leaks or stale reads. */
export const expectSignals = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectSignals", report, "signals")

/** Assert that async stream checks found no dropped, duplicate, or out-of-order frames. */
export const expectStream = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectStream", report, "stream")

/** Assert that optic/lens laws (get-put, put-get, put-put) hold. */
export const expectLens = <T extends CheckOutcome & { readonly failedLaw?: string }>(report: T): T => {
  if (report.ok) return report
  const law = report.failedLaw !== undefined ? `failedLaw="${report.failedLaw}" ` : ""
  throw new CounterexampleError(
    "expectLens",
    `${law}${formatDetail(report.counterexample ?? report.violations ?? report.issues ?? report)}`,
    report.counterexample ?? report
  )
}

/** Assert that an AI/agent action policy check recorded no unauthorized actions. */
export const expectAgentPolicy = <T extends CheckOutcome>(report: T): T =>
  assertReportOk("expectAgentPolicy", report, "agent-policy")

/** Composite page verification report accepted by `expectPage`. */
export interface PageReport extends CheckOutcome {
  readonly layout?: CheckOutcome
  readonly view?: CheckOutcome
  readonly contrast?: ContrastInput
  readonly headers?: CheckOutcome | Readonly<Record<string, string | undefined>>
}

/** Assert that a composite page verification report passed all sub-checks. */
export const expectPage = <T extends PageReport>(report: T): T => {
  if (report.layout !== undefined) expectLayout(report.layout)
  if (report.view !== undefined) assertReportOk("expectPage", report.view, "view")
  if (report.contrast !== undefined) expectContrast(report.contrast)
  if (report.headers !== undefined) expectHeaders(report.headers)
  return assertReportOk("expectPage", report, "page")
}
