import type { EffectPipeline, EffectStep } from "./ir"

const MAX_STREAM_ELEMENTS = 12

interface StreamWork {
  readonly steps: readonly EffectStep[]
  readonly count?: number
  readonly mayWait: boolean
  readonly finalizers?: readonly (readonly EffectStep[])[]
  readonly pulls?: readonly (readonly EffectStep[])[]
}

const scoped = (steps: readonly EffectStep[], line: number): EffectStep => ({ kind: "scoped", inner: steps, line, op: "stream materialization scope" })
const wrapUnknown = (step: EffectStep, op: string): EffectStep => ({ kind: "unknown", line: step.line, op })

const sourceWork = (step: Extract<EffectStep, { kind: "streamSource" }>): StreamWork => {
  const pos = { line: step.line, op: step.op }
  const setup = [...(step.inner ?? [])]
  if (step.sourceKind === "eventListener" || step.sourceKind === "readableStream" || step.sourceKind === "pubSub") {
    const resource = `${step.sourceKind} subscription at line ${step.line}`
    setup.push({
      kind: "acquireRelease",
      resource,
      hasRelease: true,
      acquire: [{ kind: "resource", action: "open", resource, ...pos }],
      release: [{ kind: "resource", action: "close", resource, ...pos }],
      ...pos,
    })
  }
  if (step.mayFail === true) {
    const failStep: EffectStep = step.failError !== undefined ? { kind: "fail", ...step.failError, ...pos } : { kind: "fail", unresolvedExternalError: step.op, ...pos }
    setup.push({
      kind: "choice",
      alternatives: [[], [failStep]],
      ...pos,
    })
  }
  const pulls = step.count !== undefined && step.count <= MAX_STREAM_ELEMENTS ? Array.from({ length: step.count }, () => []) : undefined
  return {
    steps: setup,
    ...(step.count !== undefined ? { count: step.count } : {}),
    mayWait: step.count === undefined,
    ...(pulls !== undefined ? { pulls } : {}),
  }
}

const mapped = (m: Extract<EffectStep, { kind: "map" | "flatMap" | "switchMap" }>, input: StreamWork, count: number | undefined): StreamWork => {
  const edge = m.inner ?? []
  if (count === 0) return { ...input, count: 0 }
  if (edge.length === 0) return { ...input, ...(count !== undefined ? { count } : {}) }
  if (count === undefined || count > MAX_STREAM_ELEMENTS)
    return {
      ...input,
      steps: [...input.steps, wrapUnknown(m, `${m.op} has no finite resolved input bound (limit ${MAX_STREAM_ELEMENTS})`)],
    }
  const sequential = m.concurrency === undefined || m.concurrency === "sequential" || m.concurrency === 1
  if (m.kind === "map" && sequential && input.pulls !== undefined) {
    return { ...input, pulls: input.pulls.map((pull) => [...pull, ...edge]) }
  }
  const { pulls, count: _count, ...source } = input
  if (pulls?.some((pull) => pull.length > 0) === true) {
    return { ...source, steps: [...source.steps, wrapUnknown(m, `${m.op} interleaves an effectful producer with inner streams`)] }
  }
  const inner = m.kind === "map" ? { steps: edge, count: 1, mayWait: false } : lowerStream(edge)
  const jobs = Array.from({ length: count }, () => (m.kind === "map" ? inner.steps : [scoped(materializeWork(inner, m.line), m.line)]))
  const conc = m.concurrency ?? "sequential"
  const wrapper: EffectStep =
    m.kind === "switchMap"
      ? { kind: "race", branches: jobs, concurrency: conc, settle: "first", op: "Stream.switchMap dispatch", line: m.line }
      : { kind: "all", branches: jobs, concurrency: conc, op: m.op, line: m.line }
  const outputCount = inner.count === undefined ? undefined : inner.count * count
  return { ...source, steps: [...source.steps, wrapper], ...(outputCount !== undefined ? { count: outputCount } : {}) }
}

const materializeWork = (work: StreamWork, line: number): readonly EffectStep[] => {
  const produced = [...work.steps, ...(work.pulls ?? []).flat()]
  const live: readonly EffectStep[] = work.mayWait ? [...produced, { kind: "streamAwait", line, op: "read next stream event" }] : produced
  return (work.finalizers ?? []).reduce<readonly EffectStep[]>((inner, finalizer) => [{ kind: "ensuring", inner, finalizer, line, op: "Stream.ensuring" }], live)
}

export const lowerStream = (steps: readonly EffectStep[]): StreamWork => {
  let model: StreamWork = { steps: [], mayWait: false }
  for (const step of steps) {
    switch (step.kind) {
      case "streamSource":
        model = sourceWork(step)
        break
      case "streamTransform":
        if (step.transform === "take" && step.limit !== undefined) {
          if (step.limit === 0) model = { steps: [], count: 0, mayWait: false, pulls: [] }
          else if (model.pulls !== undefined) {
            const pulls = model.pulls.slice(0, step.limit)
            model = { ...model, pulls, count: pulls.length }
          } else if (model.count !== undefined && step.limit < model.count) {
            model = { ...model, steps: [...model.steps, wrapUnknown(step, "downstream demand over an interleaved or opaque producer")] }
          }
        } else if (step.transform === "filter" || step.transform === "changes") {
          if (step.retain === true) break
          const { count: _count, pulls, ...retained } = model
          model =
            step.retain === false && pulls !== undefined
              ? { ...retained, count: 0, pulls: [], steps: [...retained.steps, ...pulls.flat()] }
              : {
                  ...retained,
                  steps:
                    pulls?.some((pull) => pull.length > 0) === true
                      ? [...retained.steps, wrapUnknown(step, "data-dependent retention changes demand on an effectful producer")]
                      : retained.steps,
                }
        } else {
          model = { ...model, steps: [...model.steps, wrapUnknown(step, `${step.op} element-dependent transform`)] }
        }
        break
      case "streamBuffer": {
        const { pulls, ...buffered } = model
        if (pulls?.some((pull) => pull.length > 0) === true)
          model = {
            ...buffered,
            steps: [...buffered.steps, step, wrapUnknown(step, "buffered producer and consumer effects require a shared scheduler")],
          }
        else if (step.strategy === "dropping" || step.strategy === "sliding") {
          const { count: _count, ...rest } = buffered
          model = { ...rest, steps: [...rest.steps, step] }
        } else model = { ...model, steps: [...model.steps, step] }
        break
      }
      case "map":
      case "flatMap":
      case "switchMap": {
        const count = model.count
        if (step.kind === "switchMap" || (step.concurrency !== undefined && step.concurrency !== "sequential" && step.concurrency !== 1)) {
          // The plan records the concurrency semantics even when the body is allocation independent.
          model = { ...model, steps: [...model.steps, count === undefined ? step : { ...step, concurrency: Math.max(1, count) }] }
        }
        model = mapped(step, model, count)
        break
      }
      case "ensuring": {
        const inner = lowerStream(step.inner ?? [])
        if (step.finalizer === undefined) model = { ...inner, steps: [...inner.steps, wrapUnknown(step, "missing Stream finalizer")] }
        else model = { ...inner, finalizers: [...(inner.finalizers ?? []), step.finalizer] }
        break
      }
      case "recover": {
        const inner = lowerStream(step.inner)
        model = {
          steps: [
            {
              ...step,
              inner: [scoped(materializeWork(inner, step.line), step.line)],
              handlers: step.handlers.map((h) => ({ ...h, steps: [scoped(materializeWork(lowerStream(h.steps), step.line), step.line)] })),
            },
          ],
          mayWait: false,
        }
        break
      }
      case "streamInterruptWhen": {
        if (step.inner === undefined) {
          model = { ...model, steps: [...model.steps, wrapUnknown(step, "missing interrupting Effect")] }
          break
        }
        model = {
          steps: [
            {
              kind: "race",
              branches: [[scoped(materializeWork(model, step.line), step.line)], step.inner],
              concurrency: "unbounded",
              settle: "first",
              op: step.op,
              line: step.line,
            },
          ],
          mayWait: false,
        }
        break
      }
      case "choice":
      case "branch":
        // Stateful branching in a stream constructor must select a stream and then materialize it.
        model = {
          steps: [
            step.kind === "branch"
              ? { ...step, thenSteps: materializeWork(lowerStream(step.thenSteps), step.line), elseSteps: materializeWork(lowerStream(step.elseSteps), step.line) }
              : { ...step, alternatives: step.alternatives.map((s) => materializeWork(lowerStream(s), step.line)) },
          ],
          mayWait: false,
        }
        break
      case "streamRun":
        model = { ...model, steps: [...model.steps, wrapUnknown(step, "nested stream runner")] }
        break
      default:
        model = { ...model, steps: [...model.steps, step] }
    }
  }
  return model
}

export const materializeStream = (steps: readonly EffectStep[], line: number, consumer?: readonly EffectStep[]): readonly EffectStep[] => {
  const work = lowerStream(steps)
  const hasConsumer = work.count !== 0 && consumer !== undefined && consumer.some((step) => step.kind !== "effectValue")
  const materialized = !hasConsumer
    ? work
    : work.pulls !== undefined
      ? { ...work, pulls: work.pulls.map((pull) => [...pull, ...consumer!]) }
      : {
          ...work,
          steps: [...work.steps, { kind: "unknown" as const, line, op: "Stream.runForEach with unresolved emission or scheduling order" }],
        }

  return [scoped(materializeWork(materialized, line), line)]
}

const streamExpression = (steps: readonly EffectStep[]): boolean => {
  const end = steps.filter((step) => step.kind !== "return").at(-1)
  if (end === undefined) return false
  if (end.kind === "gen") return end.op === "effect" && streamExpression(end.inner)
  if (end.kind === "branch") return streamExpression(end.thenSteps) && streamExpression(end.elseSteps)
  return end.op.startsWith("Stream.") && end.kind !== "streamRun"
}

const materializeTopLevel = (steps: readonly EffectStep[], line: number): readonly EffectStep[] => {
  if (!streamExpression(steps)) return steps
  const end = steps.filter((step) => step.kind !== "return").at(-1)!
  if (end.kind === "gen") return steps.map((step) => (step === end ? { ...end, inner: materializeTopLevel(end.inner, line) } : step))
  if (end.kind === "branch")
    return steps.map((step) => (step === end ? { ...end, thenSteps: materializeTopLevel(end.thenSteps, line), elseSteps: materializeTopLevel(end.elseSteps, line) } : step))
  return materializeStream(
    steps.filter((step) => step.kind !== "return"),
    line
  )
}

export const modeledEntry = (pipeline: EffectPipeline): readonly EffectStep[] => (pipeline.kind === "stream" ? materializeTopLevel(pipeline.steps, pipeline.line) : pipeline.steps)
