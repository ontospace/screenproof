// Encode every source path and its events for kernel composition. The solver checks the
// projected state transitions under the path conditions, rather than receiving a verdict.
import type { FlowEvent, FlowState, ServerFlow, Test, Value } from "./types"
import { accepts, describeTest, domain, type Sample } from "./values"

type Input = Test["input"]

interface Partition {
  readonly name: string
  readonly values: readonly Sample[]
}

const inputPartitions = (flow: ServerFlow): ReadonlyMap<string, Partition> => {
  const byInput = new Map<string, { readonly input: Input; readonly tests: Test[] }>()
  for (const path of flow.paths) {
    for (const test of path.tests) {
      const entry = byInput.get(test.input.id)
      if (entry !== undefined) entry.tests.push(test)
      else byInput.set(test.input.id, { input: test.input, tests: [test] })
    }
  }
  return new Map([...byInput.entries()].map(([id, entry], i) => [id, { name: `input${i}`, values: domain(entry.input, entry.tests) }]))
}

const emitGuard = (tests: readonly Test[], partitions: ReadonlyMap<string, Partition>): string => {
  const factors = new Set<string>()
  for (const t of tests) {
    const part = partitions.get(t.input.id)
    if (part === undefined) {
      factors.add("false")
      continue
    }
    const matching = part.values.flatMap((v, i) => (accepts(t, v) ? [`${part.name} == ${i}`] : []))
    if (matching.length !== part.values.length) factors.add(matching.length === 0 ? "false" : `(${matching.join(" || ")})`)
  }
  return [...factors].join(" && ") || "true"
}

export const emitServerFlowMethod = (
  name: string,
  flow: ServerFlow,
  emitPath: (path: FlowState, checked: (input: Input, testOrdinal: number) => string) => readonly string[] | undefined
): string => {
  const inputPart = inputPartitions(flow)
  const inputs = [...inputPart.values()]
  const paths = flow.paths.flatMap((path) => {
    const instructions = emitPath(path, (input, testOrdinal) => {
      const part = inputPart.get(input.id)
      if (part === undefined) return "false"
      const hypothetical = new Map([[input.id, { ...part, name: "candidate" }]])
      const prefix = path.tests.filter((t) => t.input.id === input.id).slice(0, testOrdinal)
      const refined = emitGuard(prefix, hypothetical)
      const present = emitGuard([{ input, kind: "truthy", positive: true, at: "" }], hypothetical)
      return `(forall candidate: nat :: candidate < ${part.values.length} && (${refined}) ==> (${present}))`
    })
    if (instructions === undefined) return []
    const condition = emitGuard(path.tests, inputPart)
    return [`    if ${condition} {\n${instructions.map((line) => `      ${line}`).join("\n")}\n    }`]
  })
  return [
    `  method ${name}(${inputs.map((part) => `${part.name}: nat`).join(", ")})`,
    ...inputs.map((part) => `    requires ${part.name} < ${part.values.length}`),
    "  {",
    ...new Set(paths),
    "  }",
  ].join("\n")
}

export const describePath = (path: FlowState, summary: string): string => {
  const decisions = [...new Set(path.tests.map(describeTest))]
  return decisions.length > 0 ? `when ${decisions.join(", ")}, ${summary}` : summary
}

export const thrownAtBoundary = (path: FlowState): Value | undefined => {
  const completion = path.completion
  if (completion.kind === "throw") return completion.value
  if (completion.kind === "return" && completion.value.kind === "promise" && completion.value.rejected) return completion.value.value
  return undefined
}

export const matchingEvent = (e: FlowEvent, kind: string, site: string): boolean => e.kind === kind && e.site === site
