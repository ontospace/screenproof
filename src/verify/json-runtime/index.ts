import type { Node } from "../../lang/ts"
import { computeDigest, mintEngineReceipt, type ReceiptClaim, type ReceiptFinding } from "../../receipt"
import type { DataflowProgram } from "../ts-dataflow"
import { Fault, Split, Unsupported } from "./domain"
import { entries, type Entry } from "./entries"
import { Execution, type Hosts } from "./execute"

export const JSON_RUNTIME = "core/json-runtime"
export const JSON_BOUNDARY =
  "One synchronous entry after module initialization. Declared text inputs and string-valued host calls supply arbitrary strings. Hosts are effect-free, built-ins are unmodified and resource exhaustion is excluded."
const property = "No uncaught JSON syntax error, nullish property read, call of a non-callable JSON value or primitive-conversion failure."
const location = (node: Node, path: string) => {
  const point = node.getSourceFile().getLineAndCharacterOfPosition(node.getStart())
  return { location: path + ":" + (point.line + 1) + ":" + (point.character + 1), line: point.line + 1, column: point.character + 1 }
}

type Options = Hosts & { maxStates?: number; signal?: AbortSignal; timeoutMs?: number }
type Report = { findings: ReceiptFinding[]; proved: ReceiptClaim[] }
type Witness = { inputs: Record<string, unknown>; trace: readonly string[]; throughArray: boolean; assumptions: readonly string[] }
type Escape = { fault: Fault; examples: Witness[]; conditional: string[] }

// A state is a prefix of semantic choices. Re-evaluation from that prefix
// reconstructs the exact store, control stack and input tree without merging
// mutations across branches. A split supplies all successor classes. Only
// terminal states decide the escape property, after unwinding handlers.
const checkEntry = async (program: DataflowProgram, path: string, digest: string, entry: Entry, options: Options, report: Report) => {
  const start = location(entry.site, path)
  const subject = start.location + " " + entry.name
  const budget = options.maxStates ?? 4096
  const deadline = Date.now() + (options.timeoutMs ?? 10000)
  const pending: number[][] = [[]]
  const gaps = new Set<string>()
  const escapes = new Map<string, Escape>()
  const assumptions = new Set<string>()
  const graph: unknown[] = []
  let checked = 0,
    states = 0,
    conversions = 0
  while (pending.length) {
    if (options.signal?.aborted || Date.now() > deadline || states >= budget) {
      gaps.add(options.signal?.aborted ? "Cancelled." : states >= budget ? "JSON state budget exhausted (" + budget + ")." : "JSON verification timed out.")
      break
    }
    const prefix = pending.pop()!
    states++
    const machine = new Execution(program, options, prefix)
    let fault: Fault | undefined
    try {
      await machine.run(entry)
    } catch (e) {
      if (e instanceof Split) {
        graph.push([prefix, e.label, e.alternatives])
        for (let i = e.alternatives.length - 1; i >= 0; i--) pending.push([...prefix, i])
        continue
      }
      if (e instanceof Fault) fault = e
      else if (e instanceof Unsupported || e instanceof RangeError) gaps.add(e.message)
      else throw e
    }
    for (const item of machine.assumptions) assumptions.add(item)
    for (const gap of machine.gaps) gaps.add(gap)
    if (machine.conditional.size && !fault) gaps.add("Unconfirmed host contract: " + [...machine.conditional].join(", ") + ".")
    graph.push([prefix, machine.trace, fault?.exception])
    if (!machine.entered || (!machine.parses && !machine.projections)) continue
    checked++
    conversions += machine.conversions
    if (fault) {
      const conditional = [...machine.conditional]
      const key = JSON.stringify([fault.site.getStart(), fault.exception, conditional])
      const item = escapes.get(key) ?? { fault, examples: [], conditional }
      if (!item.examples.some((ex) => ex.throughArray === fault.throughArray)) {
        item.examples.push({ inputs: machine.evidence(), trace: machine.trace, throughArray: fault.throughArray, assumptions: [...machine.assumptions] })
      }
      escapes.set(key, item)
    }
  }
  if (!checked && !gaps.size) return
  const evidence = { subject, property, states, checked, conversions, assumptions: [JSON_BOUNDARY, ...assumptions], graphDigest: computeDigest(JSON.stringify(graph)) }
  const bind = (witness?: unknown) =>
    mintEngineReceipt({
      ruleId: JSON_RUNTIME,
      engine: "model-checker",
      status: witness ? "sat" : "verified",
      projection: witness ? "violated" : "holds",
      queryDigest: computeDigest(JSON.stringify([digest, evidence, budget, witness])),
      assertionCount: witness ? 1 : checked,
    })
  for (const { fault, examples, conditional } of escapes.values()) {
    const { location: where, column } = location(fault.site, path)
    const meta = { subject, exception: fault.exception, conditional, ...examples[0], alternatives: examples.slice(1) }
    const confirmed = !conditional.length
    report.findings.push({
      code: JSON_RUNTIME,
      location: where,
      column,
      meta,
      message: subject + " — " + fault.exception + (confirmed ? "" : " if " + conditional.join(" and ")) + ". " + fault.reason,
      severity: confirmed ? "error" : "inconclusive",
      level: confirmed ? "model-checked" : "unverified",
      remediation:
        fault.exception === "SyntaxError" ? "Handle malformed input in a try/catch." : "Check for a string before converting the parsed value. Guard nullable receivers.",
      counterexample: JSON.stringify(meta),
      ...(confirmed ? { receipt: bind(meta) } : {}),
    })
  }
  if (gaps.size)
    report.findings.push({
      code: JSON_RUNTIME,
      location: start.location,
      column: start.column,
      severity: "inconclusive",
      level: "unverified",
      meta: { subject, states },
      message: subject + " — " + [...gaps].join(" "),
    })
  if (!gaps.size && !escapes.size && checked)
    report.proved.push({
      ruleId: JSON_RUNTIME,
      file: path,
      line: start.line,
      subject,
      property,
      detail: JSON.stringify(evidence),
      level: "model-checked",
      receipt: bind(),
    })
}

export const checkJsonFile = async (program: DataflowProgram, path: string, options: Options): Promise<Report> => {
  const result: Report = { findings: [], proved: [] }
  const file = program.getSourceFile(path)!
  const roots = await entries(program, file)
  if (!roots.length) return result
  const digest = computeDigest(JSON.stringify([path, file.text, options.stringSources, options.stringPrinters]))
  if (program.program.getSyntacticDiagnostics(file).length) {
    result.findings.push({ code: JSON_RUNTIME, location: path, message: "Syntax errors prevent JSON lowering.", severity: "inconclusive", level: "unverified" })
    return result
  }
  for (const entry of roots) await checkEntry(program, path, digest, entry, options, result)
  return result
}
