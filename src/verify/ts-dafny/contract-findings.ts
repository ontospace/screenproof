import type { BayleafMemberOutcome } from "../bayleaf"
import type { ContractFinding, IrFunction, IrModule, TranslatedCounterexample, TrustBoundaryNote } from "./types"
import { createReplay } from "./replay-machine"
import { displayArguments } from "./replay-heap"
import { replayInputs } from "./replay-inputs"
import { displayValue, type Value } from "./replay-values"
import { scrubDafnyTempPaths } from "./verify-helpers"

interface MemberMeta {
  readonly name: string
  readonly line: number
  readonly filePath: string
  readonly params?: readonly string[]
  readonly isMethod?: boolean
  readonly hasReturn?: boolean
  readonly ensuresText?: readonly string[]
}

export const memberMeta = (fn: IrFunction): MemberMeta => ({
  name: fn.name,
  line: fn.line,
  filePath: fn.filePath,
  params: fn.params.map((param) => param.name),
  isMethod: fn.isMethod || fn.bodyExpr === undefined,
  hasReturn: !(fn.returnType.kind === "prim" && fn.returnType.name === "unit"),
  ...(fn.ensuresText !== undefined ? { ensuresText: fn.ensuresText } : {}),
})

export const sanitizeTrustNotes = (notes: readonly TrustBoundaryNote[]): readonly TrustBoundaryNote[] =>
  notes.map((n) => {
    const reason = scrubDafnyTempPaths(n.reason)
    return reason === n.reason ? n : { ...n, reason }
  })

const humanizeContractExpr = (text: string): string =>
  text
    .replace(/\\result\b/g, "result")
    .replace(/<==>/g, "if and only if")
    .replace(/==>/g, "implies")
    .replace(/\bOption<([^>]*)>/g, "$1 | undefined")
    .replace(/\s+/g, " ")
    .trim()

/** Test feasibility in the original parameter domains. A satisfying point
 * in the order abstraction may live between two adjacent Float64 values. */
export const sourceWitness = async (mod: IrModule, root: IrFunction): Promise<readonly Value[] | undefined> => {
  const fn = mod.sourceFunctions?.get(root.dafnyName)
  if (!fn) return undefined
  const machine = createReplay(mod)
  for (const input of await replayInputs(mod, fn)) {
    if (machine.exhausted()) break
    try {
      if (machine.attempt(fn, structuredClone(input), true) === undefined) return input
    } catch {
      continue
    }
  }
  return undefined
}

export const hasSourceWitness = async (mod: IrModule, root: IrFunction): Promise<boolean> => (await sourceWitness(mod, root)) !== undefined

interface Input {
  readonly values: readonly Value[]
  readonly clause: number
}
/** A failed VC can reflect a weak invariant or a missing extensionality
 * lemma. Replay an actual input before calling it a contract violation. */
const replay = async (
  mod: IrModule,
  fn: IrFunction,
  m?: BayleafMemberOutcome,
  checkResult = false,
  capture?: (input: Input) => void
): Promise<TranslatedCounterexample | undefined> => {
  const failure = m?.failures ?? []
  const post = checkResult || failure.some((f) => f.includes("postcondition could not be proved"))
  const assertion = failure.some((f) => f.includes("assertion might not hold") || f.includes("assertion could not be proved"))
  const requirement = failure.some((f) => f.includes("precondition"))
  const invariant = failure.some((f) => f.includes("invariant"))
  const definedness = !m || failure.some((f) => /destructor|discriminator|must be (?:of type )?Some|does not have the field|might not be a Some/.test(f))
  const progress = !m || failure.some((f) => f.includes("decreases"))
  if (!post && !assertion && !invariant && !requirement && !definedness && !progress) return
  const machine = createReplay(mod)
  for (const input of await replayInputs(mod, fn, m?.counterexample)) {
    if (machine.exhausted()) return
    // A product can reuse a value in two slots. Try distinct allocations as
    // well as the shared reference, keeping aliases within each value.
    const attempts = input.length > 1 && input.some((v) => v !== null && typeof v === "object") ? 2 : 1
    for (let i = 0; i < attempts; i++) {
      try {
        const args = i === 0 ? input.map((v) => structuredClone(v)) : structuredClone(input)
        const saved = structuredClone(args)
        const failed = machine.attempt(fn, args, false, false, definedness)
        if (!failed) continue
        // A preflight failure must identify an explicit source clause.
        // Domain refinements are separately checked by the heap solver.
        if (checkResult && failed.kind === "postcondition" && !fn.ensuresText?.[failed.index ?? -1]) continue
        const confirmed = {
          assertion,
          postcondition: post,
          invariant,
          precondition: requirement || assertion,
          cycle: false,
          progress: false,
          "recursive-progress": progress,
          definedness,
        }
        if (!confirmed[failed.kind] && !(post && failed.completion)) continue
        const bindings = displayArguments(
          fn.params.map((p) => p.name),
          saved
        )
        if (failed.kind === "postcondition" && !(fn.returnType.kind === "prim" && fn.returnType.name === "unit")) bindings.push("result = " + displayValue(failed.value))
        const text = failed.index !== undefined ? fn.ensuresText?.[failed.index] : undefined
        const obligation =
          failed.kind === "recursive-progress"
            ? `recursive decreases in ${failed.callee} did not decrease (${failed.before?.[0]} to ${failed.after?.[0]})`
            : failed.kind === "definedness"
              ? (failed.detail ?? "undefined operation")
              : failed.kind === "precondition"
                ? failed.callee + " requires " + (failed.requirement ? humanizeContractExpr(failed.requirement) : "precondition " + ((failed.index ?? 0) + 1))
                : failed.kind === "invariant" && failed.clause
                  ? "invariant " +
                    humanizeContractExpr(failed.clause.expr) +
                    (failed.iteration === 0 ? " on loop entry" : " after " + failed.iteration + (failed.iteration === 1 ? " loop iteration" : " loop iterations"))
                  : failed.kind === "assertion"
                    ? "assertion" + (failed.callee ? " in " + failed.callee : "")
                    : text
                      ? "ensures " + humanizeContractExpr(text)
                      : "return type refinement"
        if (failed.kind === "postcondition" && failed.index !== undefined) capture?.({ values: saved, clause: failed.index })
        return {
          functionName: fn.name,
          filePath: fn.filePath,
          line: failed.clause?.line ?? fn.line,
          confirmedObligation: true,
          replayed: true,
          ...(m?.counterexample?.trim() ? { hasRawCounterexample: true } : {}),
          bindings: bindings.join(", ") || "No arguments",
          message: "Contract violated in " + fn.name + ": " + obligation,
        }
      } catch {
        // Cannot interpret this path. No partial trace is used as evidence.
      }
    }
  }
  return undefined
}

/** Preserve actual values and aliases for a separate solver check. Never
 * reconstruct a heap by parsing the human-readable bindings. */
export const replayedPostcondition = async (mod: IrModule, root: IrFunction) => {
  const fn = mod.sourceFunctions?.get(root.dafnyName)
  if (!fn || fn.filePath !== root.filePath || fn.line !== root.line) return
  let input: Input | undefined
  const witness = await replay(mod, fn, undefined, true, (captured) => {
    input = captured
  })
  if (witness && input) return { witness, input }
}

/** A source execution can refute a definedness or explicit result
 * obligation. A search without a witness never authorizes a proof. */
export const replaySourceFailure = async (mod: IrModule, root: IrFunction, checkResult = false): Promise<ContractFinding | undefined> => {
  const fn = mod.sourceFunctions?.get(root.dafnyName)
  if (!fn) return undefined
  const witness = await replay(mod, fn, undefined, checkResult)
  if (!witness) return undefined
  return {
    ruleId: "ts/contract-violation",
    severity: "error",
    level: "property-checked",
    line: witness.line ?? fn.line,
    column: 1,
    filePath: fn.filePath,
    functionName: fn.name,
    message: witness.message,
    ...(witness.bindings ? { counterexample: witness.bindings } : {}),
  }
}

export const translateCounterexamples = async (
  members: readonly BayleafMemberOutcome[],
  memberMap: ReadonlyMap<string, MemberMeta>,
  mod: IrModule
): Promise<readonly TranslatedCounterexample[]> => {
  const byMember = new Map<string, TranslatedCounterexample>()
  for (const m of members) {
    if (m.outcome !== "Errors") continue
    const name = m.name.startsWith(mod.name + ".") ? m.name.slice(mod.name.length + 1) : m.name
    if (byMember.get(name)?.replayed) continue
    const info = memberMap.get(m.name) ?? memberMap.get(name)
    const fn = mod.sourceFunctions?.get(name)
    const witness = info && fn && mod.functions.some((f) => f.dafnyName === name) ? await replay(mod, fn, m) : undefined
    if (witness) {
      byMember.set(name, witness)
      continue
    }
    const errors = m.failures?.filter(Boolean).join(". ") || "The engine did not identify the failed obligation."
    byMember.set(name, {
      ...(info ? { functionName: info.name, filePath: info.filePath, line: info.line } : {}),
      ...(m.counterexample?.trim() ? { hasRawCounterexample: true } : {}),
      message: "Cannot verify " + (info?.name ?? name) + ". " + errors + ". No source counterexample was confirmed.",
    })
  }
  return [...byMember.values()]
}
