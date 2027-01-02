// A scenario checks explicit exported calls against an additional module
// graph. Its evidence is existential and cannot discharge a universal goal
// or replace any result from the original graph.
import { someAsync } from "../../lang/ts/async"
import { createHash } from "node:crypto"
import type { ReceiptClaim, TrustBoundaryItem } from "../../receipt"
import type { DataflowProgram } from "../ts-dataflow"
import { getOrCreateDataflowProgram } from "../ts-dataflow"
import { captureCases, replayCapturedInputs, type BranchCase, type BranchTrace } from "./float-replay"
import type { AutoProofFile, AutoProofOptions, BranchEvidence } from "./types"

export interface BranchImport {
  readonly specifier: string
  readonly importers: readonly string[]
  readonly code: string
}

export interface BranchScenario {
  readonly label: string
  readonly calls: readonly BranchCase[]
  readonly modules?: readonly BranchImport[]
}

export const captureScenario = ({ label, calls, modules }: BranchScenario) => ({
  label,
  calls: captureCases(calls),
  modules: modules?.map(({ specifier, code, importers }) => ({ specifier, code, importers: [...importers] })),
})
type PreparedScenario = ReturnType<typeof captureScenario>

type Binding = Omit<BranchImport, "code"> & { readonly digest: string }

export interface BranchScenarioResult {
  readonly label: string
  readonly graphDigest: string
  readonly bindings: readonly Binding[]
  readonly traces: readonly BranchTrace[]
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const digest = (data: string) => createHash("sha256").update(data).digest("hex")
const ruleId = "ts/unreachable-or-assertion-fail"

// Check the graph the compiler actually bound. A resolver that indexes
// requests by directory may also bind a sibling's otherwise missing import.
// The trust boundary names source files, so such a replay would be invalid.
const validateBindings = async (linked: DataflowProgram, sources: readonly AutoProofFile[], models: readonly AutoProofFile[], bindings: readonly Binding[]) => {
  const { ts } = linked
  const affected = new Set(bindings.map((binding) => binding.specifier))
  const grants = new Map(models.map((model, i) => [linked.getSourceFile(model.path), bindings[i]!]))
  for (const file of sources) {
    const source = linked.getSourceFile(file.path)
    if (!source) throw new TypeError("Missing branch source " + file.path)
    for (const ref of source.imports) {
      if (!ts.isStringLiteralLike(ref)) continue
      const expected = linked.resolveSourceFile(file.path, ref.text)
      const grant = expected && grants.get(expected)
      if (!grant && !affected.has(ref.text)) continue
      const sym = await linked.symbolOf(ref)
      const actual = (sym?.valueDeclaration ?? sym?.declarations?.[0])?.getSourceFile()
      if (expected !== actual || (grant && (grant.specifier !== ref.text || !grant.importers.includes(file.path))))
        throw new TypeError("Branch import " + ref.text + " resolved outside its declared binding in " + file.path)
    }
  }
}

const linkedScenario = async (prog: DataflowProgram, files: readonly AutoProofFile[], scenario: PreparedScenario) => {
  const { ts } = prog
  if (!scenario.label.trim()) throw new TypeError("A branch scenario needs a name")
  const paths = new Map(files.map((f) => [f.path, f]))
  const bySource = new Map<string, Map<string, string>>()
  const modules: AutoProofFile[] = []
  const bindings: Binding[] = []
  for (const { specifier, importers, code } of scenario.modules ?? []) {
    const hash = digest(code)
    const path = "__branch_replay__/" + modules.length + "-" + hash + ".ts"
    if (!importers.length || prog.getSourceFile(path)) throw new TypeError("A scenario module needs a distinct import binding")
    for (const importer of importers) {
      const f = paths.get(importer)
      const source = f && prog.getSourceFile(f.path)
      if (!source || !f) throw new TypeError("Unknown importer " + importer)
      const edges = bySource.get(importer) ?? new Map(f.imports)
      const found = await someAsync(source.statements, async (stmt) => {
        if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) return false
        const ref = stmt.moduleSpecifier
        return ref && ts.isStringLiteral(ref) && ref.text === specifier && !(await prog.checker.getSymbolAtLocation(ref))
      })
      // Supplying an explicit map replaces the project's automatic module
      // resolution. Keep the original edges, including literal dynamic imports.
      if (!f.imports) {
        for (const ref of source.imports) {
          if (!ts.isStringLiteralLike(ref)) continue
          const target = prog.resolveSourceFile(importer, ref.text)
          if (target) edges.set(ref.text, target.fileName)
        }
      }
      if (!found || edges.has(specifier)) throw new TypeError("Scenario binding requires an unresolved import of " + specifier + " in " + importer)
      edges.set(specifier, path)
      bySource.set(importer, edges)
    }
    bindings.push({ specifier, importers: [...importers], digest: hash })
    modules.push({ path, code, imports: new Map() })
  }
  const sources = [...files.map((f) => (bySource.has(f.path) ? { ...f, imports: bySource.get(f.path)! } : f)), ...modules]
  for (const call of scenario.calls) if (!paths.has(call.file)) throw new TypeError("A scenario call must enter original source")
  if (modules.length) {
    const linked = await getOrCreateDataflowProgram(ts, sources)
    await validateBindings(linked, sources, modules, bindings)
    for (const model of modules) {
      const source = linked.getSourceFile(model.path)
      if (!source || !ts.isExternalModule(source) || linked.program.getSyntacticDiagnostics(source).length)
        throw new TypeError("A branch import model must be a valid TypeScript module")
    }
  }
  // Include the resolved import edges as well as every source unit, even
  // when the corresponding public export is not the first module.
  const graphDigest = digest(JSON.stringify(sources.map((f) => [f.path, digest(f.code), f.imports ? [...f.imports] : null])))
  return { bindings, sources, graphDigest }
}

type Reached = Extract<BranchEvidence, { status: "reachable" }>
export const runScenario = async (
  prog: DataflowProgram,
  files: readonly AutoProofFile[],
  selected: ReadonlySet<string>,
  scenario: PreparedScenario,
  options: AutoProofOptions
): Promise<BranchScenarioResult> => {
  const { bindings, sources, graphDigest } = await linkedScenario(prog, files, scenario)
  const traces = await replayCapturedInputs(sources, scenario.calls, options)
  const pairs = new Map<string, Map<Reached["arm"], Reached>>()
  for (const t of traces)
    for (const arm of t.reached) {
      // Startup, unselected callees, and assumptions themselves do not
      // witness execution of the selected source under this invocation.
      if (!t.invocation || !arm.witness.includes(t.invocation) || !selected.has(arm.location.slice(0, arm.location.lastIndexOf(":")))) continue
      const key = JSON.stringify([arm.location, arm.column, arm.condition])
      const pair = pairs.get(key) ?? new Map()
      if (!pair.has(arm.arm)) pair.set(arm.arm, arm)
      pairs.set(key, pair)
    }
  const proved: ReceiptClaim[] = []
  for (const pair of pairs.values()) {
    const yes = pair.get("then"),
      no = pair.get("else")
    if (!yes || !no) continue
    proved.push({
      ruleId,
      subject: yes.location,
      property: "Both arms of `" + yes.condition + "` at column " + yes.column + " are reachable under scenario " + JSON.stringify(scenario.label) + ".",
      level: yes.level === "smt-proved" && no.level === "smt-proved" ? "smt-proved" : "static-ir-proved",
      detail: ["Module graph " + graphDigest, ...[yes, no].map((x) => x.arm + " via " + [...x.witness, ...x.queryDigests].join(", "))].join(". "),
    })
  }
  const trustBoundary = bindings.map(({ specifier, importers, digest }): TrustBoundaryItem => ({
    surface: "branch scenario " + scenario.label + " import " + specifier,
    reason: "The supplied module " + digest + " models this dependency for " + importers.join(", ") + ".",
    mitigation: "Replay the same calls with the pinned dependency and check the observed values and effects.",
  }))
  return { label: scenario.label, graphDigest, bindings, traces, proved, trustBoundary }
}
