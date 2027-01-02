import type { Node, SourceFile } from "../../lang/ts"
import { isTsxRel, resolveLocalTsImport, type TsModule } from "../ast-utils"
import { asConstant, collectTerms, equal, evaluate, literal, op, or, type Term } from "../hydration/terms"
import { exceedsBranchBudget } from "../audit-rules"
import { DecisionEngine, formatWitness } from "./decision"
import { gapTouchesSites } from "./execution"
import { AuditResults, relativeSourcePath, sourceLocation } from "./findings"
import type { Model } from "./model"
import { knownInState } from "./operators"
import { importsOf } from "./source-index"

const DEFAULT_ENTRIES = [
  "src/main.tsx",
  "src/main.ts",
  "src/index.tsx",
  "src/index.ts",
  "main.tsx",
  "index.tsx",
  "src/main.jsx",
  "src/main.js",
  "src/index.jsx",
  "src/index.js",
  "main.jsx",
  "index.jsx",
]
const NON_APP = new Set(["e2e", "playground", "example", "examples", "story", "stories", "fixture", "fixtures", "__tests__", ".worktrees"])
const RESOURCE_EXTENSIONS = new Set(["css", "scss", "sass", "less", "json", "svg", "png", "jpg", "jpeg", "webp", "gif", "woff", "woff2", "ttf", "txt", "wasm", "ico"])

export const detectEntry = (files: ReadonlySet<string>, requested: string | undefined): string | undefined =>
  requested === undefined ? DEFAULT_ENTRIES.find((entry) => files.has(entry)) : files.has(requested) ? requested : undefined

interface BranchInventory {
  readonly decisions: number
}

/** Count the syntactic control decisions specified by the branch-budget option. */
export const branchInventory = (ts: TsModule, source: SourceFile): BranchInventory => {
  let decisions = 0
  const kinds = new Set([
    ts.SyntaxKind.IfStatement,
    ts.SyntaxKind.ConditionalExpression,
    ts.SyntaxKind.CaseClause,
    ts.SyntaxKind.CatchClause,
    ts.SyntaxKind.WhileStatement,
    ts.SyntaxKind.DoStatement,
    ts.SyntaxKind.ForStatement,
    ts.SyntaxKind.ForInStatement,
    ts.SyntaxKind.ForOfStatement,
  ])
  const shortCircuit = new Set([ts.SyntaxKind.AmpersandAmpersandToken, ts.SyntaxKind.BarBarToken, ts.SyntaxKind.QuestionQuestionToken])
  const visit = (node: Node) => {
    if (kinds.has(node.kind) || (ts.isBinaryExpression(node) && shortCircuit.has(node.operatorToken.kind))) decisions++
    ts.forEachChild(node, visit)
  }
  visit(source)
  return { decisions }
}

export const checkBranchBudget = (ts: TsModule, source: SourceFile, max: number, results: AuditResults, severity: "warning" | "error") => {
  const file = relativeSourcePath(source)
  if (!isTsxRel(file) || !results.has("branch-budget")) return
  const { decisions } = branchInventory(ts, source)
  if (exceedsBranchBudget(decisions, max))
    results.issue({
      file,
      code: "branch-budget",
      severity,
      level: "unverified",
      message: `${file.endsWith(".jsx") ? "JSX" : "TSX"} file has ${decisions} branch nodes (budget ${max}). Move state logic into a pure UI machine module.`,
    })
}

interface ModuleOptions {
  readonly entry?: string
  readonly forbiddenImports?: readonly string[]
}

const mismatchedImportLanguage = (path: Term, forbidden: readonly string[]): Term =>
  or(
    ...forbidden.flatMap((entry) => [
      equal(path, literal(entry)),
      op("Bool", "str.prefixof", (prefix, actual) => String(actual).startsWith(String(prefix)), literal(`${entry}/`), path),
    ])
  )

const moduleTargets = (sources: readonly SourceFile[], ts: TsModule): ReadonlyMap<string, readonly { readonly at: Node; readonly specifier: string }[]> =>
  new Map(sources.map((source) => [relativeSourcePath(source), importsOf(ts, source)]))

const canEscapeRelativeGraph = (specifier: string): boolean => {
  if (specifier.startsWith("#") || specifier.startsWith("@/") || specifier.startsWith("/")) return true
  if (!specifier.startsWith(".")) return false
  const name = specifier.split("/").at(-1) ?? ""
  const extension = name.slice(name.lastIndexOf(".") + 1).toLowerCase()
  return !RESOURCE_EXTENSIONS.has(extension)
}

const inApplication = (file: string): boolean =>
  isTsxRel(file) &&
  !file
    .split("/")
    .slice(0, -1)
    .some((dir) => NON_APP.has(dir))

interface Edge {
  readonly to: string
  readonly specifier: string
}

const traceTo = (entry: string, target: string, previous: ReadonlyMap<string, { readonly from: string; readonly specifier: string }>): string => {
  const path = [target]
  let current = target
  while (current !== entry) {
    const edge = previous.get(current)
    if (!edge) break
    path.push(`--${JSON.stringify(edge.specifier)}-->`, edge.from)
    current = edge.from
  }
  return path.reverse().join(" ")
}

/** Build load edges from parsed runtime declarations and replayed import-expression paths. */
export const checkModules = async (
  ts: TsModule,
  sources: readonly SourceFile[],
  files: ReadonlySet<string>,
  model: Model | undefined,
  engine: DecisionEngine,
  results: AuditResults,
  options: ModuleOptions
): Promise<{ readonly reachableFiles: readonly string[]; readonly deadFiles: readonly string[] }> => {
  const entry = detectEntry(files, options.entry)
  const forbidden = options.forbiddenImports ?? []
  const graph = new Map<string, Edge[]>()
  const unknown = new Map<string, string>()
  const findings = new Set<string>()
  const byFile = moduleTargets(sources, ts)
  const edge = (at: Node, specifier: string): void => {
    const site = sourceLocation(at)
    const target = resolveLocalTsImport(site.file, specifier, files)
    if (target) {
      const list = graph.get(site.file) ?? []
      list.push({ to: target, specifier })
      graph.set(site.file, list)
    } else if (canEscapeRelativeGraph(specifier)) unknown.set(site.file, `Module specifier ${JSON.stringify(specifier)} cannot be resolved in the snapshot.`)
  }
  const blocked = (at: Node, specifier: string, level: "static-ir-proved" | "smt-proved" | "model-checked", witness = ""): void => {
    const site = sourceLocation(at)
    findings.add(site.file)
    results.issue({
      ...site,
      severity: "error",
      code: "forbidden-import",
      level,
      message: `Forbidden import ${JSON.stringify(specifier)}.`,
      counterexample: `${JSON.stringify(specifier)} matches the configured exact module name or package-subpath language.${witness ? ` Inputs: ${witness}.` : ""}`,
    })
  }

  for (const edges of byFile.values()) {
    for (const { at, specifier } of edges) {
      edge(at, specifier)
      if (forbidden.some((pattern) => specifier === pattern || specifier.startsWith(`${pattern}/`))) blocked(at, specifier, "static-ir-proved")
    }
  }
  if (model) {
    for (const dynamic of model.observed.imports) {
      const at = sourceLocation(dynamic.node)
      const reached = await engine.decide(dynamic.state.conditions)
      if (reached.status === "unsat") continue
      const pathTerms = dynamic.source.kind === "scalar" ? [...dynamic.state.conditions, dynamic.source.term] : dynamic.state.conditions
      const modeled = collectTerms(pathTerms)
        .variables.map(({ id }) => model.approximateInputs.get(id))
        .find((reason) => reason !== undefined)
      if (reached.status === "unknown" || dynamic.state.uncertain || modeled) {
        const reason = reached.status === "unknown" ? reached.reason : (dynamic.state.uncertain ?? modeled!)
        unknown.set(at.file, reason)
        if (forbidden.length) results.inconclusive("forbidden-import", at, reason)
        continue
      }
      const known = knownInState(dynamic.state, dynamic.source)
      if (typeof known === "string") edge(dynamic.node, known)
      else unknown.set(at.file, "A reachable dynamic import does not have a finite, resolved module target.")
      if (forbidden.length === 0 || !results.has("forbidden-import")) continue
      if (dynamic.source.kind !== "scalar" || dynamic.source.term.sort !== "String") {
        results.inconclusive("forbidden-import", at, "The dynamic import specifier has unresolved string coercion.")
        continue
      }
      const specifier = dynamic.source.term
      const goal = mismatchedImportLanguage(specifier, forbidden)
      const decision = await engine.decide(dynamic.state.conditions, goal)
      if (decision.status === "unknown") results.inconclusive("forbidden-import", at, decision.reason)
      else if (decision.status === "sat") {
        const matched = evaluate(specifier, decision.assignment)
        if (typeof matched === "string") blocked(dynamic.node, matched, decision.level, formatWitness([...dynamic.state.conditions, goal], decision.assignment))
      } else {
        if (asConstant(goal) === undefined)
          results.proved(
            "forbidden-import",
            at,
            "Reachable dynamic module specifiers are outside the forbidden package language",
            decision.level,
            `Solved the dynamic import obligation against ${forbidden.length} configured name/subpath pattern(s).`
          )
      }
    }
    for (const gap of model.observed.gaps) {
      if (!gapTouchesSites(gap, model.importSites)) continue
      if (gap.state && (await engine.decide(gap.state.conditions)).status === "unsat") continue
      const site = sourceLocation(gap.node)
      const affected = gap.state?.frame.file ?? gap.file
      unknown.set(relativeSourcePath(affected), gap.reason)
      if (forbidden.length) results.inconclusive("forbidden-import", site, gap.reason)
    }
  }

  if (forbidden.length > 0)
    for (const [file, imports] of byFile) {
      // Symbolic dynamic import obligations are recorded on their own sites.
      const staticCount = imports.length
      if (staticCount && !findings.has(file))
        results.proved(
          "forbidden-import",
          { file },
          "No static runtime import or re-export matches the forbidden package policy",
          "static-ir-proved",
          `Checked ${staticCount} static module declaration(s) against ${forbidden.length} configured name/subpath pattern(s).`
        )
    }

  if (!entry || !results.has("dead-component")) {
    if (options.entry && !entry) results.inconclusive("dead-component", { file: options.entry }, "The selected JSX entry is absent from the source snapshot.")
    return { reachableFiles: options.entry && !entry ? [] : [...files].sort(), deadFiles: [] }
  }
  results.boundary({
    surface: "TypeScript runtime module graph",
    reason:
      "Edges use verbatim runtime declarations, source-relative resolution, and feasible modeled import calls. External package internals and custom bundler alias or virtual module resolution are outside the graph.",
    mitigation: "Provide the complete module snapshot and an entry that represents the deployed application.",
  })
  const queue = [entry]
  const reachable = new Set(queue)
  const previous = new Map<string, { readonly from: string; readonly specifier: string }>()
  for (let head = 0; head < queue.length; head++) {
    const from = queue[head]!
    for (const { to, specifier } of graph.get(from) ?? []) {
      if (reachable.has(to)) continue
      reachable.add(to)
      previous.set(to, { from, specifier })
      queue.push(to)
    }
  }
  const deadFiles: string[] = []
  const missingSource = queue.find((file) => !byFile.has(file))
  const unknownSource = queue.find((file) => unknown.has(file))
  if (missingSource || unknownSource)
    results.inconclusive(
      "dead-component",
      { file: missingSource ?? unknownSource! },
      missingSource ? "A reachable source file is missing or has parse errors in the module snapshot." : unknown.get(unknownSource!)!
    )
  for (const file of files) {
    if (!inApplication(file)) continue
    if (reachable.has(file))
      results.proved("dead-component", { file }, "A runtime module path connects the selected entry to this component file", "model-checked", traceTo(entry, file, previous))
    else if (!missingSource && !unknownSource) {
      deadFiles.push(file)
      results.issue({
        file,
        severity: "warning",
        code: "dead-component",
        level: "model-checked",
        message: `Component file "${file}" is unreachable from entry "${entry}".`,
        counterexample: `Exhausted the runtime import graph from ${JSON.stringify(entry)} after visiting ${reachable.size} module(s) without reaching ${JSON.stringify(file)}.`,
      })
    }
  }
  return { reachableFiles: [...reachable].sort(), deadFiles: deadFiles.sort() }
}
