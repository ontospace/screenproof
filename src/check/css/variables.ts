// css/undefined-variable and css/variable-cycle: the definitions and the dependency graph of custom properties.
import { variableUses, type CssCondition, type CssProject, type PropertyRegistration, type StyleEntry, type VariableUse } from "../../extract/css-rules/model"
import type { CssSelector, CssSite } from "../../lang/css/model"
import { comparePriority, isOrdinary, SheetIndex, wideKeyword } from "./cascade"
import { findUndefined, outsideDefinition } from "./definitions"
import { Environment, negate } from "./environment"
import { covers, coversAncestor, matchesRoot } from "./selectors"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "./solver"

interface Use extends VariableUse, CssSite {
  readonly conditions: readonly CssCondition[]
  /** Absent for a use in keyframes, which can run on any element. */
  readonly selector?: CssSelector
}

const usesOf = (project: CssProject): readonly Use[] =>
  project.sheets.flatMap((sheet) => [
    ...sheet.rules.flatMap(({ rule, conditions }) =>
      rule.declarations.flatMap(({ value, file, line }) => variableUses(value).flatMap((use) => rule.selector.map((selector) => ({ ...use, file, line, conditions, selector }))))
    ),
    ...sheet.keyframes.flatMap((frames) =>
      frames.frames.flatMap(({ declarations }) =>
        declarations.flatMap(({ value, file, line }) => variableUses(value).map((use) => ({ ...use, file, line, conditions: frames.conditions })))
      )
    ),
  ])

const hasInitialValue = ({ syntax, initial }: PropertyRegistration): boolean => initial !== undefined && syntax !== undefined

export const checkUndefinedVariables = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const registered = new Set(project.registrations.filter(hasInitialValue).map(({ name }) => name))
  const inherited = new Set(project.registrations.filter(({ inherits }) => inherits === false).map(({ name }) => name))
  const definitions = Map.groupBy(
    // `initial` makes the property invalid, as if no rule defined it.
    project.sheets.flatMap((sheet) => sheet.entries).filter(({ declaration }) => declaration.property.startsWith("--") && wideKeyword(declaration.value) !== "initial"),
    ({ declaration }) => declaration.property
  )
  const conditionsOf = (name: string): readonly (readonly CssCondition[])[] =>
    registered.has(name) ? [[]] : [...new Set((definitions.get(name) ?? []).map((entry) => entry.conditions))]
  const seen = new Set<string>()
  for (const use of usesOf(project)) {
    const { name, file, line, selector } = use
    if (use.fallback) continue
    const key = `${file}:${line}:${name}`
    const site = { file, line, subject: name }
    const known = definitions.get(name) ?? []
    const reaches = (entry: StyleEntry): boolean =>
      matchesRoot(entry.selector.components)
        ? !inherited.has(name) || covers(entry.selector.components, selector?.components ?? [])
        : selector !== undefined && (inherited.has(name) ? covers : coversAncestor)(entry.selector.components, selector.components)
    const decision = await findUndefined(use.conditions, conditionsOf(name), use.guards.map(conditionsOf), solve)
    if (decision.status === "unsat") {
      const reaching = known.filter(reaches)
      const scoped =
        registered.has(name) ||
        (
          await findUndefined(
            use.conditions,
            reaching.map((entry) => entry.conditions),
            use.guards.map(conditionsOf),
            solve
          )
        ).status === "unsat"
      if (scoped) out.pass(file)
      else if (!seen.has(name)) {
        seen.add(name)
        out.report({
          ...site,
          severity: "inconclusive",
          message: `The element tree decides whether '${name}' is in scope${selector === undefined ? "" : ` on '${selector.text}'`}. Its definitions are on ${[...new Set(known.map((entry) => `'${entry.selector.text}'`))].slice(0, 4).join(", ")}.`,
        })
      }
      continue
    }
    const outside = decision.status === "unknown" ? decision.reason : outsideDefinition(project, name)
    // One open question for each name, and one error for each use.
    const once = outside === undefined ? key : name
    if (seen.has(once)) continue
    seen.add(once)
    if (decision.status === "unknown" || outside !== undefined)
      out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether '${name}' is defined: ${outside}.` })
    else
      out.report({
        ...site,
        severity: "error",
        message:
          `'var(${name})' has no fallback, and ${known.length === 0 ? "no stylesheet defines" : "no definition applies to"} '${name}' ${known.length === 0 ? "" : `when ${decision.witness}`}`.trimEnd() +
          ".",
        witness: JSON.stringify({ variable: name, element: selector?.text ?? "an animated element", environment: decision.witness }),
      })
  }
  return out
}

interface Edge {
  readonly from: string
  readonly to: string
  readonly entry: StyleEntry
  readonly fallback: boolean
}

/** Least fixed point: the names that each name reaches. */
const closure = (edges: readonly Edge[]): ReadonlyMap<string, ReadonlySet<string>> => {
  const reach = new Map<string, Set<string>>()
  for (const { from, to } of edges) reach.set(from, (reach.get(from) ?? new Set<string>()).add(to))
  for (let changed = true; changed;) {
    changed = false
    for (const targets of reach.values())
      for (const target of [...targets])
        for (const next of reach.get(target) ?? [])
          if (!targets.has(next)) {
            targets.add(next)
            changed = true
          }
  }
  return reach
}

const maxCycles = 64

/** Simple cycles through `start`, in order of length. */
const cyclesFrom = (
  start: string,
  edges: readonly Edge[],
  reach: ReadonlyMap<string, ReadonlySet<string>>
): { readonly cycles: readonly (readonly Edge[])[]; readonly complete: boolean } => {
  const cycles: (readonly Edge[])[] = []
  const queue: (readonly Edge[])[] = [[]]
  for (let i = 0; i < queue.length; i += 1) {
    if (queue.length > 4096 || cycles.length >= maxCycles) return { cycles, complete: false }
    const path = queue[i]!
    const at = path.at(-1)?.to ?? start
    for (const edge of edges) {
      if (edge.from !== at) continue
      if (edge.to === start) cycles.push([...path, edge])
      else if (reach.get(edge.to)?.has(start) === true && !path.some(({ from }) => from === edge.to)) queue.push([...path, edge])
    }
  }
  return { cycles, complete: true }
}

export const checkVariableCycles = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const reported = new Set<string>()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    const dependent = sheet.entries.filter(({ declaration }) => declaration.property.startsWith("--") && variableUses(declaration.value).length > 0)
    const edges = dependent.flatMap((entry): readonly Edge[] =>
      variableUses(entry.declaration.value).map(({ name, guards }) => ({ from: entry.declaration.property, to: name, entry, fallback: guards.length > 0 }))
    )
    const global = closure(edges)
    const cyclic = edges.filter(({ from, to }) => to === from || global.get(to)?.has(from) === true)
    for (const { declaration } of dependent) if (!cyclic.some(({ entry }) => entry.declaration === declaration)) out.pass(declaration.file)
    // A cycle needs every declaration on one element, so each selector of a cyclic declaration is a scope.
    for (const scope of new Map(cyclic.map(({ entry }) => [entry.selector.text, entry.selector])).values()) {
      const local = cyclic.filter(({ entry }) => covers(entry.selector.components, scope.components))
      const reach = closure(local)
      for (const start of new Set(local.filter(({ from }) => reach.get(from)?.has(from) === true).map(({ from }) => from))) {
        const { cycles, complete } = cyclesFrom(start, local, reach)
        let open = complete ? undefined : "the dependency graph has too many paths"
        for (const cycle of cycles) {
          const names = cycle.map(({ from }) => from)
          const key = `${sheet.entry}\n${[...names].sort().join(" ")}`
          if (reported.has(key)) break
          const environment = new Environment()
          const goals = cycle.flatMap(({ entry }) => [
            environment.applies(entry.conditions),
            ...index
              .matching(entry.declaration.property, scope)
              .filter((rival) => rival.declaration !== entry.declaration && comparePriority(rival, entry) > 0)
              .map((rival) => negate(environment.applies(rival.conditions))),
          ])
          const decision = await decide(solve, environment, goals)
          if (decision.status === "unsat") continue
          const ordinary = cycle.every(({ entry }) => isOrdinary(entry))
          const reason =
            decision.status === "unknown"
              ? decision.reason
              : (unsupportedText(environment) ??
                (ordinary ? (cycle.some(({ fallback }) => fallback) ? "one reference is inside a fallback, which a browser can skip" : undefined) : "a rule is in a scope"))
          if (reason !== undefined) {
            open ??= reason
            continue
          }
          reported.add(key)
          const first = cycle[0]!.entry.declaration
          out.report({
            file: first.file,
            line: first.line,
            subject: first.property,
            severity: "error",
            message: `The custom properties ${[...names, names[0]!].map((name) => `'${name}'`).join(" → ")} depend on each other on '${scope.text}'. All of them become invalid.`,
            witness: JSON.stringify({
              element: scope.text,
              cycle: cycle.map(({ from, entry }) => `${from} at ${entry.declaration.file}:${entry.declaration.line}`),
              environment: (decision as { readonly witness: string }).witness,
            }),
          })
          open = undefined
          break
        }
        const { entry } = local.find(({ from }) => from === start)!
        if (open !== undefined && !reported.has(`${sheet.entry}\n${start}`)) {
          reported.add(`${sheet.entry}\n${start}`)
          out.report({
            file: entry.declaration.file,
            line: entry.declaration.line,
            subject: start,
            severity: "inconclusive",
            message: `Cannot decide whether '${start}' depends on itself: ${open}.`,
          })
        }
      }
    }
    for (const { entry } of cyclic) if (!out.findings.some(({ file }) => file === entry.declaration.file)) out.pass(entry.declaration.file)
  }
  return out
}
