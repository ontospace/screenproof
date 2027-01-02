// css/undefined-animation, css/unused-keyframes and css/infinite-animation-motion.
import type { CssCondition, CssProject, StyleEntry } from "../../extract/css-rules/model"
import { animationSlot, type AnimationValues } from "../../extract/css/animation-values"
import type { Declaration } from "../../lang/css/model"
import { lowerAnimationName, type AnimationNames } from "./animation-names"
import { SheetIndex, winners, type Winner } from "./cascade"
import { findUndefined, outsideDefinition } from "./definitions"
import { both, either, Environment, mediaFeature } from "./environment"
import { substitute, type Substitution } from "./substitute"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "./solver"

const animationProperties = new Set(["animation", "animation-name"])

const keyframeConditions = (project: CssProject): ReadonlyMap<string, readonly (readonly CssCondition[])[]> =>
  new Map(
    [
      ...Map.groupBy(
        project.sheets.flatMap((sheet) => sheet.keyframes),
        ({ name }) => name
      ),
    ].map(([name, rules]) => [name, rules.map(({ conditions }) => conditions)])
  )

/** The names of a declaration after each possible substitution of its variables. */
const resolvedNames = async (project: CssProject, index: SheetIndex, { selector, conditions, declaration }: StyleEntry, solve: CssSolver | undefined): Promise<AnimationNames> => {
  const environment = new Environment()
  const { cases, open } = substitute(project, index, selector, environment, declaration.value)
  if (open.length > 0) {
    const reached = await decide(solve, environment, [environment.applies(conditions), either(open.map(({ when }) => when))])
    if (reached.status !== "unsat") return { kind: "unknown", reason: reached.status === "sat" ? open[0]!.reason : reached.reason }
  }
  const read = cases.map(({ value }) => lowerAnimationName({ ...declaration, value }))
  const gap = read.find((item) => item.kind === "unknown")
  if (gap !== undefined) return gap
  return { kind: "names", values: [...new Set(read.flatMap((item) => (item.kind === "names" ? item.values : [])))] }
}

export const checkUndefinedAnimations = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const defined = keyframeConditions(project)
  const used = new Set<string>()
  let unread: string | undefined
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    for (const [declaration, [entry]] of Map.groupBy(sheet.entries, (item) => item.declaration)) {
      if (!animationProperties.has(declaration.property)) continue
      const { rule, conditions } = entry!
      const { file, line } = declaration
      const names = await resolvedNames(project, index, entry!, solve)
      if (names.kind === "unknown") {
        // A name beside an unknown duration is still a use.
        for (const token of declaration.value) if (token.kind === "ident" || token.kind === "string") used.add(token.value)
        unread ??= `${file}:${line}`
        out.report({ file, line, subject: declaration.property, severity: "inconclusive", message: `Cannot read the animation names: ${names.reason}.` })
        continue
      }
      for (const name of names.values) {
        used.add(name)
        const decision = await findUndefined(conditions, defined.get(name) ?? [], [], solve)
        if (decision.status === "unsat") {
          out.pass(file)
          continue
        }
        const open = decision.status === "unknown" ? decision.reason : outsideDefinition(project, name)
        if (decision.status === "unknown" || open !== undefined)
          out.report({ file, line, subject: name, severity: "inconclusive", message: `Cannot decide whether the animation '${name}' has keyframes: ${open}.` })
        else
          out.report({
            file,
            line,
            subject: name,
            severity: "error",
            message: `The animation '${name}' has no @keyframes${defined.has(name) ? ` when ${decision.witness}` : " in the project"}, so it does not run.`,
            witness: JSON.stringify({ animation: name, element: rule.selector[0]?.text, environment: decision.witness }),
          })
      }
    }
  }
  for (const { name, file, line } of project.sheets.flatMap((sheet) => sheet.keyframes)) {
    if (used.has(name)) continue
    const open = unread === undefined ? outsideDefinition(project, name) : `${unread} can name it`
    // A library and a name in another file are the usual reasons. They are not a defect of the stylesheet.
    if (open !== undefined) out.report({ file, line, subject: name, severity: "inconclusive", message: `Cannot decide whether @keyframes '${name}' is used: ${open}.` })
    else
      out.report({
        file,
        line,
        subject: name,
        severity: "warning",
        message: `No declaration uses @keyframes '${name}'.`,
        witness: JSON.stringify({ keyframes: name, used: [...used].sort() }),
      })
  }
  return out
}

type Slot = "name" | "duration" | "iteration" | "play" | "timeline"
const longhands: Readonly<Record<Slot, string>> = {
  name: "animation-name",
  duration: "animation-duration",
  iteration: "animation-iteration-count",
  play: "animation-play-state",
  timeline: "animation-timeline",
}

interface SlotCase {
  readonly when: string
  readonly values: readonly AnimationValues[Slot][]
}

const reduced = mediaFeature("prefers-reduced-motion", "reduce")

/** Read one animation list for each possible winner. The result names the first value without a model. */
const slotCases = (
  slot: Slot,
  list: readonly Winner[],
  expand: (value: Declaration["value"]) => Substitution
): { readonly cases: readonly SlotCase[]; readonly open: readonly { readonly when: string; readonly reason: string }[]; readonly unset: string } => {
  const cases: SlotCase[] = []
  const initial: string[] = []
  const open: { readonly when: string; readonly reason: string }[] = []
  for (const { entry, when } of list) {
    const expanded = expand(entry.declaration.value)
    for (const item of expanded.open) open.push({ when: both([when, item.when]), reason: item.reason })
    for (const item of expanded.cases) {
      const reading = animationSlot(slot, item.value, entry.declaration)
      const all = both([when, item.when])
      if (reading.kind === "value") cases.push({ when: all, values: reading.value })
      else if (reading.kind === "unknown") open.push({ when: all, reason: reading.reason })
      else initial.push(all)
    }
  }
  return { cases, open, unset: either([...initial, both(list.map(({ when }) => `(not ${when})`))]) }
}

/** The declarations that can start an endless animation. */
const mayBeInfinite = (entry: StyleEntry): boolean => {
  const { property } = entry.declaration
  if (property !== "animation" && property !== "animation-iteration-count") return false
  const reading = animationSlot("iteration", entry.declaration.value, entry.declaration)
  return reading.kind === "unknown" || (reading.kind === "value" && reading.value.includes("infinite"))
}

export const checkInfiniteAnimations = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const defined = new Set(project.sheets.flatMap((sheet) => sheet.keyframes).map(({ name }) => name))
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    const seen = new Set<string>()
    for (const source of sheet.entries.filter(mayBeInfinite)) {
      const { declaration, selector } = source
      const key = `${declaration.order}:${selector.text}`
      if (seen.has(key)) continue
      seen.add(key)
      const environment = new Environment()
      const cascade = Object.fromEntries((Object.keys(longhands) as Slot[]).map((slot) => [slot, winners(index, longhands[slot], selector, environment)])) as Record<
        Slot,
        readonly Winner[]
      >
      const here = cascade.iteration.find(({ entry }) => entry.declaration === declaration)
      if (here === undefined) continue
      const expand = (value: Declaration["value"]): Substitution => substitute(project, index, selector, environment, value)
      const slots = Object.fromEntries((Object.keys(longhands) as Slot[]).map((slot) => [slot, slotCases(slot, cascade[slot], expand)])) as Record<
        Slot,
        ReturnType<typeof slotCases>
      >
      const base = [environment.condition(reduced).yes, here.when]
      const site = { file: declaration.file, line: declaration.line, subject: selector.text }
      // An animation runs for the name at position i with the repeated values of the other lists.
      const running = slots.name.cases.flatMap(({ when, values }) =>
        values.flatMap((name, position) => {
          if (typeof name !== "string") return []
          const at = (slot: Slot, accepts: (value: AnimationValues[Slot]) => boolean, initial: boolean): string =>
            either([...slots[slot].cases.filter((item) => accepts(item.values[position % item.values.length]!)).map((item) => item.when), ...(initial ? [slots[slot].unset] : [])])
          const term = both([
            when,
            at("iteration", (value) => value === "infinite", false),
            at("duration", (value) => typeof value === "number" && value > 0, false),
            at("play", (value) => value !== "paused", true),
            at("timeline", (value) => value !== "none", true),
          ])
          return [{ name, term }]
        })
      )
      const found = running.filter(({ name }) => defined.has(name))
      const decision = await decide(solve, environment, [...base, either(found.map(({ term }) => term))])
      const unsupported = unsupportedText(environment)
      if (decision.status === "sat" && unsupported === undefined) {
        let name = found[0]!.name
        for (const item of found) if (found.length > 1 && (await decide(solve, environment, [...base, item.term])).status === "sat") name = item.name
        out.report({
          ...site,
          severity: "error",
          message: `The endless animation '${name}' on '${selector.text}' still runs when the user asks for reduced motion.`,
          witness: JSON.stringify({ element: selector.text, animation: name, environment: decision.witness }),
        })
        continue
      }
      const gaps = Object.values(slots).flatMap(({ open }) => open)
      const absent = running.filter(({ name }) => !defined.has(name))
      const rest = await decide(solve, environment, [...base, either([...gaps.map(({ when }) => when), ...absent.map(({ term }) => term)])])
      const reason =
        decision.status === "unknown"
          ? decision.reason
          : decision.status === "sat"
            ? `it depends on ${unsupported}`
            : rest.status === "sat"
              ? (gaps[0]?.reason ?? `@keyframes '${absent[0]?.name}' is not in the project`)
              : rest.status === "unknown"
                ? rest.reason
                : undefined
      if (reason === undefined) out.pass(declaration.file)
      else out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether an endless animation on '${selector.text}' stops for reduced motion: ${reason}.` })
    }
  }
  return out
}
