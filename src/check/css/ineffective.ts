// css/ineffective-property: a declaration without an effect under the display, position or other mode that the cascade sets.
import type { CssProject, StyleEntry } from "../../extract/css-rules/model"
import { cssText, isIdent, type CssToken } from "../../lang/css/tokens"
import { isOrdinary, isValidDeclaration, SheetIndex, wideKeyword, winners } from "./cascade"
import { both, either, Environment } from "./environment"
import { covers } from "./selectors"
import { decide, Verdicts, type CssSolver, type CssVerdicts } from "./solver"

interface Mode {
  readonly properties: readonly string[]
  /** The property that selects the mode. */
  readonly control: string
  /** The values of the control under which the properties do nothing. */
  readonly inert: ReadonlySet<string>
  readonly reference: string
}

const notFlex = ["block", "inline", "inline-block", "flow-root", "grid", "inline-grid", "contents", "table", "list-item"]
const notGrid = ["block", "inline", "inline-block", "flow-root", "flex", "inline-flex", "contents", "table", "list-item"]
const boxes = ["margin", "padding", "border", "width", "height", "background", "background-color", "box-shadow", "outline", "overflow"]

/** Each row holds for every element, whatever its parent is. Rows that need the parent or the element type are absent. */
const modes: readonly Mode[] = [
  { properties: ["top", "right", "bottom", "left", "inset"], control: "position", inert: new Set(["static"]), reference: "CSS Positioned Layout 3, section 3.1" },
  { properties: ["float"], control: "position", inert: new Set(["absolute", "fixed"]), reference: "CSS 2.2, section 9.7" },
  { properties: ["flex-direction", "flex-wrap", "flex-flow"], control: "display", inert: new Set(notFlex), reference: "CSS Flexible Box 1, section 5" },
  {
    properties: ["grid-template-columns", "grid-template-rows", "grid-template-areas", "grid-template", "grid-auto-columns", "grid-auto-rows", "grid-auto-flow"],
    control: "display",
    inert: new Set(notGrid),
    reference: "CSS Grid Layout 2, section 7",
  },
  {
    properties: ["column-count", "column-width", "columns"],
    control: "display",
    inert: new Set(["flex", "inline-flex", "grid", "inline-grid"]),
    reference: "CSS Flexible Box 1, section 3",
  },
  { properties: boxes, control: "display", inert: new Set(["contents"]), reference: "CSS Display 3, section 2.5" },
  { properties: ["border-spacing"], control: "border-collapse", inert: new Set(["collapse"]), reference: "CSS 2.2, section 17.6" },
  {
    properties: ["table-layout", "border-collapse"],
    control: "display",
    inert: new Set(["block", "inline", "inline-block", "flex", "inline-flex", "grid", "inline-grid", "flow-root", "contents"]),
    reference: "CSS 2.2, section 17",
  },
]

const keyword = (value: readonly CssToken[]): string | undefined =>
  value.length === 1 && value[0]!.kind === "ident" && wideKeyword(value) === undefined ? value[0]!.value.toLowerCase() : undefined
const resets = new Set(["auto", "none", "normal", "0", "initial", "unset", "revert", "inherit"])
const isInert = (mode: Mode, entry: StyleEntry): boolean => {
  const word = keyword(entry.declaration.value)
  return word !== undefined && mode.inert.has(word)
}

export const checkIneffective = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    for (const [declaration, entries] of Map.groupBy(sheet.entries, (entry) => entry.declaration)) {
      const first = entries[0]!
      if (!isOrdinary(first) || !isValidDeclaration(declaration.property, declaration.value) || resets.has(cssText(declaration.value).toLowerCase())) continue
      for (const mode of modes) {
        if (!mode.properties.includes(declaration.property)) continue
        const controls = index.all(mode.control).filter((entry) => isValidDeclaration(entry.declaration.property, entry.declaration.value))
        let status: "inert" | "used" | "undetermined" = "inert"
        let reason: string | undefined
        let control: StyleEntry | undefined
        for (const { selector, conditions } of entries) {
          const environment = new Environment()
          const list = winners(index, mode.control, selector, environment)
          const inert = list.filter(({ entry }) => isInert(mode, entry))
          // Another state or class of the same element can change the mode.
          const refined = controls.some(
            (entry) => !isInert(mode, entry) && !covers(entry.selector.components, selector.components) && covers(selector.components, entry.selector.components)
          )
          if (inert.length === 0) {
            status = "undetermined"
            break
          }
          if (refined || list.some(({ entry }) => keyword(entry.declaration.value) === undefined)) {
            status = "used"
            const computed = list.find(({ entry }) => entry.declaration.value.some((token) => isIdent(token, "var")))
            if (computed !== undefined) reason = `'${mode.control}' has the computed value '${cssText(computed.entry.declaration.value)}'`
            if (refined || reason !== undefined) break
          }
          const decision = await decide(solve, environment, [environment.applies(conditions), `(not ${either(inert.map(({ when }) => when))})`])
          if (decision.status === "unknown") reason = decision.reason
          if (decision.status !== "unsat") {
            status = "used"
            break
          }
          const reachable = await decide(solve, environment, [both([environment.applies(conditions)])])
          if (reachable.status !== "sat") status = "undetermined"
          control ??= inert[0]!.entry
        }
        const site = { file: declaration.file, line: declaration.line, subject: first.selector.text }
        if (reason !== undefined)
          out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether '${declaration.property}' has an effect on '${first.selector.text}': ${reason}.` })
        else if (status === "used") out.pass(declaration.file)
        else if (status === "inert" && control !== undefined) {
          const value = `${mode.control}: ${cssText(control.declaration.value)}`
          out.report({
            ...site,
            severity: "warning",
            message: `'${declaration.property}' has no effect on '${first.selector.text}', because ${control.declaration.file}:${control.declaration.line} sets '${value}' (${mode.reference}).`,
            witness: JSON.stringify({
              element: first.selector.text,
              property: declaration.property,
              because: value,
              at: `${control.declaration.file}:${control.declaration.line}`,
            }),
          })
        }
      }
    }
  }
  return out
}
