// css/layer-order: !important inverts the order of the cascade layers, so an earlier layer wins over a later one.
import type { CssProject, StyleEntry } from "../../extract/css-rules/model"
import { cssText } from "../../lang/css/tokens"
import { comparePriority, hasFixedLayerOrder, isOrdinary, sameLayer, SheetIndex } from "./cascade"
import { Environment } from "./environment"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "./solver"

const place = ({ declaration }: StyleEntry): string => `${declaration.file}:${declaration.line}`
const normal = (entry: StyleEntry): StyleEntry => ({ ...entry, declaration: { ...entry.declaration, important: false } })

export const checkLayerOrder = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    const outside =
      [...project.layerFiles].find((file) => !sheet.files.includes(file)) ?? (sheet.issues[0] === undefined ? undefined : `${sheet.issues[0].file}:${sheet.issues[0].line}`)
    const seen = new Set<string>()
    for (const entry of sheet.entries) {
      const { declaration, rule, selector } = entry
      if (!declaration.important || !isOrdinary(entry)) continue
      // The author puts `entry` in a stronger layer. Importance makes it lose to a weaker layer.
      const inverted = index
        .matching(declaration.property, selector)
        .filter(
          (rival) =>
            rival.declaration.important &&
            !sameLayer(rival, entry) &&
            comparePriority(rival, entry) > 0 &&
            comparePriority(normal(rival), normal(entry)) < 0 &&
            cssText(rival.declaration.value) !== cssText(declaration.value)
        )
      if (rule.layer.length > 0 && inverted.length === 0) out.pass(declaration.file)
      for (const rival of inverted) {
        const key = `${declaration.order}:${rival.declaration.order}`
        if (seen.has(key)) continue
        seen.add(key)
        const environment = new Environment()
        const decision = await decide(solve, environment, [environment.applies(entry.conditions), environment.applies(rival.conditions)])
        if (decision.status === "unsat") {
          out.pass(declaration.file)
          continue
        }
        const site = { file: declaration.file, line: declaration.line, subject: selector.text }
        const open =
          decision.status === "unknown"
            ? decision.reason
            : (unsupportedText(environment) ?? (outside === undefined || hasFixedLayerOrder(entry, rival) ? undefined : `${outside} can set a different layer order`))
        if (decision.status === "unknown" || open !== undefined)
          out.report({ ...site, severity: "inconclusive", message: `Cannot decide the layer order of '${declaration.property}' on '${selector.text}': ${open}.` })
        else
          out.report({
            ...site,
            severity: "warning",
            message: `'!important' inverts the layer order of '${declaration.property}' on '${selector.text}'. The earlier layer at ${place(rival)} wins over this ${rule.layer.length === 0 ? "unlayered rule" : "later layer"}.`,
            witness: JSON.stringify({ element: selector.text, wins: place(rival), loses: place(entry), environment: decision.witness }),
          })
      }
    }
  }
  return out
}
