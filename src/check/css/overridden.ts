// css/overridden-declaration: a declaration that loses the cascade in every environment where its rule applies.
import type { CssProject, StyleEntry } from "../../extract/css-rules/model"
import { cssText, isSymbol, type CssToken } from "../../lang/css/tokens"
import { parseColor } from "../color/parse"
import { comparePriority, hasFixedLayerOrder, isOrdinary, isValidDeclaration, settersOf, SheetIndex, wideKeyword } from "./cascade"
import { Environment, negate } from "./environment"
import { decide, Verdicts, type CssSolver, type CssVerdicts } from "./solver"

/** The features that a browser must support to keep a value. Basic colors and plain numbers need none. */
const requirements = (tokens: readonly CssToken[]): ReadonlySet<string> => {
  const out = new Set<string>()
  if (tokens.length === 1 && tokens[0]!.kind === "ident" && parseColor(tokens[0]!.value).ok) return out
  tokens.forEach((token, index) => {
    if (token.kind === "ident") out.add(token.value.toLowerCase())
    else if (token.kind === "symbol" && isSymbol(tokens[index + 1], "(")) out.add(token.value)
  })
  out.delete("px")
  return out
}

/** `height: 100vh; height: 100dvh` in one block is a fallback for browsers that discard the second value. */
const isFallback = (loser: StyleEntry, winner: StyleEntry): boolean => {
  if (loser.rule !== winner.rule && !(loser.rule.file === winner.rule.file && loser.rule.line === winner.rule.line)) return false
  const known = requirements(loser.declaration.value)
  return [...requirements(winner.declaration.value)].some((feature) => !known.has(feature))
}

const place = ({ declaration }: StyleEntry): string => `${declaration.file}:${declaration.line}`

export const checkOverridden = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    // An earlier stylesheet can declare the same layer names in another order.
    const layersElsewhere = sheet.issues.length > 0 || [...project.layerFiles].some((file) => !sheet.files.includes(file))
    const byDeclaration = Map.groupBy(sheet.entries, (entry) => entry.declaration)
    for (const [declaration, entries] of byDeclaration) {
      const first = entries[0]!
      if (!isValidDeclaration(declaration.property, declaration.value)) continue
      if (!isOrdinary(first)) continue
      const rivals = entries.map((entry) =>
        index.matching(declaration.property, entry.selector).filter((rival) => rival.declaration !== declaration && comparePriority(rival, entry) > 0 && !isFallback(entry, rival))
      )
      // Without a rival on one of its selectors, the declaration wins there.
      if (rivals.some((list) => list.length === 0)) {
        out.pass(declaration.file)
        continue
      }
      const site = { file: declaration.file, line: declaration.line, subject: `${first.rule.selector.map(({ text }) => text).join(", ")} { ${declaration.property} }` }
      let open: string | undefined
      let lost = true
      for (const list of rivals) {
        const environment = new Environment()
        const decision = await decide(solve, environment, [environment.applies(first.conditions), ...list.map((rival) => negate(environment.applies(rival.conditions)))])
        if (decision.status === "unsat") continue
        lost = false
        if (decision.status === "unknown") open = decision.reason
        break
      }
      // A rule that never applies has its own finding.
      if (lost && first.conditions.length > 0) {
        const environment = new Environment()
        if ((await decide(solve, environment, [environment.applies(first.conditions)])).status === "unsat") continue
      }
      const winning = [...new Set(rivals.flat())]
      if (lost && winning.some((rival) => !hasFixedLayerOrder(rival, first)) && layersElsewhere) open = "another stylesheet or an unresolved import can set a different layer order"
      if (lost && settersOf(declaration.property).some((name) => index.all(name).some((entry) => wideKeyword(entry.declaration.value) === "revert-layer")))
        open = "a 'revert-layer' value can restore this declaration"
      if (open !== undefined) out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether '${declaration.property}' is always overridden: ${open}.` })
      else if (!lost) out.pass(declaration.file)
      else {
        const places = [...new Set(winning.map(place))]
        out.report({
          ...site,
          severity: "error",
          message: `'${declaration.property}: ${cssText(declaration.value)}' never has an effect. ${places.join(", ")} overrides it in every environment.`,
          witness: JSON.stringify({
            element: first.selector.text,
            winners: winning.map((rival) => ({ at: place(rival), selector: rival.selector.text, value: cssText(rival.declaration.value), important: rival.declaration.important })),
          }),
        })
      }
    }
  }
  return out
}
