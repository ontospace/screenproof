// css/undefined-font: a font family without a source, and a web font whose arrival can move the text.
import type { CssProject } from "../../extract/css-rules/model"
import { typedValue } from "../../lang/css/declaration"
import { cssText, type CssToken } from "../../lang/css/tokens"
import { isOrdinary, isValidDeclaration, SheetIndex, wideKeyword } from "./cascade"
import { findUndefined, outsideDefinition } from "./definitions"
import { either, Environment } from "./environment"
import { decide, Verdicts, type CssSolver, type CssVerdicts } from "./solver"
import { substitute } from "./substitute"

/** CSS Fonts 4 generic families, and the families that Windows, macOS, iOS, Android and common Linux systems install. */
const installed = new Set(
  [
    "serif",
    "sans-serif",
    "monospace",
    "cursive",
    "fantasy",
    "system-ui",
    "ui-serif",
    "ui-sans-serif",
    "ui-monospace",
    "ui-rounded",
    "math",
    "emoji",
    "fangsong",
    "-apple-system",
    "BlinkMacSystemFont",
    "Arial",
    "Arial Black",
    "Arial Narrow",
    "Helvetica",
    "Helvetica Neue",
    "Times",
    "Times New Roman",
    "Courier",
    "Courier New",
    "Georgia",
    "Verdana",
    "Tahoma",
    "Trebuchet MS",
    "Impact",
    "Comic Sans MS",
    "Palatino",
    "Palatino Linotype",
    "Book Antiqua",
    "Garamond",
    "Baskerville",
    "Didot",
    "Futura",
    "Gill Sans",
    "Optima",
    "Avenir",
    "Avenir Next",
    "Cambria",
    "Calibri",
    "Candara",
    "Consolas",
    "Constantia",
    "Corbel",
    "Franklin Gothic Medium",
    "Lucida Console",
    "Lucida Grande",
    "Lucida Sans",
    "Lucida Sans Unicode",
    "Menlo",
    "Monaco",
    "SF Mono",
    "SF Pro",
    "SF Pro Text",
    "SF Pro Display",
    "SFMono-Regular",
    "New York",
    "Segoe UI",
    "Segoe UI Emoji",
    "Segoe UI Symbol",
    "Segoe UI Variable",
    "Cascadia Code",
    "Cascadia Mono",
    "Roboto",
    "Roboto Mono",
    "Noto Sans",
    "Noto Serif",
    "Noto Color Emoji",
    "Noto Emoji",
    "Droid Sans",
    "Droid Sans Mono",
    "Oxygen",
    "Ubuntu",
    "Ubuntu Mono",
    "Cantarell",
    "Fira Sans",
    "DejaVu Sans",
    "DejaVu Sans Mono",
    "DejaVu Serif",
    "Liberation Sans",
    "Liberation Mono",
    "Liberation Serif",
    "Apple Color Emoji",
    "Android Emoji",
    "EmojiSymbols",
    "PingFang SC",
    "PingFang TC",
    "Hiragino Sans",
    "Hiragino Sans GB",
    "Microsoft YaHei",
    "Meiryo",
    "Yu Gothic",
    "MS Gothic",
    "Malgun Gothic",
    "SimSun",
  ].map((name) => name.toLowerCase())
)

/** The families of one value, or undefined when the parser does not type it. */
const familiesOf = (property: string, value: readonly CssToken[]): readonly string[] | undefined =>
  property === "font" ? typedValue("font", cssText(value))?.family : typedValue("font-family", cssText(value))

const familyName = (value: readonly CssToken[]): string =>
  value.length === 1
    ? value[0]!.value
    : value
        .filter(({ kind }) => kind !== "space")
        .map((token) => token.value)
        .join(" ")

export const checkFonts = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const faces = project.sheets
    .flatMap((sheet) => sheet.fonts)
    .flatMap((face) => {
      const name = face.declarations.findLast(({ property }) => property === "font-family")
      return name === undefined ? [] : [{ ...face, family: familyName(name.value) }]
    })
  const defined = Map.groupBy(faces, ({ family }) => family.toLowerCase())
  const used = new Set<string>()
  const reported = new Set<string>()
  for (const sheet of project.sheets) {
    const index = new SheetIndex(sheet)
    const seen = new Set<string>()
    for (const entry of sheet.entries) {
      const { declaration, selector, conditions } = entry
      const { property, value, file, line } = declaration
      if ((property !== "font-family" && property !== "font") || wideKeyword(value) !== undefined || !isOrdinary(entry) || !isValidDeclaration(property, value)) continue
      const environment = new Environment()
      const { cases, open } = substitute(project, index, selector, environment, value)
      const unknown = open.length === 0 ? undefined : await decide(solve, environment, [environment.applies(conditions), either(open.map(({ when }) => when))])
      const lists = cases.map((item) => familiesOf(property, item.value))
      const reason =
        (unknown === undefined || unknown.status === "unsat" ? undefined : unknown.status === "sat" ? open[0]!.reason : unknown.reason) ??
        (lists.includes(undefined) ? `'${cssText(value)}' needs computed values` : undefined)
      if (reason !== undefined && !seen.has(`${line}`)) {
        seen.add(`${line}`)
        out.report({ file, line, subject: property, severity: "inconclusive", message: `Cannot read every font family of '${selector.text}': ${reason}.` })
      }
      for (const list of lists) for (const family of list ?? []) used.add(family.toLowerCase())
      // A browser reads the list only up to the first family that it has.
      const leading = lists.flatMap((list = []) => {
        const end = list.findIndex((family) => installed.has(family.toLowerCase()))
        return end < 0 ? list : list.slice(0, end)
      })
      for (const family of new Set(leading)) {
        const key = family.toLowerCase()
        if (reported.has(key)) continue
        const decision = await findUndefined(
          conditions,
          (defined.get(key) ?? []).map((face) => face.conditions),
          [],
          solve
        )
        if (decision.status === "unsat") {
          out.pass(file)
          continue
        }
        reported.add(key)
        // A font service names a family with `+` in place of a space.
        const outside = decision.status === "unknown" ? decision.reason : (outsideDefinition(project, family) ?? outsideDefinition(project, family.replaceAll(" ", "+")))
        if (decision.status === "unknown" || outside !== undefined)
          out.report({ file, line, subject: family, severity: "inconclusive", message: `Cannot decide whether the font family '${family}' is defined: ${outside}.` })
        else
          out.report({
            file,
            line,
            subject: family,
            severity: "warning",
            message: `No @font-face defines '${family}'${defined.has(key) ? ` when ${decision.witness}` : ""}, and it is not a generic or common system family.`,
            witness: JSON.stringify({ family, element: selector.text, environment: decision.witness }),
          })
      }
      if (reason === undefined && lists.every((list) => list!.every((family) => installed.has(family.toLowerCase())))) out.pass(file)
    }
  }
  for (const { family, file, line, declarations } of faces) {
    if (!used.has(family.toLowerCase())) continue
    const source = declarations.filter(({ property }) => property === "src").flatMap(({ value }) => value)
    const remote = source.some((token) => token.value.toLowerCase().startsWith("url"))
    const display = declarations.findLast(({ property }) => property === "font-display")?.value[0]?.value.toLowerCase() ?? "auto"
    // An optional font never replaces text that the page already shows.
    if (!remote || display === "optional") out.pass(file)
    else
      out.report({
        file,
        line,
        subject: family,
        severity: "inconclusive",
        message: `Cannot decide whether '${family}' moves the text when it loads with 'font-display: ${display}': the stylesheet has no metrics of the font files.`,
      })
  }
  return out
}
