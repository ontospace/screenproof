// Functions that CSS does not define. Sass copies an unknown function call into its output as text.
import { definitionSyntax, lexer, type DSNode } from "css-tree"
import type { CssSite, Declaration } from "../css/model"
import { parseStylesheets } from "../css/stylesheet"
import type { CssSource } from "../css/model"

interface Definition {
  readonly syntax?: DSNode | null
}

interface Definitions {
  readonly types: Readonly<Record<string, Definition>>
  readonly properties: Readonly<Record<string, Definition>>
  readonly atrules: Readonly<Record<string, { readonly descriptors?: Readonly<Record<string, Definition>> | null }>>
}

let known: ReadonlySet<string> | undefined

/** Function names in the value definitions of css-tree. */
const cssFunctions = (): ReadonlySet<string> => {
  if (known !== undefined) return known
  const names = new Set<string>()
  const { types, properties, atrules } = lexer as unknown as Definitions
  const descriptors = Object.values(atrules).flatMap((rule) => Object.values(rule.descriptors ?? {}))
  for (const { syntax } of [...Object.values(types), ...Object.values(properties), ...descriptors])
    if (syntax)
      definitionSyntax.walk(syntax, (node) => {
        if (node.type === "Function") names.add(node.name.toLowerCase())
      })
  known = names
  return names
}

/** The first function call that is neither CSS, vendor CSS nor an author-defined CSS function. */
export const unknownFunction = (sheet: CssSource): (CssSite & { readonly name: string }) | undefined => {
  const { rules, keyframes, fonts = [] } = parseStylesheets([sheet])
  const declarations: readonly Declaration[] = [...rules, ...keyframes.flatMap(({ frames }) => frames), ...fonts].flatMap((rule) => rule.declarations)
  for (const { value, file, line } of declarations)
    for (const [at, token] of value.entries()) {
      const next = value[at + 1]
      if (token.kind !== "ident" || next?.kind !== "symbol" || next.value !== "(" || next.gap === true) continue
      if (!token.value.startsWith("-") && !cssFunctions().has(token.value.toLowerCase())) return { file, line, name: token.value }
    }
  return undefined
}
