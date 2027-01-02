// CSS only: in clamp(MIN, VALUE, MAX), MIN wins when it is larger than MAX. The author's maximum then has no effect.
// In your own package, import from "@ontoapp/screenproof/authoring".
import { definePlugin, defineRule, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken, type RuleDiagnostic } from "../../../src/authoring/index"

type Length = { kind: "const"; value: number } | { kind: "scale"; factor: number; expr: { kind: "var"; name: "vw" } }

/** Lower one bound to an affine expression over `vw`, which is one percent of the viewport width in pixels. */
const lowerLength = (tokens: readonly CssToken[]): Length | undefined => {
  const [amount, unit] = tokens
  if (tokens.length !== 2 || amount?.kind !== "number" || unit === undefined) return undefined
  const value = Number(amount.value)
  if (isIdent(unit, "px")) return { kind: "const", value }
  return isIdent(unit, "vw") ? { kind: "scale", factor: value, expr: { kind: "var", name: "vw" } } : undefined
}

const clampArguments = (value: readonly CssToken[]): readonly (readonly CssToken[])[][] =>
  value.flatMap((token, index) => {
    if (!isIdent(token, "clamp") || !isSymbol(value[index + 1], "(")) return []
    const body = value.slice(index + 2, matchingEnd(value, index + 1))
    return [splitCss(body, (item) => isSymbol(item, ",")).map(trimCss)]
  })

export default definePlugin({
  name: "css-clamp-bounds",
  version: "1.0.0",
  languages: ["css"],
  rules: [
    defineRule({
      id: "example/clamp-max-ignored",
      title: "The maximum of clamp() is not below its minimum.",
      category: "correctness",
      preset: "recommended",
      defaultSeverity: "error",
      proofLevel: "interval-proved",
      trustBoundary: "px and vw bounds in CSS files, for viewports from 320px to 2560px wide.",
      needs: ["interval"],
      run: async (ctx) => {
        const out: RuleDiagnostic[] = []
        for (const path of ctx.files()) {
          const source = await ctx.source(path)
          if (source.language !== "css") continue
          const { rules, keyframes } = source.stylesheet
          for (const { declarations } of [...rules, ...keyframes.flatMap(({ frames }) => frames)])
            for (const { file, line, property, value } of declarations) {
              // The model also has the rules of imported files. Each file reports its own declarations.
              if (file !== path) continue
              for (const [low, , high] of clampArguments(value)) {
                const location = `${file}:${line}`
                const min = lowerLength(low ?? [])
                const max = lowerLength(high ?? [])
                if (min === undefined || max === undefined) {
                  out.push({ ruleId: ctx.ruleId, severity: "inconclusive", location, message: `Cannot lower the bounds of clamp() in ${property}.`, proofLevel: "unverified" })
                  continue
                }
                const { result, receipt } = ctx.check.linear({
                  name: location,
                  logic: "QF_LRA",
                  variables: [{ name: "vw", min: 3.2, max: 25.6 }],
                  constraints: [],
                  property: { id: location, op: "<=", lhs: min, rhs: max },
                })
                if (result.status === "refuted")
                  out.push({
                    ruleId: ctx.ruleId,
                    severity: "error",
                    location,
                    message: `The minimum of clamp() in ${property} can be larger than its maximum, and then the maximum has no effect.`,
                    proofLevel: "interval-proved",
                    receipt,
                  })
              }
            }
        }
        return out
      },
    }),
  ],
})
