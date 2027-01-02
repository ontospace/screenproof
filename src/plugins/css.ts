// The `css/*` pack: stylesheet rules decided over the typed CSS model.
import { checkInfiniteAnimations, checkUndefinedAnimations } from "../check/css/animations"
import { checkBreakpoints } from "../check/css/breakpoints"
import { checkFocusIndicator } from "../check/css/focus-indicator"
import { checkFonts } from "../check/css/fonts"
import { checkImpossibleSelectors } from "../check/css/impossible-selector"
import { checkIneffective } from "../check/css/ineffective"
import { checkLayerOrder } from "../check/css/layer-order"
import { checkOverridden } from "../check/css/overridden"
import { checkPropertySyntax } from "../check/css/property-syntax"
import { checkSchemeContrast } from "../check/css/scheme-contrast"
import type { CssSolver, CssVerdicts } from "../check/css/solver"
import { checkUnsatisfiable } from "../check/css/unsatisfiable"
import { checkUndefinedVariables, checkVariableCycles } from "../check/css/variables"
import { isStyledComponent, isStylePath } from "../extract/css/paths"
import { readProjectStyles, sassLoadPaths, type ProjectStyles } from "../extract/css/project-styles"
import { buildCssProject, type CssProject } from "../extract/css-rules/model"
import { defineCompilerPlugin, type AnalysisInput, type AnalysisReport, type AnalysisRule } from "../kernel/analysis"
import type { CompiledSource } from "../lang/scss/origin"
import { readSvelteSfc } from "../lang/svelte/parse"
import { parseVueSfc } from "../lang/vue/parse"
import type { ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"

type Check = (project: CssProject, solve?: CssSolver) => Promise<CssVerdicts> | CssVerdicts

interface CssRuleDefinition {
  readonly id: string
  readonly title: string
  readonly level: ProofLevel
  readonly severity?: "warn" | "error"
  readonly preset?: AnalysisRule["preset"]
  readonly needs: AnalysisRule["needs"]
  readonly boundary: string
  readonly property: string
  readonly check: Check
}

const definitions: readonly CssRuleDefinition[] = [
  {
    id: "css/unsatisfiable-condition",
    title: "Media, container and supports conditions that no environment satisfies",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Media and container features over real viewport sizes, any font size and any device. Feature queries are independent of each other.",
    property: "An environment satisfies each nested at-rule condition",
    check: checkUnsatisfiable,
  },
  {
    id: "css/overridden-declaration",
    title: "Declarations that lose the cascade in every environment",
    severity: "warn",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "The author cascade of one entry stylesheet with its imports, in a browser that supports each value the CSS grammar accepts.",
    property: "Each declaration wins on an element in some environment",
    check: checkOverridden,
  },
  {
    id: "css/undefined-variable",
    title: "Variables without a fallback that no definition in scope sets",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Custom properties that the project stylesheets define. A name that code builds at run time is outside the model.",
    property: "A definition is in scope for each var() without a fallback",
    check: checkUndefinedVariables,
  },
  {
    id: "css/variable-cycle",
    title: "Custom properties that depend on themselves",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Declarations of one entry stylesheet that apply to the same element.",
    property: "The custom properties of each element have no dependency cycle",
    check: checkVariableCycles,
  },
  {
    id: "css/undefined-animation",
    title: "Animations without keyframes, and keyframes without a use",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Keyframes and animation names of the project stylesheets.",
    property: "Keyframes exist in each environment that starts the animation",
    check: checkUndefinedAnimations,
  },
  {
    id: "css/infinite-animation-motion",
    title: "Endless animations that run under prefers-reduced-motion",
    preset: "a11yStrict",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Elements that match only the named selector. Styles that other selectors or scripts add are outside the model.",
    property: "Each endless animation stops when the user asks for reduced motion",
    check: checkInfiniteAnimations,
  },
  {
    id: "css/focus-indicator",
    title: "Focus styles that remove the indicator or make it too small",
    preset: "a11yStrict",
    level: "smt-proved",
    needs: ["smt"],
    boundary:
      "Elements with keyboard focus that match only the named selector. The contrast of an outline needs the paint behind it, so WCAG 2.4.13 contrast is outside this claim.",
    property: "Each focus style keeps an outline of at least 2px or sets another indicator",
    check: checkFocusIndicator,
  },
  {
    id: "css/breakpoint-gap",
    title: "Gaps and overlaps of at most one pixel between width breakpoints",
    severity: "warn",
    level: "interval-proved",
    needs: ["interval"],
    boundary: "Width ranges of rules with the same selector, property and remaining conditions. Gaps up to 0.02px are accepted as spacing for browsers that round.",
    property: "Adjacent width ranges meet without a gap or an overlap",
    check: checkBreakpoints,
  },
  {
    id: "css/impossible-selector",
    title: "Selectors that match no element",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Names, attribute values, sibling positions and states of each element in the selector. Relations between two elements are limited to root and sibling order.",
    property: "The constraints of each selector have a common element",
    check: checkImpossibleSelectors,
  },
  {
    id: "css/property-syntax",
    title: "Custom property values that do not match their @property syntax",
    level: "static-ir-proved",
    needs: ["dfa"],
    boundary: "Values in the stylesheets, matched by the CSS value grammar. Values that scripts set are outside the model.",
    property: "Each value of a registered property matches its syntax",
    check: checkPropertySyntax,
  },
  {
    id: "css/layer-order",
    title: "Important declarations that invert the layer order",
    severity: "warn",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Layers of one entry stylesheet with its imports.",
    property: "No important declaration in an earlier layer wins over one in a later layer",
    check: checkLayerOrder,
  },
  {
    id: "css/ineffective-property",
    title: "Properties without an effect under the display or position of the element",
    severity: "warn",
    level: "smt-proved",
    needs: ["smt"],
    boundary:
      "Elements that match only the named selector, when a stylesheet sets the controlling property. Modes that depend on the parent or the element type are outside the table.",
    property: "Each listed property has an effect in some environment",
    check: checkIneffective,
  },
  {
    id: "css/scheme-contrast",
    title: "Text contrast that fails only in the dark scheme or with kept author colors in forced-colors mode",
    preset: "a11yStrict",
    level: "smt-proved",
    needs: ["smt", "interval"],
    boundary: "Elements that match only the named selector and have a text color and an opaque background. A pair that the light scheme also shows belongs to a11y/contrast.",
    property: "Each color pair of the dark scheme and of kept author colors has sufficient contrast",
    check: checkSchemeContrast,
  },
  {
    id: "css/undefined-font",
    title: "Font families without a source, and web fonts that can move the text",
    severity: "warn",
    level: "smt-proved",
    needs: ["smt"],
    boundary: "Families that @font-face defines, generic families and a list of common system families. Fonts that a user installs are outside the model.",
    property: "Each font family has a source, and no used web font replaces visible text",
    check: checkFonts,
  },
]

const hasStyles = (path: string): boolean => isStylePath(path) || isStyledComponent(path)

/** The text of a file without its style blocks, which the stylesheet model already holds. */
const withoutStyles = async (path: string, text: string, root: string): Promise<string> => {
  if (!isStyledComponent(path)) return text
  const { sfc } = path.toLowerCase().endsWith(".vue") ? parseVueSfc(text, path, root) : await readSvelteSfc(text, path, root)
  return (sfc?.styles ?? []).reduce((rest, block) => rest.replace(block.content, () => ""), text)
}

const readProject = async (input: AnalysisInput, rules: readonly string[]): Promise<{ readonly project: CssProject; readonly styles: ProjectStyles } | undefined> => {
  const paths = [...new Set([...(input.allProjectPaths ?? []), ...input.project.files])]
  if (!paths.some(hasStyles)) return undefined
  const styles = await readProjectStyles(input.project, paths, {
    components: true,
    sassLoadPaths: sassLoadPaths(input.options, rules),
    ...(input.signal === undefined ? {} : { signal: input.signal }),
  })
  const sources = [...styles.files, ...styles.components.flatMap(({ sheets }) => sheets)]
  const unused = new Set(styles.unusedPartials)
  const others = await Promise.all(
    paths
      .filter((path) => !isStylePath(path) || unused.has(path))
      .map(async (path) => {
        const text = input.project.readFile(path)
        return text === undefined ? [] : [{ path, text: await withoutStyles(path, text, input.project.rootDir) }]
      })
  )
  const closed = input.capHit === undefined && input.project.mode !== "library" && styles.unavailable.length === 0
  return { project: buildCssProject({ sources, closed, others: others.flat() }), styles }
}

const run = async (input: AnalysisInput, solver: CssSolver | undefined): Promise<AnalysisReport> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const selected = definitions.filter(({ id }) => input.enabledRuleIds.has(id))
  if (selected.length === 0) return { findings, proved, trustBoundary, coveredRuleIds }
  const loaded = await readProject(
    input,
    selected.map(({ id }) => id)
  )
  const project = loaded?.project
  trustBoundary.push(...(loaded?.styles.trustBoundary ?? []))
  const unread = [
    ...(loaded?.styles.unavailable ?? []).map((file) => ({ file, message: "The stylesheet is unavailable." })),
    ...(loaded?.styles.unusedPartials ?? []).map((file) => ({ file, message: "No stylesheet entry loads this Sass partial, so its rules were not checked." })),
  ]
  const issues = Map.groupBy(project?.sheets.flatMap((sheet) => sheet.issues) ?? [], ({ file }) => file)
  // In plain CSS, two equal findings on one line are two declarations of a minified file.
  const plain = new Set(loaded?.styles.files.filter((sheet: CompiledSource) => sheet.origin === undefined).map(({ filePath }) => filePath))
  const included = (file: string): boolean => input.onlyFiles === undefined || input.onlyFiles.has(file)
  for (const rule of project === undefined ? [] : selected) {
    coveredRuleIds.add(rule.id)
    if (input.signal?.aborted) {
      findings.push({ code: rule.id, location: input.project.rootDir, severity: "inconclusive", level: "unverified", message: "The analysis was cancelled." })
      continue
    }
    const { findings: found, passed } = await rule.check(project!, rule.needs.includes("smt") && input.skipSmt !== true ? solver : undefined)
    const open = new Set<string>()
    for (const { file, message } of unread) if (included(file)) findings.push({ code: rule.id, location: `${file}:1`, severity: "inconclusive", level: "unverified", message })
    // One authored line in a mixin or a loop can produce the same finding many times.
    const seen = new Set<string>()
    for (const { file, line, subject, severity, message, witness } of found) {
      open.add(file)
      const key = `${file}:${line}:${message}`
      if (!included(file) || (seen.has(key) && !plain.has(file))) continue
      seen.add(key)
      findings.push({
        code: rule.id,
        location: `${file}:${line}`,
        severity,
        level: severity === "inconclusive" ? "unverified" : rule.level,
        message,
        meta: { subject },
        ...(witness === undefined ? {} : { counterexample: witness }),
      })
    }
    for (const [file, all] of issues) {
      open.add(file)
      // The rule already explains these lines.
      const rest = all.filter((issue) => !found.some((finding) => finding.file === file && finding.line === issue.line))
      if (rest.length === 0 || !included(file)) continue
      const more =
        rest.length === 1
          ? ""
          : ` ${rest.length - 1} more constructs on lines ${rest
              .slice(1, 9)
              .map(({ line }) => line)
              .join(", ")} are also outside the model.`
      findings.push({ code: rule.id, location: `${file}:${rest[0]!.line}`, severity: "inconclusive", level: "unverified", message: `${rest[0]!.message}${more}` })
    }
    for (const [file, count] of passed)
      if (!open.has(file) && included(file))
        proved.push({ ruleId: rule.id, file, subject: `${rule.id} ${file}`, property: rule.property, level: rule.level, detail: `${count} checked. ${rule.boundary}` })
    trustBoundary.push({ surface: rule.id, reason: rule.boundary, mitigation: "Check the rendered page for styles that scripts, inline styles or other stylesheets set." })
  }
  return { findings, proved, trustBoundary, coveredRuleIds }
}

/** Many declarations share their conditions, so each query runs once for each analysis. */
const remembered = (solve: CssSolver): CssSolver => {
  const results = new Map<string, ReturnType<CssSolver>>()
  return async (script) => {
    const result = results.get(script) ?? solve(script)
    results.set(script, result)
    return await result
  }
}

/** Build the pack with a Z3 runner. Without one, the rules that need it are inconclusive. */
export const makeCssPlugin = (solve?: typeof import("../verify/smt").runZ3Smt2) =>
  defineCompilerPlugin({
    name: "@ontoapp/screenproof/css",
    version: "1.0.0",
    phase: "source",
    rules: definitions.map(({ id, title, preset = "strict", severity = "error", level, needs, boundary }) => ({
      id,
      title,
      // The recommended preset holds every correctness rule. These rules are opt-in, so they are policies.
      category: "policy" as const,
      preset,
      defaultSeverity: severity,
      proofLevel: level,
      trustBoundary: boundary,
      needs,
      pack: "css",
      optionsSchema: { type: "object" as const, properties: { sassLoadPaths: { type: "array" as const } }, additionalProperties: false },
      appliesTo: (project) => project.files.some(hasStyles),
    })),
    run: async (input) =>
      run(
        input,
        solve === undefined
          ? undefined
          : remembered(async (script) =>
              solve(script, {
                logic: "QF_LIRA",
                ruleId: "css",
                ...(input.timeoutMs === undefined ? {} : { timeoutMs: input.timeoutMs }),
                ...(input.cache === undefined ? {} : { cache: input.cache }),
                ...(input.signal === undefined ? {} : { signal: input.signal }),
              })
            )
      ),
  })

/** The portable pack. A host injects its solver with `makeCssPlugin`. */
export const cssPlugin = makeCssPlugin()
