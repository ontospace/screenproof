// The `css/*` markup and cross-language pack: stylesheet rules decided over markup, scripts, and the typed CSS model.
import {
  checkCustomPropertyMismatch,
  checkModuleMissingExport,
  checkTransitionListenerMismatch,
  checkUndefinedClass,
  checkUnusedSelector,
  type CrossLangOptions,
} from "../check/css-markup/cross-lang-rules"
import { checkContainerNoAncestor, checkOrientationLock, checkStickyClipped } from "../check/css-markup/markup-context"
import { checkTargetSize, checkTextSpacingClip } from "../check/css-markup/markup-geometry"
import { StyleWorld } from "../check/css-markup/style"
import type { CssSolver, CssVerdicts } from "../check/css/solver"
import { hasMarkup, readMarkup } from "../extract/css-markup"
import type { ScriptFacts } from "../extract/css-markup/script"
import { isStyledComponent, isStylePath } from "../extract/css/paths"
import { readProjectStyles, sassLoadPaths, type ProjectStyles } from "../extract/css/project-styles"
import { buildCssProject, combinedSheet, type CssSheet } from "../extract/css-rules/model"
import { defineCompilerPlugin, type AnalysisInput, type AnalysisReport, type AnalysisRule } from "../kernel/analysis"
import type { CssSource } from "../lang/css/model"
import { classCandidates, type CandidateFile } from "../lang/tailwind/candidates"
import { compileTailwindCandidates, hasTailwindPackage, tailwindDirective } from "../lang/tailwind/compile"
import type { ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"

type Check = (world: StyleWorld, facts: ScriptFacts, options: CrossLangOptions, solve?: CssSolver) => Promise<CssVerdicts> | CssVerdicts

interface CssMarkupRuleDefinition {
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

const definitions: readonly CssMarkupRuleDefinition[] = [
  {
    id: "css/target-size",
    title: "Interactive elements smaller than 24x24 CSS px (WCAG 2.5.8)",
    preset: "a11yStrict",
    level: "smt-proved",
    needs: ["smt"],
    boundary:
      "Interactive elements in HTML, JSX, Vue, and Svelte with CSS sizes lowered to linear terms over viewport and font sizes. Inline links and hidden controls are exempt.",
    property: "Each interactive control renders at least 24x24 CSS px",
    check: (world, _facts, _options, solve) => checkTargetSize(world, solve),
  },
  {
    id: "css/text-spacing-clip",
    title: "Text containers that clip under 200% resize or WCAG 1.4.12 text spacing",
    preset: "a11yStrict",
    level: "smt-proved",
    needs: ["smt"],
    boundary:
      "Text-bearing elements with overflow hidden/clip and fixed box sizes lowered to linear terms. Dynamic layout heights and percentages without bounds report inconclusive.",
    property: "Each clipping text container fits resized and respaced text",
    check: (world, _facts, _options, solve) => checkTextSpacingClip(world, solve),
  },
  {
    id: "css/orientation-lock",
    title: "Media queries that hide or rotate main content in only one orientation (WCAG 1.3.4)",
    preset: "a11yStrict",
    level: "smt-proved",
    needs: ["smt"],
    boundary:
      "Author @media rules evaluated over portrait and landscape environments with Z3. Root/main selectors and matching markup elements are checked for hiding or quarter-turn rotation.",
    property: "No orientation-restricted rule hides or rotates main content without an alternate view",
    check: (world, _facts, _options, solve) => checkOrientationLock(world, solve),
  },
  {
    id: "css/container-no-ancestor",
    title: "@container rules whose matched elements lack a matching container ancestor",
    level: "static-ir-proved",
    needs: ["ast"],
    boundary: "DOM ancestry chains through project components and slots. Elements with open ancestry report inconclusive instead of error or proof.",
    property: "Each matched element inside a size @container rule has a matching container ancestor",
    check: (world) => checkContainerNoAncestor(world),
  },
  {
    id: "css/sticky-clipped",
    title: "position: sticky elements inside an ancestor with overflow hidden, clip, scroll, or auto",
    severity: "warn",
    level: "static-ir-proved",
    needs: ["ast"],
    boundary:
      "DOM ancestry chains through project components and slots. hidden/clip report error; auto/scroll report warning for inner scroll-container capture. Open ancestry reports inconclusive.",
    property: "Each sticky element has no clipping or trapping overflow ancestor",
    check: (world) => checkStickyClipped(world),
  },
  {
    id: "css/undefined-class",
    title: "Classes used in markup that no loaded stylesheet defines",
    severity: "warn",
    level: "static-ir-proved",
    needs: ["ast"],
    boundary:
      "Classes extracted from HTML, JSX, Vue, and Svelte against loaded stylesheets. Dynamic class expressions, Tailwind projects, and incomplete/failed stylesheets report inconclusive.",
    property: "Each static class used in markup is defined in a loaded stylesheet",
    check: (world, facts, options) => checkUndefinedClass(world, facts, options),
  },
  {
    id: "css/unused-selector",
    title: "Stylesheet selectors that match no markup element and are not referenced by scripts",
    severity: "warn",
    level: "static-ir-proved",
    needs: ["ast"],
    boundary:
      "Three-valued selector matching over extracted markup chains plus script string/class references. Open markup, dynamic classes, and incomplete stylesheets report inconclusive.",
    property: "Each stylesheet selector matches at least one markup element or is named by script code",
    check: (world, facts, options) => checkUnusedSelector(world, facts, options),
  },
  {
    id: "css/module-missing-export",
    title: "CSS Module member accesses that are not exported by the compiled module",
    level: "static-ir-proved",
    needs: ["ast"],
    boundary: "Resolved CSS Module imports and member accesses checked against compiled module class selectors. Dynamic keys and failed/missing modules report inconclusive.",
    property: "Each static CSS Module access names an exported class",
    check: (world, facts) => checkModuleMissingExport(world, facts),
  },
  {
    id: "css/custom-property-mismatch",
    title: "JS/CSS custom property mismatches and @property syntax violations from scripts",
    severity: "warn",
    level: "static-ir-proved",
    needs: ["dfa"],
    boundary:
      "Static JS setProperty/getPropertyValue calls and style object custom properties against stylesheet definitions, reads, and @property grammars. Dynamic names or open stylesheets report inconclusive.",
    property: "Script custom property sets/reads match CSS definitions, uses, and @property syntaxes",
    check: (world, facts, options) => checkCustomPropertyMismatch(world, facts, options),
  },
  {
    id: "css/transition-listener-mismatch",
    title: "transitionend/animationend listeners filtering for properties or animations no CSS rule runs",
    level: "static-ir-proved",
    needs: ["ast"],
    boundary:
      "addEventListener callbacks comparing propertyName/animationName to finite literals against typed CSS transition/animation rules. Dynamic motion or filters report inconclusive.",
    property: "Each filtered transitionend/animationend name matches an active CSS transition or animation",
    check: (world, facts, options) => checkTransitionListenerMismatch(world, facts, options),
  },
]

const hasRelevantFile = (path: string): boolean => isStylePath(path) || isStyledComponent(path) || hasMarkup(path)
const TAILWIND_CANDIDATES_SHEET = "<tailwind-candidates>.css"
const TAILWIND_MARKUP_RE = /\.(?:html?|vue|svelte)$/i
const TAILWIND_CODE_RE = /\.[cm]?[jt]sx?$/i
const TAILWIND_EXPANDED_RULES = new Set(["css/undefined-class", "css/custom-property-mismatch"])

interface LoadedWorld {
  readonly world: StyleWorld
  readonly tailwindWorld?: StyleWorld
  readonly facts: ScriptFacts
  readonly styles: ProjectStyles
  readonly options: CrossLangOptions
  readonly extraTrustBoundary: readonly TrustBoundaryItem[]
}

const loadWorld = async (input: AnalysisInput, rules: readonly string[]): Promise<LoadedWorld | undefined> => {
  const paths = [...new Set([...(input.allProjectPaths ?? []), ...input.project.files])]
  if (!paths.some(hasRelevantFile)) return undefined
  const styles = await readProjectStyles(input.project, paths, {
    components: true,
    sassLoadPaths: sassLoadPaths(input.options, rules),
    ...(input.signal === undefined ? {} : { signal: input.signal }),
  })
  const sources = [...styles.files, ...styles.components.flatMap(({ sheets }) => sheets)]
  const scopes = new Map<string, string>()
  for (const component of styles.components) {
    if (!component.scoped) continue
    for (const sheet of component.sheets) {
      const entry =
        "origin" in sheet && typeof sheet.origin === "object" && sheet.origin !== null && "entry" in sheet.origin && typeof sheet.origin.entry === "string"
          ? sheet.origin.entry
          : sheet.filePath
      scopes.set(entry, component.file)
    }
  }
  const others = paths
    .filter((path) => !isStylePath(path))
    .flatMap((path) => {
      const text = input.project.readFile(path)
      return text === undefined ? [] : [{ path, text }]
    })
  const closed = input.capHit === undefined && input.project.mode !== "library" && styles.unavailable.length === 0
  const css = buildCssProject({ sources, closed, others })
  const sheetsByPath = new Map<string, CssSource>()
  for (const source of sources) sheetsByPath.set(source.filePath, source)
  const { markup, facts } = await readMarkup({
    rootDir: input.project.rootDir,
    paths,
    readFile: input.project.readFile,
    sheets: sheetsByPath,
  })
  const pageSheets = new Map<string, CssSheet>()
  for (const [pagePath, page] of markup.pages) {
    if (page.sheets.length > 0) pageSheets.set(pagePath, combinedSheet(page.sheets, sources, pagePath))
  }
  const hasFailedTailwindSheet = sources.some(
    (s) =>
      "origin" in s &&
      typeof s.origin === "object" &&
      s.origin !== null &&
      "failure" in s.origin &&
      s.origin.failure !== undefined &&
      tailwindDirective(input.project.readFile(s.filePath) ?? "") !== undefined
  )
  const tailwindCompiled = styles.trustBoundary.some((item) => item.surface === "tailwindcss") && !hasFailedTailwindSheet
  const tailwindFromStyles =
    tailwindCompiled ||
    paths.some((path) => {
      if (!isStylePath(path)) return false
      const text = input.project.readFile(path)
      return text !== undefined && tailwindDirective(text) !== undefined
    })
  const tailwindFromPkg = !tailwindFromStyles && hasTailwindPackage(input.project.readFile, paths)
  const tailwindActive = tailwindFromStyles || tailwindFromPkg
  const extraTrustBoundary: TrustBoundaryItem[] = []
  let tailwindWorld: StyleWorld | undefined
  let tailwindIncomplete = tailwindFromPkg
  if (tailwindActive && !tailwindCompiled) {
    const select = (pattern: RegExp): readonly CandidateFile[] =>
      paths
        .filter((path) => pattern.test(path))
        .flatMap((path) => {
          const source = input.project.readFile(path)
          return source === undefined ? [] : [{ path, source }]
        })
    const candidates = await classCandidates(select(TAILWIND_MARKUP_RE), select(TAILWIND_CODE_RE))
    const expansion = await compileTailwindCandidates(candidates, { root: input.project.rootDir, isIncomplete: true })
    if (expansion !== undefined) {
      const sheetInput: CssSource = { filePath: TAILWIND_CANDIDATES_SHEET, source: expansion.css }
      const expandedSheet = combinedSheet([sheetInput], [sheetInput], TAILWIND_CANDIDATES_SHEET)
      tailwindWorld = new StyleWorld({ ...css, sheets: [...css.sheets, expandedSheet] }, markup, facts.classes, scopes, pageSheets)
      if (!expansion.complete) tailwindIncomplete = true
      extraTrustBoundary.push({
        surface: "tailwindcss",
        reason: `tailwindcss ${expansion.version} expanded core utility and arbitrary-value candidates for css/undefined-class and css/custom-property-mismatch without running JS configuration or plugins.`,
        mitigation: "Custom @theme, @plugin, and v3 tailwind.config.* classes outside core Tailwind v4 remain inconclusive.",
      })
    } else {
      tailwindIncomplete = true
    }
  }
  const hasUnparsedStyles =
    tailwindIncomplete ||
    styles.unavailable.length > 0 ||
    styles.unusedPartials.length > 0 ||
    sources.some((s) => "origin" in s && typeof s.origin === "object" && s.origin !== null && "failure" in s.origin && s.origin.failure !== undefined) ||
    css.sheets.some((sheet) => sheet.issues.length > 0) ||
    [...pageSheets.values()].some((sheet) => sheet.issues.length > 0)
  return {
    world: new StyleWorld(css, markup, facts.classes, scopes, pageSheets),
    ...(tailwindWorld === undefined ? {} : { tailwindWorld }),
    facts,
    styles,
    options: { tailwindActive, hasUnparsedStyles },
    extraTrustBoundary,
  }
}

const run = async (input: AnalysisInput, solver: CssSolver | undefined): Promise<AnalysisReport> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const selected = definitions.filter(({ id }) => input.enabledRuleIds.has(id))
  if (selected.length === 0) return { findings, proved, trustBoundary, coveredRuleIds }
  const loaded = await loadWorld(
    input,
    selected.map(({ id }) => id)
  )
  if (loaded === undefined) return { findings, proved, trustBoundary, coveredRuleIds }
  trustBoundary.push(...loaded.styles.trustBoundary, ...loaded.extraTrustBoundary)
  const included = (file: string): boolean => input.onlyFiles === undefined || input.onlyFiles.has(file)
  const issues = loaded.world.all().flatMap((sheet) => sheet.issues)
  for (const rule of selected) {
    coveredRuleIds.add(rule.id)
    if (input.signal?.aborted) {
      findings.push({ code: rule.id, location: input.project.rootDir, severity: "inconclusive", level: "unverified", message: "The analysis was cancelled." })
      continue
    }
    const targetWorld = TAILWIND_EXPANDED_RULES.has(rule.id) ? (loaded.tailwindWorld ?? loaded.world) : loaded.world
    const { findings: found, passed } = await rule.check(targetWorld, loaded.facts, loaded.options, rule.needs.includes("smt") && input.skipSmt !== true ? solver : undefined)
    const open = new Set<string>()
    const seen = new Set<string>()
    for (const { file, line, subject, severity, message, witness } of found) {
      open.add(file)
      const key = `${file}:${line}:${message}`
      if (!included(file) || seen.has(key)) continue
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
    if (loaded.options.hasUnparsedStyles && found.every(({ severity }) => severity !== "inconclusive")) {
      const firstIssue = issues[0]
      if (firstIssue !== undefined && included(firstIssue.file)) {
        open.add(firstIssue.file)
        findings.push({
          code: rule.id,
          location: `${firstIssue.file}:${firstIssue.line}`,
          severity: "inconclusive",
          level: "unverified",
          message: firstIssue.message,
        })
      }
    }
    for (const [file, count] of passed)
      if (!open.has(file) && included(file))
        proved.push({ ruleId: rule.id, file, subject: `${rule.id} ${file}`, property: rule.property, level: rule.level, detail: `${count} checked. ${rule.boundary}` })
    trustBoundary.push({ surface: rule.id, reason: rule.boundary, mitigation: "Check the rendered page for styles, classes, or DOM created dynamically at runtime." })
  }
  return { findings, proved, trustBoundary, coveredRuleIds }
}

const remembered = (solve: CssSolver): CssSolver => {
  const results = new Map<string, ReturnType<CssSolver>>()
  return async (script) => {
    const result = results.get(script) ?? solve(script)
    results.set(script, result)
    return await result
  }
}

/** Build the markup & cross-language CSS rule pack with a Z3 runner. */
export const makeCssMarkupPlugin = (solve?: typeof import("../verify/smt").runZ3Smt2) =>
  defineCompilerPlugin({
    name: "@ontoapp/screenproof/css-markup",
    version: "1.0.0",
    phase: "source",
    rules: definitions.map(({ id, title, preset = "strict", severity = "error", level, needs, boundary }) => ({
      id,
      title,
      category: "policy" as const,
      preset,
      defaultSeverity: severity,
      proofLevel: level,
      trustBoundary: boundary,
      needs,
      pack: "css",
      optionsSchema: { type: "object" as const, properties: { sassLoadPaths: { type: "array" as const } }, additionalProperties: false },
      appliesTo: (project) => project.files.some(hasRelevantFile),
    })),
    run: async (input) =>
      run(
        input,
        solve === undefined
          ? undefined
          : remembered(async (script) =>
              solve(script, {
                logic: "QF_LIRA",
                ruleId: "css-markup",
                ...(input.timeoutMs === undefined ? {} : { timeoutMs: input.timeoutMs }),
                ...(input.cache === undefined ? {} : { cache: input.cache }),
                ...(input.signal === undefined ? {} : { signal: input.signal }),
              })
            )
      ),
  })

/** The portable pack. A host injects its solver with `makeCssMarkupPlugin`. */
export const cssMarkupPlugin = makeCssMarkupPlugin()
