// P28 2-safety SSR === CSR HydrationProof with environment-indexed self-composition f(env, args), suppressHydrationWarning, and P3 HTML nesting.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"
import { lineOf, loadTypeScript, parseSourceFile, type TsModule } from "../ast-utils"
import type { VcCache } from "../cache"
import { runZ3Smt2 } from "../smt"

type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export type HydrationFindingCode =
  | "hydration-clock-mismatch"
  | "hydration-locale-timezone-mismatch"
  | "hydration-random-mismatch"
  | "hydration-env-branch"
  | "hydration-external-env-call"
  | "hydration-invalid-html-nesting"

export interface HydrationFinding {
  readonly code: HydrationFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly suppressed: boolean
  readonly counterexample?: string
}

export interface HydrationOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly pureHelpers?: readonly string[]
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  /** When false, skip flagging unknown imported calls as env-indexed (reduces false positives on whole-repo scans). */
  readonly flagUnknownExternalCalls?: boolean
  /** When false, skip SSR-drift checks (still runs P3 HTML nesting checks). Defaults to true for direct calls. */
  readonly checkSsrDrift?: boolean
  /** When true, skip SMT query emission/solving (`--profile fast`). */
  readonly skipSmt?: boolean
}

/** Return true if source contains SSR/RSC cues warranting SSR-vs-CSR drift verification. */
export const hasSsrCues = (source: string): boolean =>
  /["']use (?:client|server)["']/.test(source) ||
  /\b(?:hydrateRoot|renderToString|renderToPipeableStream|renderToReadableStream|getServerSideProps|getStaticProps)\b/.test(source) ||
  /(?:from|import\s*\()\s*["'](?:next\/|@remix-run\/|react-dom\/server|react-server-dom)/.test(source)

export interface HydrationReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly HydrationFinding[]
  readonly suppressedFindings: readonly HydrationFinding[]
  readonly smtQuery?: string
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const DEFAULT_HYDRATION_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Unknown external calls during render",
    reason: "External calls are modeled as environment-indexed uninterpreted functions f(env, args), never deterministic f(x).",
    mitigation: "Pass deterministic props from SSR loader or list verified pure functions in pureHelpers.",
  },
  {
    surface: "Browser HTML parser auto-correction",
    reason: "P3 nesting rules cover standard HTML5 content-model hazards (p/block, table/tr, nested interactive tags).",
    mitigation: "Run browser hydration parity check for full DOM engine validation.",
  },
]

const PURE_BUILTINS = new Set(
  "String Number Boolean Array.isArray Object.keys Object.values Object.entries JSON.stringify Math.min Math.max Math.abs Math.floor Math.ceil Math.round parseInt parseFloat encodeURIComponent".split(
    " "
  )
)

const BLOCK_INSIDE_P = new Set("div p ul ol table section article header footer main aside nav form h1 h2 h3 h4 h5 h6 pre blockquote".split(" "))
const INTERACTIVE_TAGS = new Set(["a", "button"])
const EFFECT_HOOKS = new Set(["useEffect", "useLayoutEffect", "React.useEffect", "React.useLayoutEffect"])
const ENV_ROOTS = new Set(["window", "document", "navigator", "localStorage", "sessionStorage"])
const IMPURE_CALL_RE =
  /^(?:Date\.now|performance\.now|Math\.random|crypto\.randomUUID|crypto\.getRandomValues)$|\.(?:toLocaleString|toLocaleDateString|toLocaleTimeString|getTimezoneOffset)$/

const isEffectCallNode = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => ts.isCallExpression(n) && EFFECT_HOOKS.has(n.expression.getText(sf))

const isEventJsxAttrNode = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => ts.isJsxAttribute(n) && /^on[A-Z]/.test(n.name.getText(sf))

const isHelperSkippedNode = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => isEffectCallNode(ts, sf, n) || isEventJsxAttrNode(ts, sf, n)

const isEnvGlobalNode = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean =>
  (ts.isTypeOfExpression(n) || ts.isPropertyAccessExpression(n)) && ENV_ROOTS.has(n.expression.getText(sf))

const isAsyncFnNode = (ts: TsModule, n: TsNode): boolean => ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)

const isFnDeclOrExpr = (ts: TsModule, n: TsNode): n is import("typescript").FunctionLikeDeclarationBase =>
  ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isMethodDeclaration(n)

const isHelperImpureExpr = (ts: TsModule, sf: TsSourceFile, n: TsNode): boolean => {
  if (ts.isCallExpression(n)) return IMPURE_CALL_RE.test(n.expression.getText(sf))
  if (ts.isNewExpression(n)) {
    const ctor = n.expression.getText(sf)
    if (ctor === "Date") return n.arguments === undefined || n.arguments.length === 0
    return /^(?:Intl\.DateTimeFormat|Intl\.NumberFormat)$/.test(ctor)
  }
  return isEnvGlobalNode(ts, sf, n)
}

const hasAttrNamed = (ts: TsModule, props: import("typescript").NodeArray<import("typescript").JsxAttributeLike>, name: string): boolean =>
  props.some((p) => ts.isJsxAttribute(p) && p.name.getText() === name)
const hasSuppressAttr = (ts: TsModule, node: TsNode): boolean => {
  for (let cur: TsNode | undefined = node; cur !== undefined; cur = cur.parent) {
    if (ts.isJsxElement(cur) && hasAttrNamed(ts, cur.openingElement.attributes.properties, "suppressHydrationWarning")) return true
    if (ts.isJsxSelfClosingElement(cur) && hasAttrNamed(ts, cur.attributes.properties, "suppressHydrationWarning")) return true
  }
  return false
}

interface EnvCallRecord {
  readonly fnSymbol: string
  readonly line: number
  readonly code: HydrationFindingCode
  readonly message: string
  readonly suppressed: boolean
}

/**
 * Emit a 2-safety SMT-LIB2 self-composition query over two environments `env_ssr` and `env_csr`.
 * Unknown external calls are strictly indexed by environment: `(f env args)` — NEVER `(f args)`.
 */
const buildSelfCompositionSmt = (calls: readonly EnvCallRecord[], hasEnvBranch: boolean): string => {
  const lines: string[] = [
    "(set-logic UFLIA)",
    "(declare-sort Env 0)",
    "(declare-const env_ssr Env)",
    "(declare-const env_csr Env)",
    "(assert (not (= env_ssr env_csr)))",
    "(declare-fun render_ssr () Int)",
    "(declare-fun render_csr () Int)",
  ]
  const declared = new Set<string>()
  const ssrTerms: string[] = []
  const csrTerms: string[] = []
  calls.forEach((c, idx) => {
    const sym = `ext_${c.fnSymbol.replaceAll(/[^A-Za-z0-9_]/g, "_")}_${idx}`
    if (!declared.has(sym)) {
      declared.add(sym)
      lines.push(`(declare-fun ${sym} (Env Int) Int)`)
    }
    ssrTerms.push(`(${sym} env_ssr ${idx})`)
    csrTerms.push(`(${sym} env_csr ${idx})`)
  })
  if (hasEnvBranch) {
    lines.push("(declare-fun is_browser (Env) Bool)")
    lines.push("(assert (not (is_browser env_ssr)))")
    lines.push("(assert (is_browser env_csr))")
    ssrTerms.push("(ite (is_browser env_ssr) 1 0)")
    csrTerms.push("(ite (is_browser env_csr) 1 0)")
  }
  const sumExpr = (terms: readonly string[]): string => {
    if (terms.length === 0) return "0"
    if (terms.length === 1) return terms[0]!
    return `(+ ${terms.join(" ")})`
  }
  lines.push(`(assert (= render_ssr ${sumExpr(ssrTerms)}))`)
  lines.push(`(assert (= render_csr ${sumExpr(csrTerms)}))`)
  lines.push("(assert (not (= render_ssr render_csr)))")
  lines.push("(check-sat)")
  lines.push("(get-model)")
  return `${lines.join("\n")}\n`
}

/**
 * Verify P28 2-safety SSR ≡ CSR hydration equivalence using environment-indexed
 * inter-procedural self-composition (`f(env, args)`), `suppressHydrationWarning`,
 * and P3 invalid HTML nesting checks.
 */
export const verifyHydration = async (source: string, opts: HydrationOptions = {}): Promise<HydrationReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return {
      ok: false,
      proofLevel: "static-ir-proved",
      findings: [{ code: "hydration-external-env-call", severity: "warning", line: 1, message: "TypeScript compiler package unavailable", suppressed: false }],
      suppressedFindings: [],
      receipts: [],
      trustBoundary: DEFAULT_HYDRATION_TRUST_BOUNDARY,
    }
  }
  const fileName = opts.fileName ?? "component.tsx"
  const sf = opts.sourceFile ?? parseSourceFile(ts, fileName, source)
  const pureSet = new Set<string>([...PURE_BUILTINS, ...(opts.pureHelpers ?? [])])
  const envCalls: EnvCallRecord[] = []
  const findings: HydrationFinding[] = []
  const suppressedFindings: HydrationFinding[] = []
  let hasEnvBranch = false

  const pushFinding = (f: HydrationFinding): void => {
    if (f.suppressed) suppressedFindings.push(f)
    else findings.push(f)
  }

  // Collect local pure helper names vs helper names that touch env during render (skipping effects and event handlers)
  const localHelpers = new Map<string, boolean>()
  const scanHelperBodies = (name: string, body: TsNode): void => {
    let impure = false
    const scan = (n: TsNode): void => {
      if (impure || isHelperSkippedNode(ts, sf, n)) return
      if (isHelperImpureExpr(ts, sf, n)) {
        impure = true
        return
      }
      ts.forEachChild(n, scan)
    }
    scan(body)
    localHelpers.set(name, impure)
  }
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) scanHelperBodies(stmt.name.text, stmt.body)
    else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) {
          scanHelperBodies(d.name.text, d.initializer.body)
        }
      }
    }
  }

  const isJsxNode = (n: TsNode): boolean => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
  const containsJsx = (root: TsNode): boolean => {
    let found = false
    const scan = (n: TsNode): void => {
      if (found) return
      if (isJsxNode(n)) {
        found = true
        return
      }
      ts.forEachChild(n, scan)
    }
    scan(root)
    return found
  }

  const isNonEmptyStr = (e: import("typescript").Expression | undefined): boolean =>
    e !== undefined && (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) && e.text.trim().length > 0
  const isExplicitLocaleArg = (arg: import("typescript").Expression | undefined): boolean =>
    isNonEmptyStr(arg) || (arg !== undefined && ts.isArrayLiteralExpression(arg) && arg.elements.length > 0 && arg.elements.every(isNonEmptyStr))
  const hasExplicitTimeZoneOption = (arg: import("typescript").Expression | undefined): boolean =>
    arg !== undefined &&
    ts.isObjectLiteralExpression(arg) &&
    arg.properties.some(
      (p) => ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) ? p.name.text : ts.isStringLiteral(p.name) ? p.name.text : "") === "timeZone" && isNonEmptyStr(p.initializer)
    )

  const fnNameOf = (n: import("typescript").FunctionLikeDeclarationBase): string => {
    if (ts.isFunctionDeclaration(n) && n.name) return n.name.text
    if (n.parent && ts.isVariableDeclaration(n.parent) && ts.isIdentifier(n.parent.name)) return n.parent.name.text
    return ""
  }
  const checkSsrDrift = opts.checkSsrDrift !== false
  const visit = (node: TsNode, jsxStack: readonly string[], inComponent = false, driftAllowed = true): void => {
    // Restrict SSR-drift strictly to synchronous React component/hook render bodies (exclude async callbacks & module top-level).
    if (isFnDeclOrExpr(ts, node) && node.body !== undefined) {
      if (isAsyncFnNode(ts, node)) {
        if (containsJsx(node.body)) visit(node.body, jsxStack, false, false)
        return
      }
      const fname = fnNameOf(node)
      const isRenderOrHook = containsJsx(node.body) || /^use[A-Z]/.test(fname)
      if (!inComponent && jsxStack.length === 0 && !isRenderOrHook) return
      visit(node.body, jsxStack, isRenderOrHook || inComponent, driftAllowed && !isAsyncFnNode(ts, node))
      return
    }
    // Skip JSX event handler attributes (on[A-Z]*); handlers run only on the client after hydration
    if (ts.isJsxAttribute(node) && /^on[A-Z]/.test(node.name.getText(sf))) return
    const activeDrift = checkSsrDrift && driftAllowed && (inComponent || jsxStack.length > 0)

    // P3 HTML nesting checks
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) {
      const openNode = ts.isJsxElement(node) ? node.openingElement : node
      const tag = openNode.tagName.getText(sf)
      const parent = jsxStack[jsxStack.length - 1]
      const line = lineOf(sf, openNode)
      if (parent === "p" && BLOCK_INSIDE_P.has(tag)) {
        pushFinding({
          code: "hydration-invalid-html-nesting",
          severity: "error",
          line,
          suppressed: false,
          message: `Invalid HTML nesting (P3): <${tag}> cannot be nested inside <p>; browser auto-closes <p> and breaks hydration.`,
          counterexample: `<p><${tag} /></p> parsed as <p></p><${tag} />`,
        })
      }
      if (parent === "table" && tag === "tr") {
        pushFinding({
          code: "hydration-invalid-html-nesting",
          severity: "error",
          line,
          suppressed: false,
          message: "Invalid HTML nesting (P3): <tr> directly inside <table> without <tbody> causes SSR/CSR tree mismatch.",
          counterexample: "<table><tr></tr></table> parsed as <table><tbody><tr></tr></tbody></table>",
        })
      }
      if (INTERACTIVE_TAGS.has(tag) && jsxStack.includes(tag)) {
        pushFinding({
          code: "hydration-invalid-html-nesting",
          severity: "error",
          line,
          suppressed: false,
          message: `Invalid HTML nesting (P3): nested <${tag}> inside <${tag}> is invalid HTML and diverges during hydration.`,
        })
      }
      if (tag === "li" && parent !== undefined && parent !== "ul" && parent !== "ol" && parent !== "menu") {
        pushFinding({
          code: "hydration-invalid-html-nesting",
          severity: "error",
          line,
          suppressed: false,
          message: `Invalid HTML nesting (P3): <li> must be wrapped in <ul>, <ol>, or <menu> (found <${parent}>).`,
        })
      }
      if (ts.isJsxElement(node)) {
        const nextStack = [...jsxStack, tag]
        for (const ch of node.children) visit(ch, nextStack, inComponent, driftAllowed)
        return
      }
      return
    }

    // `typeof window` / `typeof document` / `typeof navigator` branches
    if (activeDrift && ts.isTypeOfExpression(node)) {
      const target = node.expression.getText(sf)
      if (target === "window" || target === "document" || target === "navigator" || target === "localStorage") {
        hasEnvBranch = true
        const suppressed = hasSuppressAttr(ts, node)
        pushFinding({
          code: "hydration-env-branch",
          severity: "error",
          line: lineOf(sf, node),
          suppressed,
          message: `Environment branch "typeof ${target}" diverges between SSR and CSR render passes.`,
          counterexample: `env_ssr: typeof ${target} === "undefined" vs env_csr: "object"`,
        })
      }
    }

    // `new Date()`, `new Intl.DateTimeFormat(...)`, `new Intl.NumberFormat(...)`
    if (activeDrift && ts.isNewExpression(node)) {
      const ctor = node.expression.getText(sf)
      const suppressed = hasSuppressAttr(ts, node)
      if (ctor === "Date" && (node.arguments === undefined || node.arguments.length === 0)) {
        envCalls.push({
          fnSymbol: "Date_new",
          line: lineOf(sf, node),
          code: "hydration-clock-mismatch",
          message: "new Date() reads wall clock and diverges between SSR and CSR.",
          suppressed,
        })
      } else if (ctor === "Intl.DateTimeFormat") {
        if (!(isExplicitLocaleArg(node.arguments?.[0]) && hasExplicitTimeZoneOption(node.arguments?.[1]))) {
          envCalls.push({
            fnSymbol: "Intl_DateTimeFormat",
            line: lineOf(sf, node),
            code: "hydration-locale-timezone-mismatch",
            message: "Intl.DateTimeFormat depends on host timezone/locale unless explicitly pinned.",
            suppressed,
          })
        }
      } else if (ctor === "Intl.NumberFormat") {
        if (!isExplicitLocaleArg(node.arguments?.[0])) {
          envCalls.push({
            fnSymbol: "Intl_NumberFormat",
            line: lineOf(sf, node),
            code: "hydration-locale-timezone-mismatch",
            message: "Intl.NumberFormat depends on host locale unless an explicit locale is supplied.",
            suppressed,
          })
        }
      }
    }

    // Call expressions
    if (activeDrift && ts.isCallExpression(node)) {
      const callee = node.expression.getText(sf)
      // Effects execute strictly on the client after hydration
      if (callee === "useEffect" || callee === "useLayoutEffect" || callee === "React.useEffect" || callee === "React.useLayoutEffect") {
        return
      }
      const line = lineOf(sf, node)
      const suppressed = hasSuppressAttr(ts, node)
      if (callee === "Date.now" || callee === "performance.now") {
        envCalls.push({ fnSymbol: callee, line, code: "hydration-clock-mismatch", message: `${callee}() is environment-dependent and differs between SSR and CSR.`, suppressed })
      } else if (callee === "Math.random" || callee === "crypto.randomUUID" || callee === "crypto.getRandomValues") {
        envCalls.push({ fnSymbol: callee, line, code: "hydration-random-mismatch", message: `${callee}() produces distinct outputs on SSR vs CSR.`, suppressed })
      } else if (/\.(toLocaleString|toLocaleDateString|toLocaleTimeString|getTimezoneOffset)$/.test(callee)) {
        if (!(isExplicitLocaleArg(node.arguments[0]) && hasExplicitTimeZoneOption(node.arguments[1]))) {
          envCalls.push({
            fnSymbol: callee,
            line,
            code: "hydration-locale-timezone-mismatch",
            message: `${callee}() depends on runtime timezone/locale and mismatches across SSR/CSR.`,
            suppressed,
          })
        }
      } else if (localHelpers.get(callee) === true) {
        envCalls.push({
          fnSymbol: callee,
          line,
          code: "hydration-external-env-call",
          message: `Inter-procedural helper "${callee}" depends on environment state (modeled as ${callee}(env, args)).`,
          suppressed,
        })
      } else if (
        opts.flagUnknownExternalCalls !== false &&
        (inComponent || jsxStack.length > 0) &&
        ts.isIdentifier(node.expression) &&
        !pureSet.has(callee) &&
        !localHelpers.has(callee) &&
        !/^use[A-Z]/.test(callee) &&
        !/^[A-Z]/.test(callee)
      ) {
        envCalls.push({
          fnSymbol: callee,
          line,
          code: "hydration-external-env-call",
          message: `Unknown external call "${callee}" modeled as environment-indexed ${callee}(env, args).`,
          suppressed,
        })
      }
    }

    // Direct browser globals in render
    if (activeDrift && ts.isPropertyAccessExpression(node)) {
      const root = node.expression.getText(sf)
      if (
        (root === "window" || root === "document" || root === "navigator" || root === "localStorage" || root === "sessionStorage") &&
        !(node.parent && ts.isTypeOfExpression(node.parent))
      ) {
        hasEnvBranch = true
        pushFinding({
          code: "hydration-env-branch",
          severity: "error",
          line: lineOf(sf, node),
          suppressed: hasSuppressAttr(ts, node),
          message: `Direct browser global "${root}.${node.name.text}" accessed during render diverges between SSR and CSR.`,
          counterexample: `env_ssr: ${root} undefined vs env_csr: ${root}.${node.name.text} defined`,
        })
      }
    }

    ts.forEachChild(node, (child) => visit(child, jsxStack, inComponent, driftAllowed))
  }
  visit(sf, [])

  const activeEnvCalls = envCalls.filter((c) => !c.suppressed)
  const smtQuery = opts.skipSmt !== true && checkSsrDrift && (activeEnvCalls.length > 0 || hasEnvBranch) ? buildSelfCompositionSmt(activeEnvCalls, hasEnvBranch) : undefined
  const receipts: EngineReceipt[] = []
  let proofLevel: ProofLevel = "static-ir-proved"
  let smtModel: string | undefined
  if (smtQuery !== undefined) {
    const z3Opts = {
      logic: "UFLIA",
      ruleId: "core/hydration-proof",
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    }
    const smt = await runZ3Smt2(smtQuery, z3Opts)
    if (smt.status === "sat" || smt.status === "unsat") proofLevel = "smt-proved"
    if (smt.receipt !== undefined) receipts.push(smt.receipt)
    if (smt.status === "sat" && smt.model !== undefined) smtModel = smt.model
  }
  for (const c of envCalls) {
    const ce =
      smtModel !== undefined
        ? `env_ssr != env_csr => ${c.fnSymbol}(env_ssr) != ${c.fnSymbol}(env_csr) (Z3 UFLIA sat)`
        : `env_ssr != env_csr => ${c.fnSymbol}(env_ssr) != ${c.fnSymbol}(env_csr)`
    pushFinding({ code: c.code, severity: "error", line: c.line, suppressed: c.suppressed, message: c.message, ...(!c.suppressed ? { counterexample: ce } : {}) })
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel,
    findings,
    suppressedFindings,
    ...(smtQuery !== undefined ? { smtQuery } : {}),
    receipts,
    trustBoundary: DEFAULT_HYDRATION_TRUST_BOUNDARY,
  }
}
