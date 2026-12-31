// lemmascript-exempt(io-adapter): Fast JSX/TSX AST static audit sharing scanned snapshots with O(N) import scanning and Set-based resolution.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import { getCachedAst, lineOf, loadTypeScript, resolveLocalTsImport, type SharedAstCache } from "./ast-utils"
import { exceedsBranchBudget, hasJavascriptUrl, isNativeInteractiveTag } from "./audit-rules"

/** Issue reported by `auditJsxDirectory` or `auditBundleSecurity`. */
export interface AuditIssue {
  readonly severity: "error" | "warning"
  readonly code:
    | "non-control-click"
    | "dangerous-html"
    | "javascript-url"
    | "branch-budget"
    | "dead-component"
    | "forbidden-import"
    | "leaked-secret"
    | "inline-script"
    | "missing-csp"
  readonly file: string
  readonly line?: number
  readonly message: string
}

/** Options controlling `auditJsxDirectory`. */
export interface JsxAuditOptions {
  /** Entry file relative to `dir` (auto-detected if omitted). */
  readonly entry?: string
  /** Optional maximum branching AST nodes allowed inside a `.tsx` file (disabled when omitted). */
  readonly maxTsxBranches?: number
  /** Severity for `branch-budget` issues (default `"warning"`). */
  readonly branchBudgetSeverity?: "warning" | "error"
  /** Extra forbidden import specifier patterns. */
  readonly forbiddenImports?: readonly string[]
  /** Pre-scanned relative file paths (skips directory walk when provided). */
  readonly files?: readonly string[]
  /** Optional cached reader paired with `files`. */
  readonly readFile?: (relPath: string) => string | undefined
  /** Optional shared AST cache reused across verifiers. */
  readonly astCache?: SharedAstCache
}

/** Result returned by `auditJsxDirectory`. */
export interface JsxAuditReport {
  readonly ok: boolean
  readonly filesScanned: number
  readonly reachableFiles: readonly string[]
  readonly deadFiles: readonly string[]
  readonly issues: readonly AuditIssue[]
}

/** One built asset scanned by `auditBundleSecurity`. */
export interface BuiltAsset {
  readonly path: string
  readonly content: string
  readonly headers?: Readonly<Record<string, string>>
}

/** Result returned by `auditBundleSecurity`. */
export interface BundleSecurityReport {
  readonly ok: boolean
  readonly assetsScanned: number
  readonly issues: readonly AuditIssue[]
}

const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".screenproof-cache", ".cache", ".next", "build", "out", "coverage", ".turbo"])
const DEFAULT_ENTRIES = ["src/main.tsx", "src/main.ts", "src/index.tsx", "src/index.ts", "main.tsx", "index.tsx"]
const SKIP_FILE_RE = /\.(?:test|spec|d)\.(?:ts|tsx|mts|cts)$/
const URL_ATTRS = new Set(["href", "src", "action", "formAction"])
const CLICK_ATTRS = new Set(["onClick", "onDoubleClick", "onPress"])
const INTERACTIVE_ROLES = new Set("button link menuitem tab option checkbox radio switch gridcell treeitem combobox listbox textbox slider".split(" "))
const NON_APP_DEAD_RE = /(?:^|\/)(?:e2e|playground|examples?|stories|fixtures?|__tests__|\.worktrees)\//
const isInteractiveRoleAttr = (ts: typeof import("typescript"), p: import("typescript").JsxAttribute): boolean =>
  p.name.getText() === "role" && INTERACTIVE_ROLES.has(getStringLiteralValue(ts, p.initializer) ?? "")
const isA11yAttr = (ts: typeof import("typescript"), p: import("typescript").JsxAttributeLike): boolean =>
  ts.isJsxAttribute(p) && (/^onKey(?:Down|Up|Press)$/.test(p.name.getText()) ? true : isInteractiveRoleAttr(ts, p))
const hasKeyboardOrRole = (ts: typeof import("typescript"), attrs: import("typescript").JsxAttributes, tag: string): boolean =>
  tag === "dialog" || attrs.properties.some((p) => isA11yAttr(ts, p))

const isAuditableCodeFile = (relPath: string): boolean => /\.(?:ts|tsx|mts|cts)$/.test(relPath) && !SKIP_FILE_RE.test(relPath)

const walkFiles = (root: string, dir: string, out: string[]): void => {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walkFiles(root, join(dir, entry.name), out)
      continue
    }
    const rel = relative(root, join(dir, entry.name)).replaceAll("\\", "/")
    if (isAuditableCodeFile(rel)) out.push(rel)
  }
}

/**
 * O(N) linear import/export specifier scanner with zero catastrophic regex backtracking.
 * Extracts `import ... from "..."`, `import "..."`, `export ... from "..."`, and `import("...")`.
 */
export const scanImportSpecifiersLinear = (source: string): string[] => {
  const specs: string[] = []
  const n = source.length
  let i = 0

  const skipWsAndComments = (): void => {
    while (i < n) {
      const ch = source.charCodeAt(i)
      if (ch === 32 || ch === 9 || ch === 10 || ch === 13) i += 1
      else if (ch === 47 && source.charCodeAt(i + 1) === 47) {
        i += 2
        while (i < n && source.charCodeAt(i) !== 10) i += 1
      } else if (ch === 47 && source.charCodeAt(i + 1) === 42) {
        i += 2
        while (i < n && !(source.charCodeAt(i) === 42 && source.charCodeAt(i + 1) === 47)) i += 1
        i += 2
      } else break
    }
  }

  const readQuoted = (): string | undefined => {
    const q = source.charCodeAt(i)
    if (q !== 34 && q !== 39) return undefined
    i += 1
    const start = i
    while (i < n) {
      const c = source.charCodeAt(i)
      if (c === 92) {
        i += 2
        continue
      }
      if (c === q) {
        const val = source.slice(start, i)
        i += 1
        return val
      }
      if (c === 10 || c === 13) return undefined
      i += 1
    }
    return undefined
  }

  const isIdentChar = (c: number): boolean => (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c === 95 || c === 36

  while (i < n) {
    skipWsAndComments()
    if (i >= n) break
    const c = source.charCodeAt(i)
    if (c === 34 || c === 39) {
      readQuoted()
      continue
    }
    if (c === 96) {
      i += 1
      while (i < n && source.charCodeAt(i) !== 96) {
        if (source.charCodeAt(i) === 92) i += 1
        i += 1
      }
      i += 1
      continue
    }
    if (isIdentChar(c)) {
      const start = i
      while (i < n && isIdentChar(source.charCodeAt(i))) i += 1
      const word = source.slice(start, i)
      const prev = start > 0 ? source.charCodeAt(start - 1) : 0
      if ((word === "import" || word === "export") && prev !== 46) {
        skipWsAndComments()
        if (word === "import" && source.charCodeAt(i) === 40) {
          i += 1
          skipWsAndComments()
          const dyn = readQuoted()
          if (dyn) specs.push(dyn)
          continue
        }
        const direct = word === "import" ? readQuoted() : undefined
        if (direct) {
          specs.push(direct)
          continue
        }
        let braceDepth = 0
        while (i < n) {
          skipWsAndComments()
          const ch = source.charCodeAt(i)
          if (ch === 59) break
          if (ch === 123) {
            braceDepth += 1
            i += 1
            continue
          }
          if (ch === 125) {
            if (braceDepth === 0) break
            braceDepth -= 1
            i += 1
            continue
          }
          if (ch === 34 || ch === 39) {
            readQuoted()
            continue
          }
          if (braceDepth === 0 && (ch === 61 || ch === 40)) break
          if (braceDepth === 0 && isIdentChar(ch)) {
            const ws = i
            while (i < n && isIdentChar(source.charCodeAt(i))) i += 1
            const kw = source.slice(ws, i)
            if (kw === "from") {
              skipWsAndComments()
              const fromSpec = readQuoted()
              if (fromSpec) specs.push(fromSpec)
              break
            }
            if (
              word === "export" &&
              (kw === "const" || kw === "let" || kw === "var" || kw === "function" || kw === "class" || kw === "interface" || kw === "enum" || kw === "default")
            )
              break
            continue
          }
          i += 1
        }
      }
      continue
    }
    i += 1
  }
  return specs
}

const countBranchesWithScanner = (ts: typeof import("typescript"), source: string): number => {
  const k = ts.SyntaxKind
  const branchTokens = new Set([
    k.IfKeyword,
    k.CaseKeyword,
    k.CatchKeyword,
    k.WhileKeyword,
    k.DoKeyword,
    k.ForKeyword,
    k.QuestionToken,
    k.AmpersandAmpersandToken,
    k.BarBarToken,
    k.QuestionQuestionToken,
  ])
  const scanner = ts.createScanner(ts.ScriptTarget.ES2024, true, ts.LanguageVariant.JSX, source)
  let count = 0
  for (let tok = scanner.scan(); tok !== k.EndOfFileToken; tok = scanner.scan()) if (branchTokens.has(tok)) count += 1
  return count
}

const getStringLiteralValue = (ts: typeof import("typescript"), expr: import("typescript").Node | undefined): string | undefined => {
  if (expr === undefined) return undefined
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return expr.text
  if (ts.isJsxExpression(expr) && expr.expression !== undefined) return getStringLiteralValue(ts, expr.expression)
  return undefined
}

const isJsUrl = (value: string | undefined): boolean => value !== undefined && value.trim().toLowerCase().startsWith("javascript:")

const isLogicalBranchOp = (ts: typeof import("typescript"), kind: import("typescript").SyntaxKind): boolean =>
  kind === ts.SyntaxKind.AmpersandAmpersandToken || kind === ts.SyntaxKind.BarBarToken || kind === ts.SyntaxKind.QuestionQuestionToken

const scanAstSafetyAndBranches = (
  ts: typeof import("typescript"),
  sf: import("typescript").SourceFile,
  relFile: string,
  checkSafety: boolean,
  countBranchNodes: boolean,
  issues: AuditIssue[]
): number => {
  let branches = 0
  const lineAt = (node: import("typescript").Node): number => lineOf(sf, node)

  const visit = (node: import("typescript").Node): void => {
    if (countBranchNodes) {
      if (
        ts.isIfStatement(node) ||
        ts.isConditionalExpression(node) ||
        ts.isCaseClause(node) ||
        ts.isCatchClause(node) ||
        ts.isWhileStatement(node) ||
        ts.isDoStatement(node) ||
        ts.isForStatement(node) ||
        ts.isForInStatement(node) ||
        ts.isForOfStatement(node) ||
        (ts.isBinaryExpression(node) && isLogicalBranchOp(ts, node.operatorToken.kind))
      ) {
        branches += 1
      }
    }

    if (checkSafety) {
      if (ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) {
        const tag = ts.isIdentifier(node.tagName) ? node.tagName.text : ""
        const isLower = tag.length > 0 && tag.charCodeAt(0) >= 97 && tag.charCodeAt(0) <= 122
        for (const attr of node.attributes.properties) {
          if (!ts.isJsxAttribute(attr) || !ts.isIdentifier(attr.name)) continue
          const name = attr.name.text
          if (name === "dangerouslySetInnerHTML") {
            issues.push({ severity: "error", code: "dangerous-html", file: relFile, line: lineAt(attr), message: "dangerouslySetInnerHTML is forbidden in audited UI components." })
          } else if (URL_ATTRS.has(name) && isJsUrl(getStringLiteralValue(ts, attr.initializer))) {
            issues.push({ severity: "error", code: "javascript-url", file: relFile, line: lineAt(attr), message: "javascript: URLs are forbidden." })
          } else if (CLICK_ATTRS.has(name) && isLower && !isNativeInteractiveTag(tag) && !hasKeyboardOrRole(ts, node.attributes, tag)) {
            issues.push({
              severity: "error",
              code: "non-control-click",
              file: relFile,
              line: lineAt(attr),
              message: `Click handler attached to non-interactive element <${tag}>. Use <button> or <a>.`,
            })
          }
        }
      } else if (ts.isCallExpression(node)) {
        const callee = ts.isIdentifier(node.expression) ? node.expression.text : ts.isPropertyAccessExpression(node.expression) ? node.expression.name.text : ""
        if (callee === "createElement" && node.arguments.length >= 2) {
          const tag = getStringLiteralValue(ts, node.arguments[0])
          const props = node.arguments[1]
          if (props !== undefined && ts.isObjectLiteralExpression(props)) {
            const isLower = tag !== undefined && tag.length > 0 && tag.charCodeAt(0) >= 97 && tag.charCodeAt(0) <= 122
            for (const prop of props.properties) {
              if (!ts.isPropertyAssignment(prop)) continue
              const key = ts.isIdentifier(prop.name) ? prop.name.text : ts.isStringLiteral(prop.name) ? prop.name.text : ""
              if (key === "dangerouslySetInnerHTML") {
                issues.push({
                  severity: "error",
                  code: "dangerous-html",
                  file: relFile,
                  line: lineAt(prop),
                  message: "dangerouslySetInnerHTML is forbidden in audited UI components.",
                })
              } else if (URL_ATTRS.has(key) && isJsUrl(getStringLiteralValue(ts, prop.initializer))) {
                issues.push({ severity: "error", code: "javascript-url", file: relFile, line: lineAt(prop), message: "javascript: URLs are forbidden." })
              } else if (CLICK_ATTRS.has(key) && isLower && !isNativeInteractiveTag(tag!)) {
                issues.push({
                  severity: "error",
                  code: "non-control-click",
                  file: relFile,
                  line: lineAt(prop),
                  message: `Click handler attached to non-interactive element <${tag}>. Use <button> or <a>.`,
                })
              }
            }
          }
        }
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return branches
}

const findEntryFile = (root: string, explicit: string | undefined, fileSet: ReadonlySet<string>): string | undefined => {
  if (explicit !== undefined) {
    const rel = relative(root, resolve(root, explicit)).replaceAll("\\", "/")
    return fileSet.has(rel) ? rel : undefined
  }
  for (const rel of DEFAULT_ENTRIES) {
    if (fileSet.has(rel)) return rel
  }
  return undefined
}

/**
 * Statically audit a frontend directory for JSX safety hazards, forbidden imports,
 * excessive branching in `.tsx` views, and dead/unmounted component files.
 */
export const auditJsxDirectory = async (dir: string, options: JsxAuditOptions = {}): Promise<JsxAuditReport> => {
  const abs = resolve(dir)
  if (!existsSync(abs)) {
    return { ok: true, filesScanned: 0, reachableFiles: [], deadFiles: [], issues: [] }
  }
  const st = statSync(abs, { throwIfNoEntry: false })
  const root = st?.isFile() ? dirname(abs) : abs
  let relFiles: string[]
  if (options.files !== undefined) {
    relFiles = options.files.filter(isAuditableCodeFile)
  } else if (st?.isFile()) {
    const rel = relative(root, abs).replaceAll("\\", "/")
    relFiles = isAuditableCodeFile(rel) ? [rel] : []
  } else {
    relFiles = []
    walkFiles(root, root, relFiles)
  }
  relFiles.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  const fileSet = new Set(relFiles)

  const maxBranches = options.maxTsxBranches
  const branchSeverity = options.branchBudgetSeverity ?? "warning"
  const forbidden = options.forbiddenImports ?? []
  const entry = findEntryFile(root, options.entry, fileSet)
  const needImports = entry !== undefined || forbidden.length > 0
  const graph = new Map<string, string[]>()
  const issues: AuditIssue[] = []
  const ts = await loadTypeScript()

  for (const rel of relFiles) {
    const source = options.readFile ? options.readFile(rel) : readFileSync(resolve(root, rel), "utf8")
    if (source === undefined) continue

    if (needImports) {
      const specs = scanImportSpecifiersLinear(source)
      const locals: string[] = []
      for (const spec of specs) {
        for (const pattern of forbidden) {
          if (spec === pattern || spec.startsWith(pattern + "/")) {
            issues.push({ severity: "error", code: "forbidden-import", file: rel, message: `Forbidden import "${spec}".` })
          }
        }
        if (entry !== undefined) {
          const target = resolveLocalTsImport(rel, spec, fileSet)
          if (target) locals.push(target)
        }
      }
      if (entry !== undefined) graph.set(rel, locals)
    }

    const isTsx = rel.endsWith(".tsx")
    const hasMarkupCue = (isTsx && source.includes("<")) || source.includes("createElement")
    const hasUrlCue = hasMarkupCue && (source.includes("href") || source.includes("src") || source.includes("action") || source.includes("formAction"))
    const hasClickCue = source.includes("onClick") || source.includes("onDoubleClick") || source.includes("onPress")
    const hasSafetyCue = hasMarkupCue && (source.includes("dangerouslySetInnerHTML") || hasClickCue || (hasUrlCue && /javascript:/i.test(source)))
    const checkBranches = isTsx && maxBranches !== undefined
    if ((hasSafetyCue || checkBranches) && ts !== undefined) {
      const hasCached = options.astCache instanceof Map ? options.astCache.get(rel)?.text === source : options.astCache?.has(rel, source) === true
      let branches = 0
      if (!hasSafetyCue && checkBranches && !hasCached) {
        const rough = countBranchesWithScanner(ts, source)
        branches =
          rough >= Math.max(0, Math.floor(maxBranches * 0.75)) ? scanAstSafetyAndBranches(ts, getCachedAst(ts, options.astCache, rel, source), rel, false, true, issues) : rough
      } else {
        branches = scanAstSafetyAndBranches(ts, getCachedAst(ts, options.astCache, rel, source), rel, hasSafetyCue, checkBranches, issues)
      }
      if (checkBranches && exceedsBranchBudget(branches, maxBranches)) {
        issues.push({
          severity: branchSeverity,
          code: "branch-budget",
          file: rel,
          message: `TSX file has ${branches} branch nodes (budget ${maxBranches}). Move state logic into a pure UI machine module.`,
        })
      }
    }
  }

  const reachable = new Set<string>()
  if (entry !== undefined) {
    const queue: string[] = [entry]
    reachable.add(entry)
    let head = 0
    while (head < queue.length) {
      const cur = queue[head]!
      head += 1
      for (const next of graph.get(cur) ?? []) {
        if (!reachable.has(next)) {
          reachable.add(next)
          queue.push(next)
        }
      }
    }
  } else {
    for (const file of relFiles) reachable.add(file)
  }

  const deadFiles: string[] = []
  if (entry !== undefined) {
    for (const rel of relFiles) {
      if (!reachable.has(rel) && rel.endsWith(".tsx") && !NON_APP_DEAD_RE.test(rel)) {
        deadFiles.push(rel)
        issues.push({ severity: "warning", code: "dead-component", file: rel, message: `Component file "${rel}" is unreachable from entry "${entry}".` })
      }
    }
  }

  return {
    ok: !issues.some((issue) => issue.severity === "error"),
    filesScanned: relFiles.length,
    reachableFiles: [...reachable].sort(),
    deadFiles: deadFiles.sort(),
    issues,
  }
}

const SECRET_PATTERNS: readonly { readonly name: string; readonly re: RegExp }[] = [
  { name: "AWS access key", re: /\bAKIA[0-9A-Z]{16}\b/ },
  { name: "OpenAI-style secret key", re: /\bsk-[A-Za-z0-9]{20,}\b/ },
  { name: "Private key block", re: /-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----/ },
]

/** Scan built HTML/JS/CSS assets for leaked secrets, `javascript:` URLs, inline scripts, and missing CSP headers. */
export const auditBundleSecurity = (assets: readonly BuiltAsset[]): BundleSecurityReport => {
  const issues: AuditIssue[] = []
  for (const asset of assets) {
    if (hasJavascriptUrl(asset.content)) issues.push({ severity: "error", code: "javascript-url", file: asset.path, message: "Built asset contains a javascript: URL." })
    for (const secret of SECRET_PATTERNS) {
      if (secret.re.test(asset.content)) issues.push({ severity: "error", code: "leaked-secret", file: asset.path, message: `Potential ${secret.name} found in built asset.` })
    }
    if (!asset.path.endsWith(".html")) continue
    if (/<script(?![^>]*\bsrc=)[^>]*>/i.test(asset.content))
      issues.push({ severity: "warning", code: "inline-script", file: asset.path, message: "HTML asset contains an inline <script> block." })
    const csp = asset.headers?.["content-security-policy"] ?? asset.headers?.["Content-Security-Policy"]
    if (!csp && !/http-equiv=["']Content-Security-Policy["']/i.test(asset.content))
      issues.push({ severity: "warning", code: "missing-csp", file: asset.path, message: "HTML asset has no Content-Security-Policy header or meta tag." })
  }
  return { ok: !issues.some((issue) => issue.severity === "error"), assetsScanned: assets.length, issues }
}
