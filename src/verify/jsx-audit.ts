// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs"
import { dirname, extname, join, relative, resolve } from "node:path"
import { exceedsBranchBudget, hasDangerousInnerHtml, hasJavascriptUrl, isNativeInteractiveTag } from "./audit-rules"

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
  /** Maximum branching tokens allowed inside a `.tsx` file (default `25`). */
  readonly maxTsxBranches?: number
  /** Extra forbidden import specifier patterns. */
  readonly forbiddenImports?: readonly string[]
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

const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".screenproof-cache"])
const DEFAULT_ENTRIES = ["src/main.tsx", "src/main.ts", "src/index.tsx", "src/index.ts", "main.tsx", "index.tsx"]
const EXT_CANDIDATES = ["", ".ts", ".tsx", ".mts", ".cts", "/index.ts", "/index.tsx"]

const walkFiles = (root: string, dir: string, out: string[]): void => {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walkFiles(root, join(dir, entry.name), out)
      continue
    }
    const ext = extname(entry.name)
    if (ext === ".ts" || ext === ".tsx") {
      if (entry.name.endsWith(".test.ts") || entry.name.endsWith(".test.tsx") || entry.name.endsWith(".spec.ts") || entry.name.endsWith(".spec.tsx")) {
        continue
      }
      out.push(join(dir, entry.name))
    }
  }
}

const parseImports = async (source: string, filePath: string): Promise<string[]> => {
  try {
    const ts = await import("typescript")
    const sf = ts.createSourceFile(filePath, source, ts.ScriptTarget.Latest, true)
    const specifiers: string[] = []
    const visit = (node: import("typescript").Node): void => {
      if (ts.isImportDeclaration(node) && ts.isStringLiteral(node.moduleSpecifier)) {
        specifiers.push(node.moduleSpecifier.text)
      } else if (ts.isExportDeclaration(node) && node.moduleSpecifier && ts.isStringLiteral(node.moduleSpecifier)) {
        specifiers.push(node.moduleSpecifier.text)
      } else if (
        ts.isCallExpression(node) &&
        node.expression.kind === ts.SyntaxKind.ImportKeyword &&
        node.arguments[0] &&
        ts.isStringLiteral(node.arguments[0])
      ) {
        specifiers.push(node.arguments[0].text)
      }
      ts.forEachChild(node, visit)
    }
    visit(sf)
    return specifiers
  } catch {
    const specs: string[] = []
    const re = /(?:import|export)\s+(?:type\s+)?(?:[\s\S]*?\s+from\s+)?["']([^"']+)["']|import\(\s*["']([^"']+)["']\s*\)/g
    let match: RegExpExecArray | null
    while ((match = re.exec(source)) !== null) {
      const value = match[1] ?? match[2]
      if (value) specs.push(value)
    }
    return specs
  }
}

const resolveLocalImport = (fromFile: string, specifier: string): string | undefined => {
  if (!specifier.startsWith(".")) return undefined
  const base = resolve(dirname(fromFile), specifier)
  for (const suffix of EXT_CANDIDATES) {
    const candidate = base + suffix
    if (existsSync(candidate) && statSync(candidate, { throwIfNoEntry: false })?.isFile() === true) {
      return candidate
    }
  }
  return undefined
}

const countBranches = (source: string): number => {
  const matches = source.match(/\b(?:if|else\s+if|switch|case|catch|while|for)\b|\?\s*[^:?]|&&|\|\|/g)
  return matches ? matches.length : 0
}

const scanLineSafety = (line: string, lineNum: number, relFile: string, issues: AuditIssue[]): void => {
  if (hasDangerousInnerHtml(line)) {
    issues.push({
      severity: "error",
      code: "dangerous-html",
      file: relFile,
      line: lineNum,
      message: "dangerouslySetInnerHTML is forbidden in audited UI components.",
    })
  }
  if (hasJavascriptUrl(line)) {
    issues.push({
      severity: "error",
      code: "javascript-url",
      file: relFile,
      line: lineNum,
      message: "javascript: URLs are forbidden.",
    })
  }
  if (line.includes("onClick") || line.includes("onDoubleClick") || line.includes("onPress")) {
    const jsxTag = /<([a-z][a-zA-Z0-9-]*)\b[^>]*\b(?:onClick|onDoubleClick|onPress)\s*=/.exec(line)
    if (jsxTag && jsxTag[1] && !isNativeInteractiveTag(jsxTag[1])) {
      issues.push({
        severity: "error",
        code: "non-control-click",
        file: relFile,
        line: lineNum,
        message: `Click handler attached to non-interactive element <${jsxTag[1]}>. Use <button> or <a>.`,
      })
    }
    const ceTag = /createElement\(\s*["']([a-z][a-zA-Z0-9-]*)["']/.exec(line)
    if (ceTag && ceTag[1] && !isNativeInteractiveTag(ceTag[1])) {
      issues.push({
        severity: "error",
        code: "non-control-click",
        file: relFile,
        line: lineNum,
        message: `Click handler attached to non-interactive element <${ceTag[1]}>. Use <button> or <a>.`,
      })
    }
  }
}

const findEntryFile = (root: string, explicit: string | undefined): string | undefined => {
  if (explicit !== undefined) {
    const abs = resolve(root, explicit)
    return existsSync(abs) ? abs : undefined
  }
  for (const rel of DEFAULT_ENTRIES) {
    const abs = join(root, rel)
    if (existsSync(abs)) return abs
  }
  return undefined
}

/**
 * Statically audit a frontend directory for JSX safety hazards, forbidden imports,
 * excessive branching in `.tsx` views, and dead/unmounted component files.
 */
export const auditJsxDirectory = async (dir: string, options: JsxAuditOptions = {}): Promise<JsxAuditReport> => {
  const root = resolve(dir)
  if (!existsSync(root)) {
    return { ok: true, filesScanned: 0, reachableFiles: [], deadFiles: [], issues: [] }
  }
  const files: string[] = []
  walkFiles(root, root, files)
  files.sort()

  const maxBranches = options.maxTsxBranches ?? 25
  const forbidden = options.forbiddenImports ?? []
  const graph = new Map<string, string[]>()
  const issues: AuditIssue[] = []

  for (const file of files) {
    const rel = relative(root, file).replaceAll("\\", "/")
    const source = readFileSync(file, "utf8")
    const specs = await parseImports(source, file)
    const locals: string[] = []
    for (const spec of specs) {
      for (const pattern of forbidden) {
        if (spec === pattern || spec.startsWith(pattern + "/")) {
          issues.push({
            severity: "error",
            code: "forbidden-import",
            file: rel,
            message: `Forbidden import "${spec}".`,
          })
        }
      }
      const target = resolveLocalImport(file, spec)
      if (target) locals.push(target)
    }
    graph.set(file, locals)

    const lines = source.split("\n")
    for (let i = 0; i < lines.length; i++) {
      scanLineSafety(lines[i]!, i + 1, rel, issues)
    }
    if (file.endsWith(".tsx")) {
      const branches = countBranches(source)
      if (exceedsBranchBudget(branches, maxBranches)) {
        issues.push({
          severity: "warning",
          code: "branch-budget",
          file: rel,
          message: `TSX file has ${branches} branch tokens (budget ${maxBranches}). Move state logic into a pure UI machine module.`,
        })
      }
    }
  }

  const reachable = new Set<string>()
  const entry = findEntryFile(root, options.entry)
  if (entry) {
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
    for (const file of files) reachable.add(file)
  }

  const deadFiles: string[] = []
  if (entry) {
    for (const file of files) {
      if (!reachable.has(file) && file.endsWith(".tsx")) {
        const rel = relative(root, file).replaceAll("\\", "/")
        deadFiles.push(rel)
        issues.push({
          severity: "warning",
          code: "dead-component",
          file: rel,
          message: `Component file "${rel}" is unreachable from entry "${relative(root, entry).replaceAll("\\", "/")}".`,
        })
      }
    }
  }

  const hasError = issues.some((issue) => issue.severity === "error")
  return {
    ok: !hasError,
    filesScanned: files.length,
    reachableFiles: [...reachable].map((f) => relative(root, f).replaceAll("\\", "/")).sort(),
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
    if (hasJavascriptUrl(asset.content)) {
      issues.push({
        severity: "error",
        code: "javascript-url",
        file: asset.path,
        message: "Built asset contains a javascript: URL.",
      })
    }
    for (const secret of SECRET_PATTERNS) {
      if (secret.re.test(asset.content)) {
        issues.push({
          severity: "error",
          code: "leaked-secret",
          file: asset.path,
          message: `Potential ${secret.name} found in built asset.`,
        })
      }
    }
    if (asset.path.endsWith(".html")) {
      if (/<script(?![^>]*\bsrc=)[^>]*>/i.test(asset.content)) {
        issues.push({
          severity: "warning",
          code: "inline-script",
          file: asset.path,
          message: "HTML asset contains an inline <script> block.",
        })
      }
      const csp = asset.headers?.["content-security-policy"] ?? asset.headers?.["Content-Security-Policy"]
      const hasMetaCsp = /http-equiv=["']Content-Security-Policy["']/i.test(asset.content)
      if (!csp && !hasMetaCsp) {
        issues.push({
          severity: "warning",
          code: "missing-csp",
          file: asset.path,
          message: "HTML asset has no Content-Security-Policy header or meta tag.",
        })
      }
    }
  }
  return {
    ok: !issues.some((issue) => issue.severity === "error"),
    assetsScanned: assets.length,
    issues,
  }
}
