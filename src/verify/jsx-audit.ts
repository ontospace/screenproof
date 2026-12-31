// lemmascript-exempt(io-adapter): Fast JSX/TSX static audit sharing scanned snapshots with O(N) import scanning and Set-based resolution.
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
  /** Pre-scanned relative file paths (skips directory walk when provided). */
  readonly files?: readonly string[]
  /** Optional cached reader paired with `files`. */
  readonly readFile?: (relPath: string) => string | undefined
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
const EXT_CANDIDATES = ["", ".ts", ".tsx", ".mts", ".cts", "/index.ts", "/index.tsx"]
const TEST_FILE_RE = /\.(?:test|spec)\.(?:ts|tsx|mts|cts)$/

const isAuditableCodeFile = (relPath: string): boolean => {
  const ext = extname(relPath)
  if (ext !== ".ts" && ext !== ".tsx" && ext !== ".mts" && ext !== ".cts") return false
  return !TEST_FILE_RE.test(relPath)
}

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
      if (ch === 32 || ch === 9 || ch === 10 || ch === 13) {
        i += 1
      } else if (ch === 47 && source.charCodeAt(i + 1) === 47) {
        i += 2
        while (i < n && source.charCodeAt(i) !== 10) i += 1
      } else if (ch === 47 && source.charCodeAt(i + 1) === 42) {
        i += 2
        while (i < n && !(source.charCodeAt(i) === 42 && source.charCodeAt(i + 1) === 47)) i += 1
        i += 2
      } else {
        break
      }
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
        // Bounded forward scan within the current statement for `from "spec"` (stops at `;` or statement start).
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
            ) {
              break
            }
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

const resolveLocalImportFromSet = (fromRel: string, specifier: string, fileSet: ReadonlySet<string>, root: string): string | undefined => {
  if (!specifier.startsWith(".")) return undefined
  const baseAbs = resolve(root, dirname(fromRel), specifier)
  const baseRel = relative(root, baseAbs).replaceAll("\\", "/")
  for (const suffix of EXT_CANDIDATES) {
    const candidate = `${baseRel}${suffix}`
    if (fileSet.has(candidate)) return candidate
  }
  return undefined
}

const countBranches = (source: string): number => {
  const matches = source.match(/\b(?:if|else\s+if|switch|case|catch|while|for)\b|\?\s*[^:?]|&&|\|\|/g)
  return matches ? matches.length : 0
}

const scanLineSafety = (line: string, lineNum: number, relFile: string, issues: AuditIssue[]): void => {
  const trimmed = line.trim()
  if (trimmed.startsWith("//") || trimmed.startsWith("*") || trimmed.startsWith("/*")) return
  if (hasDangerousInnerHtml(line) && /\bdangerouslySetInnerHTML\s*[:=]/.test(line)) {
    issues.push({
      severity: "error",
      code: "dangerous-html",
      file: relFile,
      line: lineNum,
      message: "dangerouslySetInnerHTML is forbidden in audited UI components.",
    })
  }
  if (hasJavascriptUrl(line) && /\b(?:href|src|action|formAction)\s*=\s*["'{`]\s*javascript:/i.test(line)) {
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

  const maxBranches = options.maxTsxBranches ?? 25
  const forbidden = options.forbiddenImports ?? []
  const entry = findEntryFile(root, options.entry, fileSet)
  const needImports = entry !== undefined || forbidden.length > 0
  const graph = new Map<string, string[]>()
  const issues: AuditIssue[] = []

  for (const rel of relFiles) {
    const source = options.readFile ? options.readFile(rel) : readFileSync(resolve(root, rel), "utf8")
    if (source === undefined) continue

    if (needImports) {
      const specs = scanImportSpecifiersLinear(source)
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
        if (entry !== undefined) {
          const target = resolveLocalImportFromSet(rel, spec, fileSet, root)
          if (target) locals.push(target)
        }
      }
      if (entry !== undefined) graph.set(rel, locals)
    }

    if (
      source.includes("dangerouslySetInnerHTML") ||
      source.includes("javascript:") ||
      source.includes("onClick") ||
      source.includes("onDoubleClick") ||
      source.includes("onPress")
    ) {
      const lines = source.split("\n")
      for (let i = 0; i < lines.length; i += 1) {
        scanLineSafety(lines[i]!, i + 1, rel, issues)
      }
    }
    if (rel.endsWith(".tsx")) {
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
      if (!reachable.has(rel) && rel.endsWith(".tsx")) {
        deadFiles.push(rel)
        issues.push({
          severity: "warning",
          code: "dead-component",
          file: rel,
          message: `Component file "${rel}" is unreachable from entry "${entry}".`,
        })
      }
    }
  }

  const hasError = issues.some((issue) => issue.severity === "error")
  return {
    ok: !hasError,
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
