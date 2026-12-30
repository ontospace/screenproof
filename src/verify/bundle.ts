// lemmascript-exempt(io-adapter): Built bundle security auditor checking XSS sinks, secrets, CSP directives, use-client boundaries, and Bun.* leaks.

export type BundleIssueCode = "xss-sink" | "javascript-url" | "leaked-secret" | "inline-script" | "missing-csp" | "weak-csp" | "use-client-server-leak" | "bun-global-leak"

export interface BundleAssetInput {
  readonly path: string
  readonly content: string
  readonly headers?: Readonly<Record<string, string | undefined>>
  readonly target?: "browser" | "node" | "universal"
}

export interface BundleAuditIssue {
  readonly code: BundleIssueCode
  readonly severity: "error" | "warn"
  readonly file: string
  readonly line?: number
  readonly message: string
}

export interface BundleAuditReport {
  readonly ok: boolean
  readonly assetsScanned: number
  readonly issues: readonly BundleAuditIssue[]
}

const SECRET_PATTERNS: readonly { readonly name: string; readonly re: RegExp }[] = [
  { name: "AWS access key", re: /\bAKIA[0-9A-Z]{16}\b/ },
  { name: "OpenAI secret key", re: /\bsk-[A-Za-z0-9]{20,}\b/ },
  { name: "Stripe live key", re: /\bsk_live_[A-Za-z0-9]{16,}\b/ },
  { name: "GitHub token", re: /\b(?:ghp_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{20,})\b/ },
  { name: "Slack token", re: /\bxox[baprs]-[A-Za-z0-9-]{16,}\b/ },
  { name: "Private key block", re: /-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----/ },
]

const XSS_SINK_PATTERNS: readonly { readonly label: string; readonly re: RegExp }[] = [
  { label: "dangerouslySetInnerHTML", re: /\bdangerouslySetInnerHTML\b/ },
  { label: "innerHTML assignment", re: /\.innerHTML\s*=/ },
  { label: "outerHTML assignment", re: /\.outerHTML\s*=/ },
  { label: "insertAdjacentHTML()", re: /\.insertAdjacentHTML\s*\(/ },
  { label: "document.write()", re: /\bdocument\.write(?:ln)?\s*\(/ },
  { label: "eval()", re: /(?:^|[^.\w$])eval\s*\(/ },
  { label: "new Function()", re: /\bnew\s+Function\s*\(/ },
]

const SERVER_ONLY_IN_CLIENT_PATTERNS: readonly { readonly label: string; readonly re: RegExp }[] = [
  { label: "node: built-in import", re: /from\s+["']node:(?:fs|child_process|crypto|net|tls|dns|dgram|cluster|worker_threads)["']/ },
  { label: "server-only import", re: /from\s+["']server-only["']/ },
  { label: "process.env secret access", re: /\bprocess\.env\.(?:DATABASE_URL|API_SECRET|PRIVATE_KEY|SECRET_KEY|AWS_SECRET_ACCESS_KEY)\b/ },
]

const findLine = (content: string, index: number): number => {
  let line = 1
  const end = Math.min(index, content.length)
  for (let i = 0; i < end; i += 1) {
    if (content.charCodeAt(i) === 10) line += 1
  }
  return line
}

const getHeaderCaseInsensitive = (headers: Readonly<Record<string, string | undefined>> | undefined, name: string): string | undefined => {
  if (headers === undefined) return undefined
  const target = name.toLowerCase()
  for (const [k, v] of Object.entries(headers)) {
    if (k.toLowerCase() === target) return v
  }
  return undefined
}

const extractMetaCsp = (html: string): string | undefined => {
  const metaMatch = /<meta\b[^>]*http-equiv\s*=\s*["']Content-Security-Policy["'][^>]*content\s*=\s*["']([^"']*)["'][^>]*>/i.exec(html)
  if (metaMatch?.[1] !== undefined) return metaMatch[1]
  const reversed = /<meta\b[^>]*content\s*=\s*["']([^"']*)["'][^>]*http-equiv\s*=\s*["']Content-Security-Policy["'][^>]*>/i.exec(html)
  return reversed?.[1]
}

const parseCspDirectives = (csp: string): Map<string, string> => {
  const map = new Map<string, string>()
  for (const part of csp.split(";")) {
    const trimmed = part.trim()
    if (trimmed.length === 0) continue
    const ws = trimmed.search(/\s/)
    const key = (ws === -1 ? trimmed : trimmed.slice(0, ws)).toLowerCase()
    const val = ws === -1 ? "" : trimmed.slice(ws).trim().toLowerCase()
    map.set(key, val)
  }
  return map
}

const auditCsp = (file: string, csp: string, issues: BundleAuditIssue[]): void => {
  const directives = parseCspDirectives(csp)
  const scriptSrc = directives.get("script-src") ?? directives.get("default-src") ?? ""
  if (scriptSrc.length === 0) {
    issues.push({ code: "weak-csp", severity: "warn", file, message: "CSP omits both script-src and default-src." })
  }
  if (scriptSrc.includes("'unsafe-eval'")) {
    issues.push({ code: "weak-csp", severity: "error", file, message: "CSP script-src permits 'unsafe-eval'." })
  }
  if (scriptSrc.includes("'unsafe-inline'")) {
    issues.push({ code: "weak-csp", severity: "warn", file, message: "CSP script-src permits 'unsafe-inline'." })
  }
  if (/(?:^|\s)\*(?:\s|$)/.test(scriptSrc)) {
    issues.push({ code: "weak-csp", severity: "error", file, message: "CSP script-src allows wildcard '*'." })
  }
  const objectSrc = directives.get("object-src")
  if (objectSrc !== "'none'") {
    issues.push({ code: "weak-csp", severity: "warn", file, message: "CSP should set object-src 'none'." })
  }
  if (!directives.has("frame-ancestors")) {
    issues.push({ code: "weak-csp", severity: "warn", file, message: "CSP omits frame-ancestors directive." })
  }
  if (directives.get("require-trusted-types-for") !== "'script'") {
    issues.push({ code: "weak-csp", severity: "warn", file, message: "CSP omits require-trusted-types-for 'script'." })
  }
}

const hasUseClientDirective = (content: string): boolean => /^\s*(?:\/\/[^\n]*\n|\/\*[\s\S]*?\*\/\s*)*["']use client["']\s*;?/.test(content)

/**
 * Audit built browser/universal/HTML bundle assets for XSS sinks, leaked secrets,
 * CSP directive weaknesses, `"use client"` server-only leaks, and `Bun.*` global leaks.
 */
export const auditBuiltBundle = (assets: readonly BundleAssetInput[]): BundleAuditReport => {
  const issues: BundleAuditIssue[] = []

  for (const asset of assets) {
    const content = asset.content
    const target = asset.target ?? "browser"
    const isHtml = /\.html?$/i.test(asset.path)

    for (const sink of XSS_SINK_PATTERNS) {
      const m = sink.re.exec(content)
      if (m !== null) {
        issues.push({
          code: "xss-sink",
          severity: "error",
          file: asset.path,
          line: findLine(content, m.index),
          message: `Built asset contains XSS/code-execution sink: ${sink.label}.`,
        })
      }
    }

    const jsUrlMatch = /\bjavascript\s*:/i.exec(content)
    if (jsUrlMatch !== null) {
      issues.push({
        code: "javascript-url",
        severity: "error",
        file: asset.path,
        line: findLine(content, jsUrlMatch.index),
        message: "Built asset contains a javascript: URL.",
      })
    }

    for (const secret of SECRET_PATTERNS) {
      const m = secret.re.exec(content)
      if (m !== null) {
        issues.push({
          code: "leaked-secret",
          severity: "error",
          file: asset.path,
          line: findLine(content, m.index),
          message: `Potential ${secret.name} found in built asset.`,
        })
      }
    }

    if (target !== "node") {
      const bunMatch = /\bBun\.[A-Za-z_$][A-Za-z0-9_$]*/.exec(content)
      if (bunMatch !== null) {
        issues.push({
          code: "bun-global-leak",
          severity: "error",
          file: asset.path,
          line: findLine(content, bunMatch.index),
          message: `Non-portable Bun global "${bunMatch[0]}" leaked into ${target} bundle.`,
        })
      }
    }

    if (hasUseClientDirective(content)) {
      for (const pat of SERVER_ONLY_IN_CLIENT_PATTERNS) {
        const m = pat.re.exec(content)
        if (m !== null) {
          issues.push({
            code: "use-client-server-leak",
            severity: "error",
            file: asset.path,
            line: findLine(content, m.index),
            message: `"use client" module leaks server-only reference (${pat.label}).`,
          })
        }
      }
    }

    if (isHtml) {
      if (/<script(?![^>]*\bsrc=)[^>]*>/i.test(content)) {
        issues.push({
          code: "inline-script",
          severity: "warn",
          file: asset.path,
          message: "HTML asset contains an inline <script> block.",
        })
      }
      const csp = getHeaderCaseInsensitive(asset.headers, "content-security-policy") ?? extractMetaCsp(content)
      if (csp === undefined || csp.trim().length === 0) {
        issues.push({
          code: "missing-csp",
          severity: "warn",
          file: asset.path,
          message: "HTML asset has no Content-Security-Policy header or meta tag.",
        })
      } else {
        auditCsp(asset.path, csp, issues)
      }
    }
  }

  return {
    ok: !issues.some((issue) => issue.severity === "error"),
    assetsScanned: assets.length,
    issues,
  }
}
