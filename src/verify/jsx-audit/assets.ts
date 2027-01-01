import type { Expression } from "typescript"
import { unwrapExpr, type TsModule } from "../ast-utils"
import { loadTypeScriptSync } from "../autofix-ast"
import { cssUrls, type AssetUrl } from "./css-urls"
import { assetLocator, AuditResults } from "./findings"
import { lowerHtml, type HtmlElement } from "./html"
import { asciiLower, findSecretTokens, hasJavascriptScheme, isAsciiSpace, javascriptSchemePrefix } from "./languages"
import type { BuiltAsset, BundleSecurityReport } from "./types"

const JAVASCRIPT_MIMES = new Set([
  "application/ecmascript",
  "application/javascript",
  "application/x-ecmascript",
  "application/x-javascript",
  "text/ecmascript",
  "text/javascript",
  "text/javascript1.0",
  "text/javascript1.1",
  "text/javascript1.2",
  "text/javascript1.3",
  "text/javascript1.4",
  "text/javascript1.5",
  "text/jscript",
  "text/livescript",
  "text/x-ecmascript",
  "text/x-javascript",
])
const HTML_URL_FIELDS: Readonly<Record<string, ReadonlySet<string>>> = {
  href: new Set(["a", "area", "base", "link"]),
  src: new Set(["audio", "embed", "frame", "iframe", "img", "input", "script", "source", "track", "video"]),
  action: new Set(["form"]),
  formaction: new Set(["button", "input"]),
  poster: new Set(["video"]),
  cite: new Set(["blockquote", "del", "ins", "q"]),
  data: new Set(["object"]),
  background: new Set(["body", "table", "td", "th"]),
}

const isUrlField = ({ tag, namespace }: HtmlElement, name: string): boolean => {
  if (namespace !== "html") return name === "href" || name === "xlink:href"
  const fields = Object.hasOwn(HTML_URL_FIELDS, name) ? HTML_URL_FIELDS[name] : undefined
  return fields?.has(tag) ?? false
}

const trimAscii = (value: string): string => {
  let start = 0
  let end = value.length
  while (isAsciiSpace(value.charCodeAt(start))) start++
  while (end > start && isAsciiSpace(value.charCodeAt(end - 1))) end--
  return value.slice(start, end)
}

const hasDirective = (policy: string): boolean =>
  policy.split(";").some((raw) => {
    const directive = trimAscii(raw)
    const first = asciiLower(directive.charCodeAt(0))
    return (first >= 97 && first <= 122) || (first >= 48 && first <= 57)
  })

const sourceSetUrls = (value: string): string[] => {
  const urls: string[] = []
  let i = 0
  while (i < value.length) {
    while (isAsciiSpace(value.charCodeAt(i)) || value[i] === ",") i++
    if (i >= value.length) break
    const start = i
    while (i < value.length && !isAsciiSpace(value.charCodeAt(i))) i++
    let end = i
    while (value[end - 1] === ",") end--
    if (end > start) urls.push(value.slice(start, end))
    if (end !== i) continue
    // Skip optional descriptor tokens up to the next top-level comma.
    let depth = 0
    while (i < value.length) {
      const ch = value[i++]
      if (ch === "," && depth === 0) break
      if (ch === "(") depth++
      if (ch === ")" && depth > 0) depth--
    }
  }
  return urls
}

type Locator = ReturnType<typeof assetLocator>

const recordUrl = (results: AuditResults, location: Locator, offset: number, origin: string): void => {
  results.issue({
    ...location(offset),
    severity: "error",
    code: "javascript-url",
    level: "static-ir-proved",
    message: "Built asset contains a javascript: URL.",
    counterexample: `${origin} enters the javascript: scheme after URL-parser normalization.`,
  })
}

const auditHtml = (results: AuditResults, asset: BuiltAsset, location: Locator): readonly AssetUrl[] => {
  const model = lowerHtml(asset.content)
  const headerCsp = Object.entries(asset.headers ?? {}).some(([name, value]) => name.toLowerCase() === "content-security-policy" && hasDirective(value))
  let metaCsp = false
  let cspUnknown = Boolean(model.gap)
  let scriptUnknown = Boolean(model.gap)
  let urlUnknown = Boolean(model.gap)
  let scripts = 0
  let urls = 0
  let badScript = false
  let badUrl = false
  const textOperands: AssetUrl[] = []
  const file = { file: asset.path }
  if (model.gap) {
    const at = location(model.gap.offset)
    results.inconclusive("inline-script", at, model.gap.reason)
    results.inconclusive("javascript-url", at, model.gap.reason)
  }
  for (const element of model.elements) {
    const { tag, offset, inHead, attributes, raw } = element
    if (tag === "meta" && inHead) {
      const httpEquiv = attributes.get("http-equiv")
      const content = attributes.get("content")
      if (content && httpEquiv && (hasDirective(content.value) || content.unresolvedAt !== undefined)) {
        if (httpEquiv.value.toLowerCase() === "content-security-policy" && content.unresolvedAt === undefined) metaCsp = true
        else if (httpEquiv.unresolvedAt !== undefined || (httpEquiv.value.toLowerCase() === "content-security-policy" && content.unresolvedAt !== undefined)) cspUnknown = true
      }
    }
    if (tag === "script" && element.namespace === "html") {
      scripts++
      const type = attributes.get("type")
      if (!attributes.has("src")) {
        const mime = type ? trimAscii(type.value).toLowerCase() : ""
        if (type?.unresolvedAt !== undefined) {
          scriptUnknown = true
          results.inconclusive("inline-script", location(type.offset), "The script type contains an unmodeled named character reference.")
        } else if (mime === "" || mime === "module" || JAVASCRIPT_MIMES.has(mime)) {
          badScript = true
          results.issue({
            ...location(offset),
            severity: "warning",
            code: "inline-script",
            level: "static-ir-proved",
            message: "HTML asset contains an inline <script> block.",
            counterexample: `Active script with ${mime ? `type ${JSON.stringify(mime)}` : "default JavaScript type"} and no src attribute.`,
          })
          if (raw && (results.has("javascript-url") || results.has("leaked-secret"))) {
            const strings = jsStrings(asset.path, asset.content.slice(raw.from, raw.to), raw.from)
            if (strings) textOperands.push(...strings)
            else {
              urlUnknown = true
              results.inconclusive("javascript-url", location(offset), "The inline JavaScript could not be parsed for static string operands.")
            }
          }
        }
      }
    }
    for (const [name, attr] of attributes) {
      if (name === "style") {
        if (attr.unresolvedAt !== undefined) {
          urlUnknown = true
          results.inconclusive("javascript-url", location(attr.offset), "The inline CSS contains an unmodeled named character reference.")
        } else textOperands.push(...cssUrls(attr.value).map(({ value }) => ({ value, offset: attr.offset })))
      }
      const set = (tag === "img" || tag === "source") && name === "srcset"
      if (!set && !isUrlField(element, name)) continue
      urls++
      const values = set ? sourceSetUrls(attr.value) : [attr.value]
      const prefix = attr.unresolvedAt === undefined ? undefined : javascriptSchemePrefix(attr.value.slice(0, attr.unresolvedAt))
      if (attr.unresolvedAt !== undefined && (set || prefix === "prefix")) {
        urlUnknown = true
        results.inconclusive("javascript-url", location(attr.offset), "The URL attribute contains an unmodeled named character reference.")
      } else if (prefix === "accept" || (attr.unresolvedAt === undefined && values.some(hasJavascriptScheme))) {
        badUrl = true
        recordUrl(results, location, attr.offset, `<${tag}> ${name}`)
      }
    }
    if (tag === "style" && raw) textOperands.push(...cssUrls(asset.content.slice(raw.from, raw.to)).map(({ value, offset: i }) => ({ value, offset: raw.from + i })))
  }
  for (const item of textOperands) {
    urls++
    if (!hasJavascriptScheme(item.value)) continue
    badUrl = true
    recordUrl(results, location, item.offset, "Embedded HTML asset operand")
  }
  if (!headerCsp && !metaCsp) {
    if (cspUnknown) results.inconclusive("missing-csp", file, model.gap?.reason ?? "A head CSP declaration contains an unmodeled character reference.")
    else
      results.issue({
        ...file,
        severity: "warning",
        code: "missing-csp",
        level: "static-ir-proved",
        message: "HTML asset has no Content-Security-Policy header or meta tag.",
        counterexample: "No nonempty enforced CSP response header or active head meta policy was present in the provided asset.",
      })
  } else
    results.proved(
      "missing-csp",
      file,
      "An enforced CSP declaration is present in this asset",
      "static-ir-proved",
      headerCsp ? "Checked the supplied response headers case-insensitively." : "Found a nonempty CSP meta policy in the lowered document head."
    )

  if (!badScript && !scriptUnknown)
    results.proved(
      "inline-script",
      file,
      "The document has no active inline JavaScript block",
      "static-ir-proved",
      `Checked ${scripts} active script start tag(s) in the HTML token model.`
    )
  if (!badUrl && !urlUnknown)
    results.proved(
      "javascript-url",
      file,
      "No modeled HTML URL attribute or embedded asset operand has a javascript: scheme",
      "static-ir-proved",
      `Checked ${urls} effective URL attribute(s) and embedded operand(s) with the URL-scheme automaton.`
    )
  return textOperands
}

const staticText = (ts: TsModule, expression: Expression, depth = 0): string | undefined => {
  if (depth > 64) return undefined
  const node = unwrapExpr(ts, expression)
  if (ts.isStringLiteralLike(node)) return node.text
  if (ts.isTemplateExpression(node)) {
    let result = node.head.text
    for (const span of node.templateSpans) {
      const text = staticText(ts, span.expression, depth + 1)
      if (text === undefined) return undefined
      result += text + span.literal.text
    }
    return result
  }
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    const left = staticText(ts, node.left, depth + 1)
    const right = staticText(ts, node.right, depth + 1)
    return left !== undefined && right !== undefined ? left + right : undefined
  }
  return undefined
}

const jsStrings = (path: string, content: string, offset = 0): readonly AssetUrl[] | undefined => {
  const ts = loadTypeScriptSync()
  if (!ts) return undefined
  const source = ts.createSourceFile(path, content, ts.ScriptTarget.ES2024, true, ts.ScriptKind.JS)
  if ((source as typeof source & { readonly parseDiagnostics: readonly unknown[] }).parseDiagnostics.length) return undefined
  const strings: AssetUrl[] = []
  const visit = (node: import("typescript").Node): void => {
    if (ts.isStringLiteralLike(node) || ts.isBinaryExpression(node) || ts.isTemplateExpression(node)) {
      const value = staticText(ts, node)
      if (value !== undefined) {
        strings.push({ value, offset: offset + node.getStart(source) })
        return
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return strings
}

const auditTextAsset = (results: AuditResults, asset: BuiltAsset, location: Locator, fileKind: "css" | "js"): readonly AssetUrl[] => {
  const subject = { file: asset.path }
  const values = fileKind === "css" ? cssUrls(asset.content) : jsStrings(asset.path, asset.content)
  if (!values) {
    results.inconclusive("javascript-url", subject, "The built JavaScript could not be parsed for static string operands.")
    return []
  }
  const origin = fileKind === "css" ? "CSS URL operand" : "Static JavaScript string"
  const offending = values.find(({ value }) => hasJavascriptScheme(value))
  if (offending) recordUrl(results, location, offending.offset, origin)
  else
    results.proved(
      "javascript-url",
      subject,
      `No ${origin.toLowerCase()} has a javascript: scheme`,
      "static-ir-proved",
      `Checked ${values.length} ${origin.toLowerCase()}(s) with the URL-scheme automaton.`
    )
  return values
}

/** Check asset token languages and the active HTML elements in each supplied asset. */
export const auditBundleSecurity = (assets: readonly BuiltAsset[], enabledRuleIds?: ReadonlySet<string>): BundleSecurityReport => {
  const results = new AuditResults(enabledRuleIds)
  for (const asset of assets) {
    const ext = asset.path.slice(asset.path.lastIndexOf(".") + 1).toLowerCase()
    const location = assetLocator(asset.path, asset.content)
    let decoded: readonly AssetUrl[] = []
    if (ext === "html" || ext === "htm") decoded = auditHtml(results, asset, location)
    else if (ext === "css" || ext === "js" || ext === "mjs" || ext === "cjs") decoded = auditTextAsset(results, asset, location, ext === "css" ? "css" : "js")
    if (!results.has("leaked-secret")) continue
    const matches = new Map(findSecretTokens(asset.content).map((match) => [match.name, match.offset]))
    for (const { value, offset } of decoded) {
      for (const token of findSecretTokens(value)) if (!matches.has(token.name)) matches.set(token.name, offset)
    }
    for (const [name, offset] of matches) {
      results.issue({
        ...location(offset),
        severity: "error",
        code: "leaked-secret",
        level: "static-ir-proved",
        message: `Potential ${name} found in built asset.`,
        counterexample: `The asset contains a token accepted by the ${name} language.`,
      })
    }
    if (matches.size === 0)
      results.proved(
        "leaked-secret",
        { file: asset.path },
        "No token in the configured secret languages was found",
        "static-ir-proved",
        `Checked ${asset.content.length} raw UTF-16 code units and ${decoded.length} decoded static value(s).`
      )
  }
  if (assets.length > 0)
    results.boundary({
      surface: "Built assets",
      reason: "Checks cover the recognized HTML token context, CSS URL operands, static JavaScript string values, CSP declaration presence, and the three secret token languages.",
      mitigation: "Analyze runtime URL construction, verify policy enforcement, and use secret scanners for other credential formats.",
    })
  return { ok: results.ok, assetsScanned: assets.length, issues: results.issues, ...results.evidence() }
}
