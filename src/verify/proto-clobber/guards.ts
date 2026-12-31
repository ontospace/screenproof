// lemmascript-exempt(io-adapter): P23 prototype pollution guard extraction, hasOwn helpers, and SMT-LIB2 query builder.

export type TsModule = typeof import("typescript")

export const DANGEROUS_KEYS = ["__proto__", "constructor", "prototype"] as const

export const SENSITIVE_SINKS = new Set(["innerHTML", "outerHTML", "insertAdjacentHTML", "eval", "Function", "src", "href", "fetch"])

export const SAFE_GLOBALS = new Set([
  "console",
  "Math",
  "JSON",
  "Object",
  "Array",
  "Map",
  "Set",
  "WeakMap",
  "WeakSet",
  "Date",
  "Number",
  "String",
  "Boolean",
  "Symbol",
  "BigInt",
  "Error",
  "Promise",
  "RegExp",
  "Reflect",
  "Proxy",
  "URL",
  "URLSearchParams",
  "Uint8Array",
  "encodeURIComponent",
  "decodeURIComponent",
  "parseInt",
  "parseFloat",
  "isNaN",
  "isFinite",
  "setTimeout",
  "clearTimeout",
  "setInterval",
  "clearInterval",
  "requestAnimationFrame",
  "addEventListener",
  "removeEventListener",
  "location",
  "history",
  "navigator",
  "document",
  "window",
  "globalThis",
  "fetch",
  "localStorage",
  "sessionStorage",
  "crypto",
  "trustedTypes",
  "performance",
])

/** Return the 1-indexed line number for an AST offset. */
export const lineOf = (sf: import("typescript").SourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

/** Extract literal string members from an array literal or `new Set([...])` expression. */
export const extractStringSetValues = (ts: TsModule, expr: import("typescript").Expression): Set<string> => {
  const out = new Set<string>()
  if (ts.isArrayLiteralExpression(expr)) {
    for (const el of expr.elements) {
      if (ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el)) out.add(el.text)
    }
  } else if (ts.isNewExpression(expr) && ts.isIdentifier(expr.expression) && expr.expression.text === "Set") {
    const arg0 = expr.arguments?.[0]
    if (arg0 !== undefined && ts.isArrayLiteralExpression(arg0)) {
      for (const el of arg0.elements) {
        if (ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el)) out.add(el.text)
      }
    }
  }
  return out
}

/** Collect key literals guaranteed excluded from `keyName` when `cond` holds (with optional negation). */
export const collectExcludedKeysFromCond = (
  ts: TsModule,
  sf: import("typescript").SourceFile,
  cond: import("typescript").Expression,
  keyName: string,
  negated: boolean,
  constSets: ReadonlyMap<string, ReadonlySet<string>>
): Set<string> => {
  const excluded = new Set<string>()
  if (ts.isParenthesizedExpression(cond)) {
    return collectExcludedKeysFromCond(ts, sf, cond.expression, keyName, negated, constSets)
  }
  if (ts.isPrefixUnaryExpression(cond) && cond.operator === ts.SyntaxKind.ExclamationToken) {
    return collectExcludedKeysFromCond(ts, sf, cond.operand, keyName, !negated, constSets)
  }
  if (ts.isBinaryExpression(cond)) {
    const op = cond.operatorToken.kind
    if (!negated && op === ts.SyntaxKind.AmpersandAmpersandToken) {
      for (const k of collectExcludedKeysFromCond(ts, sf, cond.left, keyName, false, constSets)) excluded.add(k)
      for (const k of collectExcludedKeysFromCond(ts, sf, cond.right, keyName, false, constSets)) excluded.add(k)
      return excluded
    }
    if (negated && op === ts.SyntaxKind.BarBarToken) {
      for (const k of collectExcludedKeysFromCond(ts, sf, cond.left, keyName, true, constSets)) excluded.add(k)
      for (const k of collectExcludedKeysFromCond(ts, sf, cond.right, keyName, true, constSets)) excluded.add(k)
      return excluded
    }
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
    if ((!negated && isNeq) || (negated && isEq)) {
      if (cond.left.getText(sf) === keyName && ts.isStringLiteral(cond.right)) excluded.add(cond.right.text)
      if (cond.right.getText(sf) === keyName && ts.isStringLiteral(cond.left)) excluded.add(cond.left.text)
    }
  }
  if (negated && ts.isCallExpression(cond) && ts.isPropertyAccessExpression(cond.expression)) {
    const method = cond.expression.name.text
    const arg0 = cond.arguments[0]
    if ((method === "includes" || method === "has") && arg0 !== undefined && arg0.getText(sf) === keyName) {
      const recv = cond.expression.expression
      const vals = ts.isIdentifier(recv) ? constSets.get(recv.text) : extractStringSetValues(ts, recv)
      if (vals !== undefined) {
        for (const k of vals) excluded.add(k)
      }
    }
  }
  return excluded
}

/** Extract `obj::key` pairs guarded by `Object.hasOwn` or `hasOwnProperty.call` inside a condition. */
export const collectHasOwnPairs = (ts: TsModule, sf: import("typescript").SourceFile, cond: import("typescript").Expression, out: Set<string>): void => {
  if (ts.isParenthesizedExpression(cond)) {
    collectHasOwnPairs(ts, sf, cond.expression, out)
    return
  }
  if (ts.isBinaryExpression(cond) && cond.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    collectHasOwnPairs(ts, sf, cond.left, out)
    collectHasOwnPairs(ts, sf, cond.right, out)
    return
  }
  if (ts.isCallExpression(cond)) {
    const name = cond.expression.getText(sf)
    if (name === "Object.hasOwn" || name === "Object.prototype.hasOwnProperty.call") {
      const a0 = cond.arguments[0]?.getText(sf)
      const a1 = cond.arguments[1]?.getText(sf)
      if (a0 !== undefined && a1 !== undefined) out.add(`${a0}::${a1}`)
    }
  }
}

/** Escape double quotes as `""` for SMT-LIB2 string literals. */
export const escapeSmtString = (s: string): string => s.replace(/"/g, '""')

/** Emit an SMT-LIB2 query checking whether `excluded` blocks all three dangerous prototype keys. */
export const buildGuardSmt2 = (excluded: ReadonlySet<string>): string => {
  const guardClauses = [...excluded].map((k) => `(not (= k "${escapeSmtString(k)}"))`)
  const guard = guardClauses.length > 0 ? `(and ${guardClauses.join(" ")})` : "true"
  return [
    "; Screenproof P23 prototype pollution guard dominance check",
    "(set-logic ALL)",
    "(declare-const k String)",
    `(assert ${guard})`,
    `(assert (or (= k "__proto__") (= k "constructor") (= k "prototype")))`,
    "(check-sat)",
  ].join("\n")
}

const DISJOINT_KEY_CHAR_RE = /[/:.#\- \t]/

const isPrefixSafeLiteral = (text: string): boolean => text.length > 0 && (DISJOINT_KEY_CHAR_RE.test(text) || DANGEROUS_KEYS.every((k) => !k.startsWith(text)))

const isSuffixSafeLiteral = (text: string): boolean => text.length > 0 && (DISJOINT_KEY_CHAR_RE.test(text) || DANGEROUS_KEYS.every((k) => !k.endsWith(text)))

const unwrapIndexExpr = (ts: TsModule, expr: import("typescript").Expression): import("typescript").Expression => {
  if (ts.isNonNullExpression(expr) || ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr)) return unwrapIndexExpr(ts, expr.expression)
  return expr
}

/** Return true for numeric indices, array/typed-array indices, or constant/disjoint string property keys. */
export const isSafeIndexExpr = (ts: TsModule, rawExpr: import("typescript").Expression, numericIds?: ReadonlySet<string>): boolean => {
  const expr = unwrapIndexExpr(ts, rawExpr)
  if (ts.isNumericLiteral(expr)) return true
  if (ts.isStringLiteral(expr)) return !DANGEROUS_KEYS.includes(expr.text as (typeof DANGEROUS_KEYS)[number])
  if (ts.isIdentifier(expr) && numericIds?.has(expr.text) === true) return true
  if (ts.isPrefixUnaryExpression(expr) && ts.isNumericLiteral(expr.operand)) return true
  if (ts.isTemplateExpression(expr)) {
    if (isPrefixSafeLiteral(expr.head.text)) return true
    if (expr.templateSpans.some((sp) => isSuffixSafeLiteral(sp.literal.text))) return true
  }
  if (ts.isBinaryExpression(expr)) {
    const op = expr.operatorToken.kind
    if (op === ts.SyntaxKind.MinusToken || op === ts.SyntaxKind.AsteriskToken || op === ts.SyntaxKind.SlashToken || op === ts.SyntaxKind.PercentToken) {
      return true
    }
    if (op === ts.SyntaxKind.PlusToken) {
      if (ts.isStringLiteral(expr.left) && isPrefixSafeLiteral(expr.left.text)) return true
      if (ts.isStringLiteral(expr.right) && isSuffixSafeLiteral(expr.right.text)) return true
      if (ts.isNumericLiteral(expr.left) || ts.isNumericLiteral(expr.right)) return true
      if (ts.isIdentifier(expr.left) && numericIds?.has(expr.left.text) === true && ts.isIdentifier(expr.right) && numericIds?.has(expr.right.text) === true) {
        return true
      }
    }
  }
  return false
}

const TYPED_ARRAY_RE =
  /^new\s+(?:Array|Uint8Array|Uint8ClampedArray|Int8Array|Uint16Array|Int16Array|Uint32Array|Int32Array|Float32Array|Float64Array|BigInt64Array|BigUint64Array)\b/

/** Return true if an initializer expression creates a null-prototype object, `Map`, array, or TypedArray. */
export const isSafeContainerInit = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").Expression): boolean => {
  if (ts.isArrayLiteralExpression(expr)) return true
  const txt = expr.getText(sf)
  return /^Object\.create\(\s*null\s*\)/.test(txt) || /^new\s+Map\b/.test(txt) || TYPED_ARRAY_RE.test(txt)
}

/** Collect identifiers initialized with `Object.create(null)` or `new Map(...)`. */
export const collectSafeContainers = (ts: TsModule, sf: import("typescript").SourceFile): Set<string> => {
  const safe = new Set<string>()
  const visit = (node: import("typescript").Node): void => {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
      if (isSafeContainerInit(ts, sf, node.initializer)) safe.add(node.name.text)
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return safe
}
