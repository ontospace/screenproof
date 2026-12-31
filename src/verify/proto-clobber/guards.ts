// lemmascript-exempt(io-adapter): P23 prototype pollution guard extraction, hasOwn helpers, numeric/container checks, and SMT-LIB2 query builder.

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

const SAFE_ARRAY_TYPE_RE =
  /^(?:Array|ReadonlyArray|ArrayLike|Buffer|Uint8Array|Uint8ClampedArray|Int8Array|Uint16Array|Int16Array|Uint32Array|Int32Array|Float32Array|Float64Array|BigInt64Array|BigUint64Array|Map|Set|WeakMap|WeakSet)$/

const SAFE_ARRAY_CTOR_RE =
  /^new\s+(?:Array|Buffer|Uint8Array|Uint8ClampedArray|Int8Array|Uint16Array|Int16Array|Uint32Array|Int32Array|Float32Array|Float64Array|BigInt64Array|BigUint64Array|Map|Set|WeakMap|WeakSet)\b/

/** Return the 1-indexed line number for an AST offset. */
export const lineOf = (sf: import("typescript").SourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

/** Return true when `excluded` deterministically blocks all three dangerous prototype keys. */
export const blocksAllDangerousKeys = (excluded: ReadonlySet<string>): boolean => DANGEROUS_KEYS.every((k) => excluded.has(k))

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
  if (ts.isParenthesizedExpression(cond)) return collectExcludedKeysFromCond(ts, sf, cond.expression, keyName, negated, constSets)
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
export const collectHasOwnPairs = (ts: TsModule, sf: import("typescript").SourceFile, cond: import("typescript").Expression, out: Set<string>, negated = false): void => {
  if (ts.isParenthesizedExpression(cond)) {
    collectHasOwnPairs(ts, sf, cond.expression, out, negated)
    return
  }
  if (ts.isPrefixUnaryExpression(cond) && cond.operator === ts.SyntaxKind.ExclamationToken) {
    collectHasOwnPairs(ts, sf, cond.operand, out, !negated)
    return
  }
  if (ts.isBinaryExpression(cond) && !negated && cond.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    collectHasOwnPairs(ts, sf, cond.left, out, false)
    collectHasOwnPairs(ts, sf, cond.right, out, false)
    return
  }
  if (!negated && ts.isCallExpression(cond)) {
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

const unwrapExpr = (ts: TsModule, expr: import("typescript").Expression): import("typescript").Expression => {
  if (ts.isNonNullExpression(expr) || ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isSatisfiesExpression(expr)) {
    return unwrapExpr(ts, expr.expression)
  }
  return expr
}

/** Return true if a TypeNode represents a `number` type. */
export const isNumericTypeNode = (ts: TsModule, t: import("typescript").TypeNode | undefined): boolean => t !== undefined && t.kind === ts.SyntaxKind.NumberKeyword

/** Return true if a TypeNode represents an Array, TypedArray, Buffer, Map, or Set (including nullable unions). */
export const isSafeArrayOrMapType = (ts: TsModule, t: import("typescript").TypeNode | undefined): boolean => {
  if (t === undefined) return false
  if (ts.isParenthesizedTypeNode(t)) return isSafeArrayOrMapType(ts, t.type)
  if (ts.isUnionTypeNode(t)) {
    const nonNull = t.types.filter(
      (m) => m.kind !== ts.SyntaxKind.UndefinedKeyword && m.kind !== ts.SyntaxKind.NullKeyword && !(ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword)
    )
    return nonNull.length > 0 && nonNull.every((m) => isSafeArrayOrMapType(ts, m))
  }
  if (ts.isTypeOperatorNode(t)) return isSafeArrayOrMapType(ts, t.type)
  if (ts.isArrayTypeNode(t) || ts.isTupleTypeNode(t)) return true
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) return SAFE_ARRAY_TYPE_RE.test(t.typeName.text)
  return false
}

/** Return true if an expression statically evaluates to a number. */
export const isNumericExpr = (ts: TsModule, rawExpr: import("typescript").Expression, numericIds?: ReadonlySet<string>, numericFns?: ReadonlySet<string>): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isNumericLiteral(expr)) return true
  if (ts.isIdentifier(expr)) return numericIds?.has(expr.text) === true
  if (ts.isPrefixUnaryExpression(expr)) {
    const op = expr.operator
    if (op === ts.SyntaxKind.PlusToken || op === ts.SyntaxKind.MinusToken || op === ts.SyntaxKind.TildeToken) {
      return isNumericExpr(ts, expr.operand, numericIds, numericFns)
    }
  }
  if (ts.isBinaryExpression(expr)) {
    const op = expr.operatorToken.kind
    if (
      op === ts.SyntaxKind.MinusToken ||
      op === ts.SyntaxKind.AsteriskToken ||
      op === ts.SyntaxKind.SlashToken ||
      op === ts.SyntaxKind.PercentToken ||
      op === ts.SyntaxKind.AsteriskAsteriskToken ||
      op === ts.SyntaxKind.BarToken ||
      op === ts.SyntaxKind.AmpersandToken ||
      op === ts.SyntaxKind.CaretToken ||
      op === ts.SyntaxKind.LessThanLessThanToken ||
      op === ts.SyntaxKind.GreaterThanGreaterThanToken ||
      op === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken
    ) {
      return true
    }
    if (op === ts.SyntaxKind.PlusToken) {
      return isNumericExpr(ts, expr.left, numericIds, numericFns) && isNumericExpr(ts, expr.right, numericIds, numericFns)
    }
  }
  if (ts.isPropertyAccessExpression(expr) && (expr.name.text === "length" || expr.name.text === "size" || expr.name.text === "byteLength")) {
    return true
  }
  if (ts.isCallExpression(expr)) {
    if (ts.isIdentifier(expr.expression)) {
      const name = expr.expression.text
      if (name === "parseInt" || name === "parseFloat" || name === "Number" || numericFns?.has(name) === true) return true
    } else if (ts.isPropertyAccessExpression(expr.expression)) {
      const m = expr.expression.name.text
      if (ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Math") return true
      if (m === "charCodeAt" || m === "codePointAt" || m === "indexOf" || m === "lastIndexOf") return true
    }
  }
  if (ts.isConditionalExpression(expr)) {
    return isNumericExpr(ts, expr.whenTrue, numericIds, numericFns) && isNumericExpr(ts, expr.whenFalse, numericIds, numericFns)
  }
  return false
}

/** Return true for numeric indices, array/typed-array indices, or constant/disjoint string property keys. */
export const isSafeIndexExpr = (ts: TsModule, rawExpr: import("typescript").Expression, numericIds?: ReadonlySet<string>, numericFns?: ReadonlySet<string>): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isStringLiteral(expr)) return !DANGEROUS_KEYS.includes(expr.text as (typeof DANGEROUS_KEYS)[number])
  if (isNumericExpr(ts, expr, numericIds, numericFns)) return true
  if (ts.isTemplateExpression(expr)) {
    if (isPrefixSafeLiteral(expr.head.text)) return true
    if (expr.templateSpans.some((sp) => isSuffixSafeLiteral(sp.literal.text))) return true
  }
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    if (ts.isStringLiteral(expr.left) && isPrefixSafeLiteral(expr.left.text)) return true
    if (ts.isStringLiteral(expr.right) && isSuffixSafeLiteral(expr.right.text)) return true
  }
  if (ts.isConditionalExpression(expr)) {
    return isSafeIndexExpr(ts, expr.whenTrue, numericIds, numericFns) && isSafeIndexExpr(ts, expr.whenFalse, numericIds, numericFns)
  }
  return false
}

/** Return true if an initializer expression creates a null-prototype object, `Map`, `Set`, array, or TypedArray. */
export const isSafeContainerInit = (ts: TsModule, sf: import("typescript").SourceFile, rawExpr: import("typescript").Expression): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isArrayLiteralExpression(expr)) return true
  if (ts.isConditionalExpression(expr)) {
    const tOk = isSafeContainerInit(ts, sf, expr.whenTrue) || expr.whenTrue.kind === ts.SyntaxKind.UndefinedKeyword || expr.whenTrue.kind === ts.SyntaxKind.NullKeyword
    const fOk = isSafeContainerInit(ts, sf, expr.whenFalse) || expr.whenFalse.kind === ts.SyntaxKind.UndefinedKeyword || expr.whenFalse.kind === ts.SyntaxKind.NullKeyword
    return (isSafeContainerInit(ts, sf, expr.whenTrue) || isSafeContainerInit(ts, sf, expr.whenFalse)) && tOk && fOk
  }
  if (ts.isCallExpression(expr)) {
    if (ts.isPropertyAccessExpression(expr.expression)) {
      const m = expr.expression.name.text
      if (m === "slice" || m === "map" || m === "filter" || m === "fill" || m === "concat" || m === "flat" || m === "flatMap") return true
      if (ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Array" && m === "from") return true
      if (ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Object" && m === "create") {
        return expr.arguments[0]?.kind === ts.SyntaxKind.NullKeyword
      }
      if (ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Buffer" && (m === "alloc" || m === "from" || m === "allocUnsafe")) return true
    }
  }
  const txt = expr.getText(sf)
  return /^Object\.create\(\s*null\s*\)/.test(txt) || SAFE_ARRAY_CTOR_RE.test(txt)
}

/** Collect identifiers initialized with `Object.create(null)`, `Map`, `Set`, arrays, or TypedArrays. */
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
