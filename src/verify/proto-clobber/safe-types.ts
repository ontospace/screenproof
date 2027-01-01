// Numeric type, index, and safe container initializer checks for prototype-pollution analysis.
import { unwrapExpr } from "../ast-utils"
import type { TsModule } from "./guards"

const DANGEROUS_KEYS = ["__proto__", "constructor", "prototype"] as const

const SAFE_ARRAY_TYPE_RE =
  /^(?:Array|ReadonlyArray|ArrayLike|Buffer|Uint8Array|Uint8ClampedArray|Int8Array|Uint16Array|Int16Array|Uint32Array|Int32Array|Float32Array|Float64Array|BigInt64Array|BigUint64Array|Map|Set|WeakMap|WeakSet)$/

const SAFE_ARRAY_CTOR_NAMES = new Set(
  "Array Buffer Uint8Array Uint8ClampedArray Int8Array Uint16Array Int16Array Uint32Array Int32Array Float32Array Float64Array BigInt64Array BigUint64Array Map Set WeakMap WeakSet".split(
    " "
  )
)

const DISJOINT_KEY_CHAR_RE = /[/:.#\- \t0-9]/
const NON_PROTO_KEY_CHAR_RE = /[/:.#\- \t0-9A-Z]/

const isPrefixSafeLiteral = (text: string): boolean => text.length > 0 && (DISJOINT_KEY_CHAR_RE.test(text) || DANGEROUS_KEYS.every((k) => !k.startsWith(text)))
const isSuffixSafeLiteral = (text: string): boolean => text.length > 0 && (DISJOINT_KEY_CHAR_RE.test(text) || DANGEROUS_KEYS.every((k) => !k.endsWith(text)))

const NUMERIC_ARRAY_TYPE_RE = /^(?:Uint8Array|Uint8ClampedArray|Int8Array|Uint16Array|Int16Array|Uint32Array|Int32Array|Float32Array|Float64Array|BigInt64Array|BigUint64Array)$/

/** Return true if a TypeNode represents a `number[]`, `readonly number[]`, `Array<number>`, or numeric TypedArray. */
export const isNumericArrayTypeNode = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined): boolean => {
  if (t === undefined) return false
  if (ts.isParenthesizedTypeNode(t)) return isNumericArrayTypeNode(ts, t.type)
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return isNumericArrayTypeNode(ts, t.type)
  if (ts.isUnionTypeNode(t)) {
    const nn = t.types.filter((m) => !isNullTypeNode(ts, m))
    return nn.length > 0 && nn.every((m) => isNumericArrayTypeNode(ts, m))
  }
  if (ts.isArrayTypeNode(t)) return isNumericTypeNode(ts, t.elementType)
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) {
    if (NUMERIC_ARRAY_TYPE_RE.test(t.typeName.text)) return true
    if (t.typeName.text === "Array" || t.typeName.text === "ReadonlyArray") return isNumericTypeNode(ts, t.typeArguments?.[0])
  }
  return false
}

/** Return true if indexing into a value of type `t` produces a safe array/TypedArray/Map/Set container (e.g. `Cell[][]`). */
export const isSafeContainerElemType = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined, sa?: ReadonlySet<string>): boolean => {
  if (t === undefined) return false
  if (ts.isParenthesizedTypeNode(t)) return isSafeContainerElemType(ts, t.type, sa)
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return isSafeContainerElemType(ts, t.type, sa)
  if (ts.isUnionTypeNode(t)) {
    const nn = t.types.filter((m) => !isNullTypeNode(ts, m))
    return nn.length > 0 && nn.every((m) => isSafeContainerElemType(ts, m, sa))
  }
  if (ts.isArrayTypeNode(t)) return isSafeArrayOrMapType(ts, t.elementType, sa)
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && (t.typeName.text === "Array" || t.typeName.text === "ReadonlyArray")) {
    return isSafeArrayOrMapType(ts, t.typeArguments?.[0], sa)
  }
  return false
}

/** Return true if `rawExpr` calls a verified disjoint-concat helper with a string literal that cannot form a prototype key. */
export const isSafeLiteralPrefixCall = (ts: TsModule, rawExpr: import("../../lang/ts").Expression, safePrefixFns?: ReadonlySet<string>): boolean => {
  if (safePrefixFns === undefined || safePrefixFns.size === 0) return false
  const expr = unwrapExpr(ts, rawExpr)
  if (!ts.isCallExpression(expr) || !ts.isIdentifier(expr.expression) || !safePrefixFns.has(expr.expression.text)) return false
  const arg0 = expr.arguments[0]
  if (arg0 === undefined) return false
  const lit = unwrapExpr(ts, arg0)
  return (ts.isStringLiteral(lit) || ts.isNoSubstitutionTemplateLiteral(lit)) && lit.text.length > 0 && NON_PROTO_KEY_CHAR_RE.test(lit.text)
}

/** Unwrap nullable unions and return the named `TypeReferenceNode` identifier if unique. */
export const unwrapSingleTypeRefName = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined): string | undefined => {
  if (t === undefined) return undefined
  if (ts.isParenthesizedTypeNode(t)) return unwrapSingleTypeRefName(ts, t.type)
  if (ts.isUnionTypeNode(t)) {
    const nn = t.types.filter((m) => !isNullTypeNode(ts, m))
    return nn.length === 1 ? unwrapSingleTypeRefName(ts, nn[0]) : undefined
  }
  return ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) ? t.typeName.text : undefined
}

const flattenPlusTerms = (ts: TsModule, expr: import("../../lang/ts").Expression, out: import("../../lang/ts").Expression[] = []): import("../../lang/ts").Expression[] => {
  const inner = unwrapExpr(ts, expr)
  if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    flattenPlusTerms(ts, inner.left, out)
    flattenPlusTerms(ts, inner.right, out)
  } else {
    out.push(inner)
  }
  return out
}

const isSafeConcatChain = (ts: TsModule, expr: import("../../lang/ts").BinaryExpression, numericIds?: ReadonlySet<string>, numericFns?: ReadonlySet<string>): boolean => {
  const terms = flattenPlusTerms(ts, expr)
  if (terms.length < 2) return false
  let hasUnderscore = false
  let hasNumeric = false
  for (const t of terms) {
    if (ts.isStringLiteral(t)) {
      if (DISJOINT_KEY_CHAR_RE.test(t.text)) return true
      if (t.text === "_") hasUnderscore = true
    } else if (isNumericExpr(ts, t, numericIds, numericFns)) {
      hasNumeric = true
    }
  }
  if (hasUnderscore && hasNumeric) return true
  if (ts.isStringLiteral(terms[0]!) && isPrefixSafeLiteral(terms[0]!.text)) return true
  const last = terms[terms.length - 1]!
  if (ts.isStringLiteral(last) && isSuffixSafeLiteral(last.text)) return true
  return false
}

/** Return true if a TypeNode represents a `number` or numeric literal (or union of numeric literals like `0 | 1`). */
export const isNumericTypeNode = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined): boolean => {
  if (t === undefined) return false
  if (t.kind === ts.SyntaxKind.NumberKeyword) return true
  if (ts.isParenthesizedTypeNode(t)) return isNumericTypeNode(ts, t.type)
  if (ts.isUnionTypeNode(t)) return t.types.length > 0 && t.types.every((m) => isNumericTypeNode(ts, m))
  if (ts.isLiteralTypeNode(t)) {
    const lit = t.literal
    if (ts.isNumericLiteral(lit)) return true
    return ts.isPrefixUnaryExpression(lit) && (lit.operator === ts.SyntaxKind.MinusToken || lit.operator === ts.SyntaxKind.PlusToken) && ts.isNumericLiteral(lit.operand)
  }
  return false
}

/** Return true if a TypeNode represents `symbol` or `unique symbol`. */
export const isSymbolTypeNode = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined): boolean => {
  if (t === undefined) return false
  if (ts.isParenthesizedTypeNode(t)) return isSymbolTypeNode(ts, t.type)
  if (t.kind === ts.SyntaxKind.SymbolKeyword) return true
  return ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.UniqueKeyword && t.type.kind === ts.SyntaxKind.SymbolKeyword
}

/** Return true if an expression creates a Symbol (`Symbol(...)`, `Symbol.for(...)`, or `Symbol.<wellKnown>`). */
export const isSymbolExpr = (ts: TsModule, rawExpr: import("../../lang/ts").Expression): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isCallExpression(expr)) {
    if (ts.isIdentifier(expr.expression)) return expr.expression.text === "Symbol"
    return ts.isPropertyAccessExpression(expr.expression) && ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Symbol"
  }
  return ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression) && expr.expression.text === "Symbol"
}

/** Return true if a string literal (or conditional of safe string literals) initializer is safe (not `__proto__`, `constructor`, or `prototype`). */
export const isSafeStringLiteralInit = (ts: TsModule, rawExpr: import("../../lang/ts").Expression): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isConditionalExpression(expr)) return isSafeStringLiteralInit(ts, expr.whenTrue) && isSafeStringLiteralInit(ts, expr.whenFalse)
  return (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) && !DANGEROUS_KEYS.includes(expr.text as (typeof DANGEROUS_KEYS)[number])
}

/** Return true if a TypeNode is a React ref holding an array or safe container (`MutableRefObject<T[]>`, `RefObject<T[]>`). */
export const isRefArrayTypeNode = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined, sa?: ReadonlySet<string>): boolean => {
  if (t === undefined || !ts.isTypeReferenceNode(t) || !ts.isIdentifier(t.typeName)) return false
  if (t.typeName.text !== "RefObject" && t.typeName.text !== "MutableRefObject") return false
  const arg0 = t.typeArguments?.[0]
  return arg0 !== undefined && isSafeArrayOrMapType(ts, arg0, sa)
}

/** Return true if an initializer is `useRef<T[]>(...)` or `useRef([])`. */
export const isUseRefArrayInit = (ts: TsModule, rawExpr: import("../../lang/ts").Expression, sa?: ReadonlySet<string>): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (!ts.isCallExpression(expr)) return false
  const isUseRef =
    (ts.isIdentifier(expr.expression) && expr.expression.text === "useRef") || (ts.isPropertyAccessExpression(expr.expression) && expr.expression.name.text === "useRef")
  if (!isUseRef) return false
  if (expr.typeArguments?.[0] !== undefined && isSafeArrayOrMapType(ts, expr.typeArguments[0], sa)) return true
  const arg0 = expr.arguments[0]
  return arg0 !== undefined && isSafeArrayLiteralOrNew(ts, arg0)
}

const isSafeArrayLiteralOrNew = (ts: TsModule, rawExpr: import("../../lang/ts").Expression): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isArrayLiteralExpression(expr)) return true
  return ts.isNewExpression(expr) && ts.isIdentifier(expr.expression) && SAFE_ARRAY_CTOR_NAMES.has(expr.expression.text)
}

const isNullTypeNode = (ts: TsModule, m: import("../../lang/ts").TypeNode): boolean =>
  m.kind === ts.SyntaxKind.UndefinedKeyword || m.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword)

const isSafeNonUnionType = (ts: TsModule, t: import("../../lang/ts").TypeNode, sa?: ReadonlySet<string>): boolean =>
  ts.isTypeOperatorNode(t)
    ? isSafeArrayOrMapType(ts, t.type, sa)
    : ts.isArrayTypeNode(t) ||
      ts.isTupleTypeNode(t) ||
      (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && (SAFE_ARRAY_TYPE_RE.test(t.typeName.text) || sa?.has(t.typeName.text) === true))

const isSafeUnionType = (ts: TsModule, t: import("../../lang/ts").UnionTypeNode, sa?: ReadonlySet<string>): boolean => {
  const nn = t.types.filter((m) => !isNullTypeNode(ts, m))
  return nn.length > 0 && nn.every((m) => isSafeArrayOrMapType(ts, m, sa))
}

export const isSafeArrayOrMapType = (ts: TsModule, t: import("../../lang/ts").TypeNode | undefined, sa?: ReadonlySet<string>): boolean =>
  t === undefined
    ? false
    : ts.isParenthesizedTypeNode(t)
      ? isSafeArrayOrMapType(ts, t.type, sa)
      : ts.isUnionTypeNode(t)
        ? isSafeUnionType(ts, t, sa)
        : isSafeNonUnionType(ts, t, sa)

/** Return true if an expression statically evaluates to a number. */
export const isNumericExpr = (
  ts: TsModule,
  rawExpr: import("../../lang/ts").Expression,
  numericIds?: ReadonlySet<string>,
  numericFns?: ReadonlySet<string>,
  isNumericMember?: (e: import("../../lang/ts").Expression) => boolean
): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isNumericLiteral(expr)) return true
  if (ts.isIdentifier(expr)) return numericIds?.has(expr.text) === true
  if (ts.isPropertyAccessExpression(expr) && isNumericMember?.(expr) === true) return true
  if (ts.isPrefixUnaryExpression(expr)) {
    const op = expr.operator
    if (
      op === ts.SyntaxKind.PlusToken ||
      op === ts.SyntaxKind.MinusToken ||
      op === ts.SyntaxKind.TildeToken ||
      op === ts.SyntaxKind.PlusPlusToken ||
      op === ts.SyntaxKind.MinusMinusToken
    ) {
      return isNumericExpr(ts, expr.operand, numericIds, numericFns, isNumericMember)
    }
  }
  if (ts.isPostfixUnaryExpression(expr) && (expr.operator === ts.SyntaxKind.PlusPlusToken || expr.operator === ts.SyntaxKind.MinusMinusToken)) {
    return isNumericExpr(ts, expr.operand, numericIds, numericFns, isNumericMember)
  }
  if (ts.isBinaryExpression(expr)) {
    const op = expr.operatorToken.kind
    if (op === ts.SyntaxKind.PlusToken)
      return isNumericExpr(ts, expr.left, numericIds, numericFns, isNumericMember) && isNumericExpr(ts, expr.right, numericIds, numericFns, isNumericMember)
    if (op === ts.SyntaxKind.QuestionQuestionToken) return isNumericExpr(ts, expr.right, numericIds, numericFns, isNumericMember)
    return (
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
    )
  }
  if (ts.isPropertyAccessExpression(expr) && (expr.name.text === "length" || expr.name.text === "size" || expr.name.text === "byteLength")) {
    return true
  }
  if (ts.isCallExpression(expr)) {
    if (ts.isIdentifier(expr.expression))
      return expr.expression.text === "parseInt" || expr.expression.text === "parseFloat" || expr.expression.text === "Number" || numericFns?.has(expr.expression.text) === true
    if (ts.isPropertyAccessExpression(expr.expression)) {
      const m = expr.expression.name.text
      return (
        (ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Math") ||
        m === "charCodeAt" ||
        m === "codePointAt" ||
        m === "indexOf" ||
        m === "lastIndexOf" ||
        m === "findIndex" ||
        numericFns?.has(m) === true
      )
    }
  }
  if (ts.isConditionalExpression(expr)) {
    return isNumericExpr(ts, expr.whenTrue, numericIds, numericFns, isNumericMember) && isNumericExpr(ts, expr.whenFalse, numericIds, numericFns, isNumericMember)
  }
  return false
}

/** Return true for numeric indices, array/typed-array indices, or constant/disjoint string property keys. */
export const isSafeIndexExpr = (
  ts: TsModule,
  rawExpr: import("../../lang/ts").Expression,
  numericIds?: ReadonlySet<string>,
  numericFns?: ReadonlySet<string>,
  isNumericMember?: (e: import("../../lang/ts").Expression) => boolean
): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isStringLiteral(expr)) return !DANGEROUS_KEYS.includes(expr.text as (typeof DANGEROUS_KEYS)[number])
  if (isNumericExpr(ts, expr, numericIds, numericFns, isNumericMember)) return true
  if (ts.isTemplateExpression(expr)) {
    if (isPrefixSafeLiteral(expr.head.text)) return true
    if (expr.templateSpans.some((sp) => isSuffixSafeLiteral(sp.literal.text))) return true
  }
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    if (isSafeConcatChain(ts, expr, numericIds, numericFns)) return true
  }
  if (ts.isConditionalExpression(expr)) {
    return isSafeIndexExpr(ts, expr.whenTrue, numericIds, numericFns, isNumericMember) && isSafeIndexExpr(ts, expr.whenFalse, numericIds, numericFns, isNumericMember)
  }
  return false
}

const isSafeCallM = (m: string, id: string, arg0: import("../../lang/ts").Expression | undefined, nk: import("../../lang/ts").SyntaxKind): boolean =>
  /^(slice|map|filter|fill|concat|flat|flatMap)$/.test(m) ||
  (SAFE_ARRAY_CTOR_NAMES.has(id) && m === "from") ||
  (id === "Object" && m === "create" && arg0?.kind === nk) ||
  (id === "Buffer" && /^(alloc|from|allocUnsafe)$/.test(m))

const isSafeCallInit = (ts: TsModule, e: import("../../lang/ts").CallExpression): boolean =>
  ts.isPropertyAccessExpression(e.expression) &&
  isSafeCallM(e.expression.name.text, ts.isIdentifier(e.expression.expression) ? e.expression.expression.text : "", e.arguments[0], ts.SyntaxKind.NullKeyword)

const isSafeCondBranch = (ts: TsModule, sf: import("../../lang/ts").SourceFile, e: import("../../lang/ts").Expression): boolean =>
  isSafeContainerInit(ts, sf, e) || e.kind === ts.SyntaxKind.UndefinedKeyword || e.kind === ts.SyntaxKind.NullKeyword

const isSafeCondInit = (ts: TsModule, sf: import("../../lang/ts").SourceFile, e: import("../../lang/ts").ConditionalExpression): boolean =>
  (isSafeContainerInit(ts, sf, e.whenTrue) || isSafeContainerInit(ts, sf, e.whenFalse)) && isSafeCondBranch(ts, sf, e.whenTrue) && isSafeCondBranch(ts, sf, e.whenFalse)

const isSafeNewInit = (ts: TsModule, e: import("../../lang/ts").Expression): boolean =>
  ts.isNewExpression(e) && ts.isIdentifier(e.expression) && SAFE_ARRAY_CTOR_NAMES.has(e.expression.text)

/** Return true if an initializer expression creates a null-prototype object, `Map`, `Set`, array, or TypedArray. */
export const isSafeContainerInit = (ts: TsModule, sf: import("../../lang/ts").SourceFile, rawExpr: import("../../lang/ts").Expression): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isArrayLiteralExpression(expr)) return true
  if (ts.isConditionalExpression(expr)) return isSafeCondInit(ts, sf, expr)
  return ts.isCallExpression(expr) ? isSafeCallInit(ts, expr) : isSafeNewInit(ts, expr)
}
