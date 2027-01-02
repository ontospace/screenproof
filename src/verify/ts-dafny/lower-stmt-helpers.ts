// Helpers for TS-to-Dafny statement lowering (reserved names, mixed-IO detection, imperative feature scan).
import { forEachChildAsync } from "../../lang/ts/async"
import type { TsExpression, TsModule, TsNode } from "./../ast-utils"
import type { IntrinsicRef } from "./intrinsic-bindings"

type FnNode = import("../../lang/ts").FunctionDeclaration | import("../../lang/ts").ArrowFunction | import("../../lang/ts").FunctionExpression

const IO_CALL_RE = /^(?:fetch|require|setTimeout|setInterval|queueMicrotask|console\.\w+|fs\.\w+|process\.\w+|Date\.now|Math\.random|crypto\.\w+|document\.\w+|window\.\w+)$/

const DAFNY_RESERVED = new Set([
  "result",
  "set",
  "map",
  "seq",
  "in",
  "match",
  "case",
  "type",
  "var",
  "method",
  "function",
  "predicate",
  "lemma",
  "datatype",
  "new",
  "old",
  "this",
  "if",
  "then",
  "else",
  "while",
  "for",
  "return",
  "returns",
  "label",
  "fresh",
  "break",
  "assert",
  "assume",
  "requires",
  "ensures",
  "invariant",
  "decreases",
  "modifies",
  "reads",
  "forall",
  "exists",
  "true",
  "false",
  "null",
  "bool",
  "int",
  "nat",
  "real",
  "char",
  "string",
  "object",
  "mod",
  "opened",
  "ghost",
  "const",
  "trait",
  "class",
  "extends",
  "import",
  "export",
  "module",
  "newtype",
  "abstract",
  "static",
  "yield",
  "expect",
  "by",
  "calc",
  "as",
  "is",
])

export const UTF16_INDEX_REASON = "The UTF-16 index or code operand can receive a Number outside the established safe-integer domain."

/** Collect names bound to string types (including `\result`) for UTF-16 index certification. */
export const collectStringIndexBindings = (
  bindings: Iterable<readonly [string, import("./types").IrType]>,
  result: import("./types").IrType,
  resolve: (t: import("./types").IrType) => import("./types").IrType
): ReadonlySet<string> => {
  const names = new Set<string>()
  const add = (name: string, value: import("./types").IrType): void => {
    const type = resolve(value)
    if (type.kind === "prim" && type.name === "string") names.add(name)
  }
  for (const [name, value] of bindings) add(name, value)
  add("\\result", result)
  return names
}

/** Append unread findings, upgrading severity to error when `unread-annotations error` is enabled. */
export const appendUnreadFindings = (findings: import("./types").ContractFinding[], unread: readonly import("./types").ContractFinding[], asError: boolean): void => {
  findings.push(...unread)
  if (!asError) return
  for (let i = 0; i < findings.length; i++) if (findings[i]!.ruleId === "ts/contract-unread-annotation") findings[i] = { ...findings[i]!, severity: "error" }
}

/** Collect type parameter names strictly constrained to `string` or `boolean`. */
export const primitiveTypeParamsOf = (ts: TsModule, fn: FnNode): ReadonlySet<string> | undefined => {
  const prim = (fn.typeParameters ?? []).filter((tp) => tp.constraint?.kind === ts.SyntaxKind.StringKeyword || tp.constraint?.kind === ts.SyntaxKind.BooleanKeyword)
  return prim.length > 0 ? new Set(prim.map((tp) => tp.name.text)) : undefined
}

/** Injectively escape `$` into `dollar_` so `$type`, `_type`, and `dollar_type` never collide. */
export const escapeDafnyDollar = (name: string): string =>
  name.includes("$") || name.includes("dollar") ? name.replaceAll("dollar", "dollardollar").replaceAll("$", "dollar_") : name

/** Map a TypeScript identifier to a collision-free Dafny identifier. */
export const dafnySafeName = (name: string): string => {
  const cleaned = escapeDafnyDollar(name).replace(/[^A-Za-z0-9_]/g, "_")
  return DAFNY_RESERVED.has(cleaned) ? `${cleaned}_` : cleaned
}

/** Create a per-function allocator that escapes Dafny keywords and alpha-renames duplicate locals (`i` -> `i_2`). */
export const createLocalAllocator = (): ((raw: string) => string) => {
  const used = new Set<string>()
  return (raw: string): string => {
    const base = dafnySafeName(raw)
    if (!used.has(base)) {
      used.add(base)
      return base
    }
    let n = 2
    while (used.has(`${base}_${n}`)) n += 1
    const unique = `${base}_${n}`
    used.add(unique)
    return unique
  }
}

/** Derive a deterministic Dafny module name from a source file path. */
export const moduleNameFromPath = (filePath: string): string => {
  const base = filePath.split(/[\\/]/).pop() ?? "Module"
  const stem = base.replace(/\.[cm]?[jt]sx?$/i, "").replace(/[^A-Za-z0-9_]/g, "_")
  const safe = stem.length === 0 ? "Module" : /^[0-9]/.test(stem) ? `M_${stem}` : `${stem[0]!.toUpperCase()}${stem.slice(1)}`
  return `SP_${safe}`
}

type ResolveIntrinsic = (expression: TsExpression) => Promise<IntrinsicRef | undefined>
/** Literal method and accessor bodies do not run during Object.keys.
 * Their computed property names still run at construction time. */
const enumeratedMember = async (ts: TsModule, n: TsNode, resolve: ResolveIntrinsic | undefined): Promise<TsNode | undefined> => {
  if (!resolve || !(ts.isGetAccessorDeclaration(n) || ts.isSetAccessorDeclaration(n) || ts.isMethodDeclaration(n))) return
  if (!n.parent || !ts.isObjectLiteralExpression(n.parent)) return
  let object: TsExpression = n.parent
  while (object.parent && ts.isParenthesizedExpression(object.parent)) object = object.parent
  const call = object.parent
  if (!call || !ts.isCallExpression(call) || call.arguments.length !== 1 || call.arguments[0] !== object) return
  const target = await resolve(call.expression)
  return target?.owner === "Object" && target.member === "keys" ? n.name : undefined
}

/** Detect await, I/O calls, throws, or calls to known-throwing helpers that mark a function as outside the pure subset. */
export const detectMixedIo = async (
  ts: TsModule,
  node: TsNode,
  throwingFns?: ReadonlySet<string>,
  resolve?: ResolveIntrinsic,
  permittedThrow?: (operand: TsExpression) => Promise<boolean>
): Promise<string | undefined> => {
  let hit: string | undefined
  const visit = async (n: TsNode): Promise<void> => {
    if (hit !== undefined) return
    const member = await enumeratedMember(ts, n, resolve)
    if (member) return await visit(member)
    if (ts.isAwaitExpression(n)) {
      hit = "await expression"
      return
    }
    if (ts.isCallExpression(n)) {
      const text = n.expression.getText()
      if (IO_CALL_RE.test(text)) {
        hit = `I/O call "${text}"`
        return
      }
      if (ts.isIdentifier(n.expression) && throwingFns?.has(n.expression.text)) {
        hit = `call to throwing helper "${n.expression.text}"`
        return
      }
    }
    if (ts.isThrowStatement(n)) {
      if (permittedThrow && (await permittedThrow(n.expression))) return
      hit = "throw statement"
      return
    }
    await forEachChildAsync(n, visit)
  }
  await visit(node)
  return hit
}

/** Collect names of functions in a module that may throw (directly or transitively via calls). */
export const collectThrowingFunctions = async (
  ts: TsModule,
  entries: readonly { readonly name: string; readonly body: TsNode | undefined; readonly lowerThrow?: (operand: TsExpression) => Promise<boolean> }[],
  resolve?: ResolveIntrinsic
): Promise<ReadonlySet<string>> => {
  const throwing = new Set<string>()
  const callsByFn = new Map<string, Set<string>>()
  for (const e of entries) {
    if (e.body === undefined) continue
    let directThrow = false
    const calls = new Set<string>()
    const visit = async (n: TsNode): Promise<void> => {
      const member = await enumeratedMember(ts, n, resolve)
      if (member) return await visit(member)
      if (ts.isThrowStatement(n) && !(await e.lowerThrow?.(n.expression))) directThrow = true
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) calls.add(n.expression.text)
      await forEachChildAsync(n, visit)
    }
    await visit(e.body)
    if (directThrow) throwing.add(e.name)
    callsByFn.set(e.name, calls)
  }
  let changed = true
  while (changed) {
    changed = false
    for (const [name, calls] of callsByFn) {
      if (throwing.has(name)) continue
      for (const c of calls) {
        if (throwing.has(c)) {
          throwing.add(name)
          changed = true
          break
        }
      }
    }
  }
  return throwing
}

export const hasAsyncModifier = (ts: TsModule, node: FnNode): boolean => (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)

export const isLoopNode = (ts: TsModule, n: TsNode): boolean =>
  ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n)

export const detectImperativeFeatures = (
  ts: TsModule,
  body: TsNode,
  knownName: string
): { readonly hasLoop: boolean; readonly hasMutation: boolean; readonly isRecursive: boolean; readonly hasTry: boolean } => {
  let hasLoop = false
  let hasMutation = false
  let isRecursive = false
  let hasTry = false
  const visit = (n: TsNode): void => {
    if (isLoopNode(ts, n)) hasLoop = true
    if (ts.isTryStatement(n)) hasTry = true
    if (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) {
      if (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) hasMutation = true
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) hasMutation = true
    if (ts.isVariableDeclarationList(n) && (n.flags & ts.NodeFlags.Const) === 0) hasMutation = true
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === knownName) isRecursive = true
    ts.forEachChild(n, visit)
  }
  visit(body)
  return { hasLoop, hasMutation, isRecursive, hasTry }
}

/** Check whether a `try { T } finally { F }` statement is provably throw-free and override-free. */
export const isSafeTryFinally = (ts: TsModule, stmt: import("../../lang/ts").TryStatement, knownFns: ReadonlySet<string>, throwingFns: ReadonlySet<string>): boolean => {
  if (stmt.catchClause !== undefined || stmt.finallyBlock === undefined) return false
  let unsafeTry = false
  let returnCount = 0
  let nonTrailingReturn = false
  const tryStmts = stmt.tryBlock.statements
  const lastTry = tryStmts[tryStmts.length - 1]
  const scanTry = (n: TsNode): void => {
    if (unsafeTry) return
    if (ts.isThrowStatement(n)) {
      unsafeTry = true
      return
    }
    if (ts.isReturnStatement(n)) {
      returnCount += 1
      if (n !== lastTry || n.expression === undefined) nonTrailingReturn = true
    }
    if (ts.isCallExpression(n)) {
      const txt = n.expression.getText()
      if (IO_CALL_RE.test(txt)) {
        unsafeTry = true
        return
      }
      if (ts.isIdentifier(n.expression)) {
        if (throwingFns.has(n.expression.text) || (!knownFns.has(n.expression.text) && n.expression.text !== "String")) {
          unsafeTry = true
          return
        }
      }
    }
    if (ts.isFunctionLike(n)) return
    ts.forEachChild(n, scanTry)
  }
  scanTry(stmt.tryBlock)
  if (unsafeTry || nonTrailingReturn || returnCount > 1) return false

  let unsafeFin = false
  const scanFin = (n: TsNode): void => {
    if (unsafeFin) return
    if (ts.isReturnStatement(n) || ts.isThrowStatement(n) || ts.isBreakStatement(n) || ts.isContinueStatement(n)) {
      unsafeFin = true
      return
    }
    if (ts.isFunctionLike(n)) return
    ts.forEachChild(n, scanFin)
  }
  scanFin(stmt.finallyBlock)
  return !unsafeFin
}

const INT_MATH_METHODS = new Set(["floor", "ceil", "trunc", "round"])

const isIntMathExpr = (ts: TsModule, expr: import("../../lang/ts").Expression | undefined): boolean => {
  if (expr === undefined) return false
  let cur: import("../../lang/ts").Expression = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  return (
    ts.isCallExpression(cur) &&
    ts.isPropertyAccessExpression(cur.expression) &&
    ts.isIdentifier(cur.expression.expression) &&
    cur.expression.expression.text === "Math" &&
    INT_MATH_METHODS.has(cur.expression.name.text)
  )
}

/** Return true when every return expression of a function body is a top-level `Math.floor`/`ceil`/`trunc`/`round` call. */
export const allReturnsAreIntMath = (ts: TsModule, body: TsNode | undefined): boolean => {
  if (body === undefined) return false
  if (!ts.isBlock(body)) return isIntMathExpr(ts, body as import("../../lang/ts").Expression)
  let count = 0
  let allInt = true
  const visit = (n: TsNode): void => {
    if (!allInt) return
    if (ts.isFunctionLike(n)) return
    if (ts.isReturnStatement(n)) {
      count += 1
      if (!isIntMathExpr(ts, n.expression)) allInt = false
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return count > 0 && allInt
}
