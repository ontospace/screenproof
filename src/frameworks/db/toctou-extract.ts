// Structural AST extraction for DB TOCTOU double-spend triples, 1-hop throwing guard helpers, and const isolation options.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { calleeName, isStrLit, WRITE_SQL_RE } from "./webhook-cfg"

export type DbGuardMode = "Unguarded" | "AtomicConditional" | "RowLockForUpdate" | "OptimisticVersion" | "SerializableTx"

export interface ToctouMatch {
  readonly field: string
  readonly guardMode: DbGuardMode
  readonly writeNode: TsNode
}

type FnNode = import("typescript").FunctionLikeDeclaration
type AwaitNode = import("typescript").AwaitExpression
type CallNode = import("typescript").CallExpression
type BlockLike = import("typescript").Block | TsSourceFile
type ReadHit = { readonly varName: string; readonly model: string; readonly pos: number; readonly node: TsNode; readonly text: string }
type WriteHit = { readonly pos: number; readonly model: string; readonly isDelete: boolean; readonly text: string; readonly node: TsNode }
type CheckHit = { readonly pos: number; readonly field: string }
type GuardHelper = { readonly paramIndex: number }

const SQL_FROM_RE = /\bFROM\s+["'`]?([a-zA-Z_][\w.]*)["'`]?/i
const SQL_UPDATE_RE = /\bUPDATE\s+["'`]?([a-zA-Z_][\w.]*)["'`]?/i
const SQL_DELETE_RE = /\bDELETE\s+FROM\s+["'`]?([a-zA-Z_][\w.]*)["'`]?/i
const SET_SERIALIZABLE_SQL_RE = /\bSET\s+(?:LOCAL\s+)?TRANSACTION\s+ISOLATION\s+LEVEL\s+SERIALIZABLE\b/i
const GUARD_VERSION_RE = /\bwhere\b[\s\S]*\bversion\b|\bAND\s+version\s*=/i
const TX_WRAP_NAMES = new Set(["transaction", "$transaction"])
const SQL_METHODS = new Set(["query", "execute", "sql"])
const READ_METHODS = new Set(["findUnique", "findFirst", "findOne", "findById", "select", "get", "query", "execute"])
const WRITE_METHODS = new Set(["update", "updateMany", "upsert", "save", "delete", "deleteMany", "decrement", "increment", "query", "execute"])
const DELETE_METHODS = new Set(["delete", "deleteMany"])

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isBlockLike = (ts: TsModule, n: TsNode): n is BlockLike => ts.isBlock(n) || ts.isSourceFile(n)
const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
const lastTableSeg = (raw: string): string => (raw.split(".").pop() ?? raw).replace(/["'`]/g, "").toLowerCase()
const propNameText = (ts: TsModule, name: import("typescript").PropertyName): string | undefined => (ts.isIdentifier(name) || ts.isStringLiteral(name) ? name.text : undefined)

const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

const containsMatch = (ts: TsModule, root: TsNode | undefined, pred: (n: TsNode) => boolean): boolean => {
  if (root === undefined) return false
  let found = false
  walkLocal(ts, root, (n) => {
    if (pred(n)) found = true
  })
  return found
}

const unwrapConstExpr = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur = unwrapExpr(ts, expr)
  while (ts.isTypeAssertionExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return cur
}

const findConstInit = (ts: TsModule, name: string, scopeNode: TsNode): TsExpression | undefined => {
  let cur: TsNode | undefined = scopeNode
  while (cur !== undefined) {
    if (isBlockLike(ts, cur)) {
      for (let i = cur.statements.length - 1; i >= 0; i -= 1) {
        const s = cur.statements[i]!
        if (!ts.isVariableStatement(s) || (s.declarationList.flags & ts.NodeFlags.Const) === 0) continue
        for (const d of s.declarationList.declarations) {
          if (ts.isIdentifier(d.name) && d.name.text === name && d.initializer !== undefined) return d.initializer
        }
      }
    }
    cur = cur.parent
  }
  return undefined
}

const findObjPropInit = (ts: TsModule, obj: import("typescript").ObjectLiteralExpression, key: string, scopeNode: TsNode, seen: Set<string>): TsExpression | undefined => {
  for (let i = obj.properties.length - 1; i >= 0; i -= 1) {
    const p = obj.properties[i]!
    if (ts.isPropertyAssignment(p) && propNameText(ts, p.name) === key) return p.initializer
    if (ts.isShorthandPropertyAssignment(p) && p.name.text === key) return p.name
    if (ts.isSpreadAssignment(p)) {
      const spread = resolveConstExpr(ts, p.expression, scopeNode, new Set(seen))
      if (ts.isObjectLiteralExpression(spread)) {
        const hit = findObjPropInit(ts, spread, key, scopeNode, seen)
        if (hit !== undefined) return hit
      }
    }
  }
  return undefined
}

const resolveConstExpr = (ts: TsModule, expr: TsExpression, scopeNode: TsNode, seen = new Set<string>()): TsExpression => {
  const cur = unwrapConstExpr(ts, expr)
  if (ts.isIdentifier(cur) && !seen.has(cur.text)) {
    const init = findConstInit(ts, cur.text, scopeNode)
    if (init !== undefined) {
      seen.add(cur.text)
      return resolveConstExpr(ts, init, scopeNode, seen)
    }
  }
  if (ts.isPropertyAccessExpression(cur)) {
    const obj = resolveConstExpr(ts, cur.expression, scopeNode, seen)
    if (ts.isObjectLiteralExpression(obj)) {
      const prop = findObjPropInit(ts, obj, cur.name.text, scopeNode, seen)
      if (prop !== undefined) return resolveConstExpr(ts, prop, scopeNode, seen)
    }
  }
  return cur
}

const isSerializableValue = (ts: TsModule, expr: TsExpression, scopeNode: TsNode): boolean => {
  const val = resolveConstExpr(ts, expr, scopeNode)
  if (isStrLit(ts, val)) return val.text.toLowerCase() === "serializable"
  return ts.isPropertyAccessExpression(val) && val.name.text === "Serializable"
}

export const isSerializableOptsExpr = (ts: TsModule, expr: TsExpression, scopeNode: TsNode): boolean => {
  const obj = resolveConstExpr(ts, expr, scopeNode)
  if (!ts.isObjectLiteralExpression(obj)) return false
  const iso = findObjPropInit(ts, obj, "isolationLevel", scopeNode, new Set())
  return iso !== undefined && isSerializableValue(ts, iso, scopeNode)
}

const hasSetSerializableSqlBefore = (ts: TsModule, sf: TsSourceFile, body: TsNode, readPos: number): boolean => {
  let found = false
  walkLocal(ts, body, (n) => {
    if (found || n.getStart(sf) >= readPos || !ts.isCallExpression(n)) return
    const name = calleeName(ts, n)
    if (name === undefined || !SQL_METHODS.has(name) || n.arguments[0] === undefined) return
    const arg = unwrapExpr(ts, n.arguments[0])
    if (isStrLit(ts, arg) && SET_SERIALIZABLE_SQL_RE.test(arg.text)) found = true
  })
  return found
}

const isSerializableTxCallback = (ts: TsModule, sf: TsSourceFile, fn: FnNode, readPos: number): boolean => {
  let parent: TsNode | undefined = fn.parent
  while (parent !== undefined && ts.isParenthesizedExpression(parent)) parent = parent.parent
  const name = parent !== undefined && ts.isCallExpression(parent) ? calleeName(ts, parent) : undefined
  if (name !== undefined && TX_WRAP_NAMES.has(name) && parent !== undefined && ts.isCallExpression(parent)) {
    if (parent.arguments.slice(1).some((a) => isSerializableOptsExpr(ts, a, parent))) return true
  }
  return fn.body !== undefined && hasSetSerializableSqlBefore(ts, sf, fn.body, readPos)
}

const callNamesIn = (ts: TsModule, root: TsNode): readonly string[] => {
  const names: string[] = []
  walkLocal(ts, root, (n) => {
    const name = ts.isCallExpression(n) ? calleeName(ts, n) : undefined
    if (name !== undefined) names.push(name)
  })
  return names
}

const enclosingVarName = (ts: TsModule, node: TsNode): string => {
  const p = node.parent
  return p !== undefined && ts.isVariableDeclaration(p) && ts.isIdentifier(p.name) ? p.name.text : ""
}

const drizzleModelOfCall = (ts: TsModule, sf: TsSourceFile, call: CallNode, mName: string, isWrite: boolean): string => {
  const isTarget = isWrite ? mName === "update" || mName === "delete" : mName === "from"
  const arg0 = call.arguments[0] !== undefined ? unwrapExpr(ts, call.arguments[0]) : undefined
  return isTarget && arg0 !== undefined && ts.isIdentifier(arg0) ? arg0.getText(sf).toLowerCase() : ""
}

const extractModelName = (ts: TsModule, sf: TsSourceFile, root: TsNode, text: string, isWrite: boolean): string => {
  let model = ""
  walkLocal(ts, root, (n) => {
    if (model.length > 0 || !ts.isCallExpression(n)) return
    const c = unwrapExpr(ts, n.expression)
    const mName = ts.isPropertyAccessExpression(c) ? c.name.text : ""
    const drizzle = drizzleModelOfCall(ts, sf, n, mName, isWrite)
    if (drizzle.length > 0) model = drizzle
    else if (ts.isPropertyAccessExpression(c) && (isWrite ? WRITE_METHODS.has(mName) : READ_METHODS.has(mName)) && !SQL_METHODS.has(mName)) {
      const recv = unwrapExpr(ts, c.expression)
      if (ts.isPropertyAccessExpression(recv)) model = recv.name.text.toLowerCase()
    }
  })
  if (model.length > 0) return model
  const sqlHit = text.match(isWrite ? SQL_UPDATE_RE : SQL_FROM_RE) ?? (isWrite ? text.match(SQL_DELETE_RE) : null)
  return sqlHit?.[1] !== undefined ? lastTableSeg(sqlHit[1]) : ""
}

const toReadHit = (ts: TsModule, sf: TsSourceFile, aw: AwaitNode, isControlSqlCall: (call: CallNode) => boolean): ReadHit | undefined => {
  const text = aw.getText(sf)
  const inner = unwrapExpr(ts, aw.expression)
  const isCtrl = ts.isCallExpression(inner) && isControlSqlCall(inner)
  if (WRITE_SQL_RE.test(text) || isCtrl || !callNamesIn(ts, aw).some((n) => READ_METHODS.has(n))) return undefined
  return { varName: enclosingVarName(ts, aw), model: extractModelName(ts, sf, aw, text, false), pos: aw.getStart(sf), node: aw, text }
}

const toWriteHit = (ts: TsModule, sf: TsSourceFile, aw: AwaitNode): WriteHit | undefined => {
  const text = aw.getText(sf)
  const names = callNamesIn(ts, aw)
  if (!names.some((n) => WRITE_METHODS.has(n)) && !WRITE_SQL_RE.test(text)) return undefined
  const isDelete = names.some((n) => DELETE_METHODS.has(n)) || SQL_DELETE_RE.test(text)
  return { pos: aw.getStart(sf), model: extractModelName(ts, sf, aw, text, true), isDelete, text, node: aw }
}

const isNonNumericLiteral = (ts: TsModule, expr: TsExpression): boolean => {
  const e = unwrapConstExpr(ts, expr)
  return (
    e.kind === ts.SyntaxKind.NullKeyword ||
    e.kind === ts.SyntaxKind.TrueKeyword ||
    e.kind === ts.SyntaxKind.FalseKeyword ||
    isStrLit(ts, e) ||
    (ts.isIdentifier(e) && e.text === "undefined")
  )
}

const isNumericLit = (ts: TsModule, expr: TsExpression): boolean => {
  const e = unwrapConstExpr(ts, expr)
  return ts.isNumericLiteral(e) || (ts.isPrefixUnaryExpression(e) && ts.isNumericLiteral(e.operand))
}

const readFieldAccess = (ts: TsModule, expr: TsExpression, varName: string): string | undefined => {
  const e = unwrapConstExpr(ts, expr)
  if (varName.length === 0 || !ts.isPropertyAccessExpression(e)) return undefined
  const leaf = e.name.text
  let cur: TsExpression = unwrapConstExpr(ts, e.expression)
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur)) cur = unwrapConstExpr(ts, cur.expression)
  return ts.isIdentifier(cur) && cur.text === varName ? leaf : undefined
}

const isOrderOp = (ts: TsModule, op: number): boolean =>
  op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken || op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.GreaterThanEqualsToken

const isEqOp = (ts: TsModule, op: number): boolean =>
  op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
  op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
  op === ts.SyntaxKind.EqualsEqualsToken ||
  op === ts.SyntaxKind.ExclamationEqualsToken

const cmpFieldOnSide = (ts: TsModule, lhs: TsExpression, rhs: TsExpression, varName: string, isOrder: boolean): string | undefined => {
  const field = readFieldAccess(ts, lhs, varName)
  if (field === undefined || isNonNumericLiteral(ts, rhs)) return undefined
  return isOrder || isNumericLit(ts, rhs) ? field : undefined
}

const findComparedField = (ts: TsModule, expr: TsNode, read: ReadHit): string | undefined => {
  let field: string | undefined
  const walk = (n: TsNode): void => {
    if (field !== undefined) return
    if (ts.isBinaryExpression(n)) {
      const op = n.operatorToken.kind
      const isOrder = isOrderOp(ts, op)
      if (isOrder || isEqOp(ts, op)) {
        field = cmpFieldOnSide(ts, n.left, n.right, read.varName, isOrder) ?? cmpFieldOnSide(ts, n.right, n.left, read.varName, isOrder)
        if (field !== undefined) return
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(expr)
  return field
}

const refsIdent = (ts: TsModule, node: TsNode, ident: string): boolean => containsMatch(ts, node, (n) => ts.isIdentifier(n) && n.text === ident)

const collectThrowingHelpers = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, GuardHelper> => {
  const out = new Map<string, GuardHelper>()
  const inspect = (name: string, fn: FnNode): void => {
    if (fn.body === undefined) return
    fn.parameters.forEach((p, idx) => {
      if (!ts.isIdentifier(p.name)) return
      const pName = p.name.text
      const throwsOnParam = containsMatch(
        ts,
        fn.body,
        (n) => ts.isIfStatement(n) && refsIdent(ts, n.expression, pName) && containsMatch(ts, n.thenStatement, (t) => ts.isThrowStatement(t))
      )
      if (throwsOnParam && !out.has(name)) out.set(name, { paramIndex: idx })
    })
  }
  sf.statements.forEach((s) => {
    if (ts.isFunctionDeclaration(s) && s.name !== undefined) inspect(s.name.text, s)
    else if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer !== undefined) {
          const init = unwrapExpr(ts, d.initializer)
          if (isFn(ts, init)) inspect(d.name.text, init)
        }
      }
    }
  })
  return out
}

const guardExprOf = (ts: TsModule, n: TsNode, helpers: ReadonlyMap<string, GuardHelper>): TsExpression | undefined => {
  if (ts.isIfStatement(n)) return n.expression
  if (!ts.isCallExpression(n)) return undefined
  const callee = unwrapExpr(ts, n.expression)
  if (!ts.isIdentifier(callee)) return undefined
  const h = helpers.get(callee.text)
  return h !== undefined ? n.arguments[h.paramIndex] : undefined
}

const objHasFieldKey = (ts: TsModule, obj: import("typescript").ObjectLiteralExpression, field: string): boolean => {
  const lower = field.toLowerCase()
  return obj.properties.some(
    (p) => (ts.isPropertyAssignment(p) && propNameText(ts, p.name)?.toLowerCase() === lower) || (ts.isShorthandPropertyAssignment(p) && p.name.text.toLowerCase() === lower)
  )
}

const writeModifiesField = (ts: TsModule, write: WriteHit, field: string): boolean => {
  if (write.isDelete) return true
  const sqlSet = write.text.match(/\bSET\b([\s\S]*?)(?:\bWHERE\b|$)/i)
  if (sqlSet?.[1] !== undefined && new RegExp(`\\b${escapeRe(field)}\\s*=`, "i").test(sqlSet[1])) return true
  let matched = false
  walkLocal(ts, write.node, (n) => {
    if (matched || !ts.isCallExpression(n)) return
    const mName = calleeName(ts, n)
    if (mName === "set" && n.arguments[0] !== undefined) {
      const arg0 = unwrapExpr(ts, n.arguments[0])
      if (ts.isObjectLiteralExpression(arg0)) matched = objHasFieldKey(ts, arg0, field)
      return
    }
    if (mName === undefined || !WRITE_METHODS.has(mName) || SQL_METHODS.has(mName)) return
    for (const a of n.arguments) {
      const arg = unwrapExpr(ts, a)
      if (!ts.isObjectLiteralExpression(arg)) continue
      const dataProp = findObjPropInit(ts, arg, "data", write.node, new Set()) ?? findObjPropInit(ts, arg, "update", write.node, new Set())
      const target = dataProp !== undefined ? unwrapExpr(ts, dataProp) : arg
      if (ts.isObjectLiteralExpression(target) && objHasFieldKey(ts, target, field)) matched = true
    }
  })
  return matched
}

const hasAtomicFieldGuard = (writeText: string, field: string): boolean => {
  const f = escapeRe(field)
  return new RegExp(`\\bWHERE\\b[\\s\\S]*\\b${f}\\s*(?:>=|>)|\\b(?:gte|gt)\\s*\\(\\s*[\\w.]*${f}\\b|\\b${f}\\s*:\\s*\\{\\s*(?:gte|gt)\\s*:`, "i").test(writeText)
}

const detectGuardMode = (readText: string, writeText: string, field: string, inTx: boolean): DbGuardMode => {
  if (/\bFOR\s+UPDATE\b/i.test(`${readText}\n${writeText}`)) return "RowLockForUpdate"
  if (GUARD_VERSION_RE.test(writeText)) return "OptimisticVersion"
  if (hasAtomicFieldGuard(writeText, field)) return "AtomicConditional"
  return inTx ? "SerializableTx" : "Unguarded"
}

const firstCheckAfter = (ts: TsModule, sf: TsSourceFile, body: TsNode, read: ReadHit, helpers: ReadonlyMap<string, GuardHelper>): CheckHit | undefined => {
  let found: CheckHit | undefined
  walkLocal(ts, body, (n) => {
    if (found !== undefined) return
    const pos = n.getStart(sf)
    if (pos <= read.pos) return
    const expr = guardExprOf(ts, n, helpers)
    if (expr === undefined) return
    const field = findComparedField(ts, expr, read)
    if (field !== undefined) found = { pos, field }
  })
  return found
}

const modelsCompatible = (read: ReadHit, write: WriteHit): boolean => read.model.length === 0 || write.model.length === 0 || read.model === write.model

/** Find a structural read -> compare(field) -> write(same model & field) TOCTOU triple inside an async function. */
export const findToctouMatch = (ts: TsModule, sf: TsSourceFile, fn: FnNode, isControlSqlCall: (call: CallNode) => boolean): ToctouMatch | undefined => {
  const body = fn.body
  if (body === undefined) return undefined
  const awaits: AwaitNode[] = []
  walkLocal(ts, body, (n) => {
    if (ts.isAwaitExpression(n)) awaits.push(n)
  })
  const helpers = collectThrowingHelpers(ts, sf)
  const reads = awaits.map((a) => toReadHit(ts, sf, a, isControlSqlCall)).filter((r): r is ReadHit => r !== undefined)
  for (const read of reads) {
    const check = firstCheckAfter(ts, sf, body, read, helpers)
    if (check === undefined) continue
    const write = awaits.map((a) => toWriteHit(ts, sf, a)).find((w) => w !== undefined && w.pos > check.pos && modelsCompatible(read, w) && writeModifiesField(ts, w, check.field))
    if (write !== undefined) {
      return { field: check.field, guardMode: detectGuardMode(read.text, write.text, check.field, isSerializableTxCallback(ts, sf, fn, read.pos)), writeNode: write.node }
    }
  }
  return undefined
}
