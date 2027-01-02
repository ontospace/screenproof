// Structural lowering for URL + protocol + ipaddr.js + dns.lookup SSRF guard helpers (no function-name heuristics).
import type * as tsM from "../../lang/ts"
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { constInitializer, declarationOf, moduleExportOf, resolveSourceFn } from "../server-flow/source"
import { standardConstructor } from "./guard-identity"

const DNS_MODULES = new Set(["dns", "node:dns", "dns/promises", "node:dns/promises"])
const UTIL_MODULES = new Set(["util", "node:util"])
const ALLOWED_PROTOCOLS = new Set(["http:", "https:"])

const isModuleCall = async (prog: DataflowProgram, expr: TsExpression, modules: ReadonlySet<string>, names: ReadonlySet<string>): Promise<boolean> => {
  const { ts } = prog
  const e = unwrapExpr(ts, expr)
  const api = await moduleExportOf(prog, e)
  if (api !== undefined && modules.has(api.module) && names.has(api.name)) return true
  if (ts.isPropertyAccessExpression(e) && names.has(e.name.text)) {
    const recv = await moduleExportOf(prog, e.expression)
    return recv !== undefined && modules.has(recv.module) && (recv.name === "*" || recv.name === "default" || recv.name === "promises")
  }
  return false
}

const isIpaddrMethod = async (prog: DataflowProgram, call: tsM.CallExpression, method: string): Promise<boolean> =>
  await isModuleCall(prog, call.expression, new Set(["ipaddr.js"]), new Set([method]))

const isDnsLookupBinding = async (prog: DataflowProgram, callee: TsExpression, seen = new Set<tsM.Node>()): Promise<boolean> => {
  const { ts } = prog
  const e = unwrapExpr(ts, callee)
  if (seen.has(e) || seen.size >= 10) return false
  seen.add(e)
  if (await isModuleCall(prog, e, DNS_MODULES, new Set(["lookup"]))) return true
  if (ts.isCallExpression(e) && (await isModuleCall(prog, e.expression, UTIL_MODULES, new Set(["promisify"]))) && e.arguments[0] !== undefined) {
    return await isModuleCall(prog, e.arguments[0], DNS_MODULES, new Set(["lookup"]))
  }
  if (ts.isIdentifier(e)) {
    const init = constInitializer(prog, await declarationOf(prog, e))
    if (init !== undefined) return await isDnsLookupBinding(prog, init, seen)
  }
  return false
}

const isStripBracketsReplace = (ts: DataflowProgram["ts"], expr: TsExpression): tsM.Expression | undefined => {
  const e = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression) || e.expression.name.text !== "replace") return undefined
  if (e.arguments.length !== 2) return undefined
  const pat = unwrapExpr(ts, e.arguments[0]!)
  const rep = unwrapExpr(ts, e.arguments[1]!)
  if (!ts.isStringLiteralLike(rep) || rep.text !== "") return undefined
  if (ts.isRegularExpressionLiteral(pat) && pat.text === "/^\\[|\\]$/g") return e.expression.expression
  return undefined
}

const isUnconditionalThrow = (ts: DataflowProgram["ts"], stmt: tsM.Statement): boolean => {
  if (ts.isThrowStatement(stmt)) return true
  if (ts.isBlock(stmt)) {
    for (const s of stmt.statements) {
      if (isUnconditionalThrow(ts, s)) return true
      if (ts.isReturnStatement(s) || ts.isBreakStatement(s) || ts.isContinueStatement(s)) return false
    }
    return false
  }
  if (ts.isIfStatement(stmt) && stmt.elseStatement !== undefined) {
    return isUnconditionalThrow(ts, stmt.thenStatement) && isUnconditionalThrow(ts, stmt.elseStatement)
  }
  return false
}

const isReturnBool = (ts: DataflowProgram["ts"], stmt: tsM.Statement, value: boolean): boolean => {
  const kind = value ? ts.SyntaxKind.TrueKeyword : ts.SyntaxKind.FalseKeyword
  if (ts.isReturnStatement(stmt) && stmt.expression !== undefined) return unwrapExpr(ts, stmt.expression).kind === kind
  if (ts.isBlock(stmt) && stmt.statements.length === 1) return isReturnBool(ts, stmt.statements[0]!, value)
  return false
}

const isExactSym = async (prog: DataflowProgram, expr: TsExpression, symId: string): Promise<boolean> => {
  const e = unwrapExpr(prog.ts, expr)
  return prog.ts.isIdentifier(e) && (await prog.symbolId(e)) === symId
}

const isRangeNotUnicastExpr = async (prog: DataflowProgram, expr: TsExpression, rangeIds: ReadonlySet<string>, parsedIds: ReadonlySet<string>): Promise<boolean> => {
  const { ts } = prog
  const e = unwrapExpr(ts, expr)
  if (!ts.isBinaryExpression(e)) return false
  const op = e.operatorToken.kind
  // Only accept direct `range !== "unicast"` or `||` where either disjunct alone guarantees blocking.
  // Never accept `&&` (e.g. `range !== "unicast" && false` disables the check).
  if (op === ts.SyntaxKind.BarBarToken) {
    return (await isRangeNotUnicastExpr(prog, e.left, rangeIds, parsedIds)) || (await isRangeNotUnicastExpr(prog, e.right, rangeIds, parsedIds))
  }
  if (op !== ts.SyntaxKind.ExclamationEqualsEqualsToken && op !== ts.SyntaxKind.ExclamationEqualsToken) return false
  const checkSide = async (a: TsExpression, b: TsExpression): Promise<boolean> => {
    const lit = unwrapExpr(ts, b)
    if (!ts.isStringLiteralLike(lit) || lit.text !== "unicast") return false
    const lhs = unwrapExpr(ts, a)
    if (ts.isIdentifier(lhs)) return rangeIds.has((await prog.symbolId(lhs)) ?? "")
    if (ts.isCallExpression(lhs) && ts.isPropertyAccessExpression(lhs.expression) && lhs.expression.name.text === "range" && lhs.arguments.length === 0) {
      const recv = unwrapExpr(ts, lhs.expression.expression)
      return ts.isIdentifier(recv) && parsedIds.has((await prog.symbolId(recv)) ?? "")
    }
    return false
  }
  return (await checkSide(e.left, e.right)) || (await checkSide(e.right, e.left))
}

const callerOptionsSafe = async (prog: DataflowProgram, optArg: TsExpression | undefined, seen = new Set<tsM.Node>()): Promise<boolean> => {
  const { ts } = prog
  if (optArg === undefined) return true
  const e = unwrapExpr(ts, optArg)
  if (seen.has(e) || seen.size >= 8) return false
  seen.add(e)
  if (ts.isIdentifier(e)) {
    const init = constInitializer(prog, await declarationOf(prog, e))
    return init !== undefined && (await callerOptionsSafe(prog, init, seen))
  }
  if (!ts.isObjectLiteralExpression(e)) return false
  for (const p of e.properties) {
    if (ts.isSpreadAssignment(p)) return false
    if (!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p)) return false
    if (ts.isComputedPropertyName(p.name)) return false
    const key = ts.isIdentifier(p.name) || ts.isStringLiteralLike(p.name) ? p.name.text : undefined
    if (key === undefined) return false
    if (key === "allowPrivateNetwork") {
      if (!ts.isPropertyAssignment(p)) return false
      const val = unwrapExpr(ts, p.initializer)
      const isFalse = val.kind === ts.SyntaxKind.FalseKeyword || (ts.isIdentifier(val) && val.text === "undefined")
      if (!isFalse) return false
    }
  }
  return true
}

/** Verify an IP-blocking predicate lowers to `ipaddr.process(addr)` + `range() !== "unicast"` returning `true` when blocked. */
export const isVerifiedIpBlockPredicate = async (prog: DataflowProgram, callee: TsExpression, visited = new Set<tsM.Node>()): Promise<boolean> => {
  const { ts } = prog
  const fn = await resolveSourceFn(prog, callee)
  if (fn === undefined || fn.body === undefined || !ts.isBlock(fn.body) || visited.has(fn)) return false
  const param = fn.parameters[0]
  if (param === undefined || !ts.isIdentifier(param.name)) return false
  const paramId = await prog.symbolId(param.name)
  if (paramId === undefined) return false
  visited.add(fn)
  const parsedIds = new Set<string>()
  const rangeIds = new Set<string>()
  let hasInvalidCheck = false
  let returnsUnicastBlock = false
  for (const stmt of fn.body.statements) {
    if (ts.isIfStatement(stmt)) {
      const cond = unwrapExpr(ts, stmt.expression)
      if (
        ts.isPrefixUnaryExpression(cond) &&
        cond.operator === ts.SyntaxKind.ExclamationToken &&
        ts.isCallExpression(unwrapExpr(ts, cond.operand)) &&
        (await isIpaddrMethod(prog, unwrapExpr(ts, cond.operand) as tsM.CallExpression, "isValid")) &&
        (unwrapExpr(ts, cond.operand) as tsM.CallExpression).arguments[0] !== undefined &&
        (await isExactSym(prog, (unwrapExpr(ts, cond.operand) as tsM.CallExpression).arguments[0]!, paramId)) &&
        isReturnBool(ts, stmt.thenStatement, false)
      ) {
        hasInvalidCheck = true
      } else {
        // Any other conditional return/branch inside the predicate could skip blocking.
        return false
      }
      continue
    }
    if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || decl.initializer === undefined) continue
        const init = unwrapExpr(ts, decl.initializer)
        const id = await prog.symbolId(decl.name)
        if (id === undefined) continue
        if (ts.isCallExpression(init) && ((await isIpaddrMethod(prog, init, "process")) || (await isIpaddrMethod(prog, init, "parse")))) {
          if (init.arguments[0] !== undefined && (await isExactSym(prog, init.arguments[0], paramId))) parsedIds.add(id)
        }
        if (ts.isCallExpression(init) && ts.isPropertyAccessExpression(init.expression) && init.expression.name.text === "range" && init.arguments.length === 0) {
          const recv = unwrapExpr(ts, init.expression.expression)
          if (ts.isIdentifier(recv) && parsedIds.has((await prog.symbolId(recv)) ?? "")) rangeIds.add(id)
        }
      }
      continue
    }
    if (ts.isReturnStatement(stmt) && stmt.expression !== undefined) {
      if (await isRangeNotUnicastExpr(prog, stmt.expression, rangeIds, parsedIds)) returnsUnicastBlock = true
      else return false
      continue
    }
    return false
  }
  return hasInvalidCheck && parsedIds.size > 0 && returnsUnicastBlock
}

const isProtocolGuardStmt = (ts: DataflowProgram["ts"], stmt: tsM.Statement, urlVarId: string, getId: (n: TsNode) => string | undefined): boolean => {
  if (!ts.isIfStatement(stmt) || !isUnconditionalThrow(ts, stmt.thenStatement)) return false
  const cond = unwrapExpr(ts, stmt.expression)
  if (!ts.isBinaryExpression(cond) || cond.operatorToken.kind !== ts.SyntaxKind.AmpersandAmpersandToken) return false
  const checkClause = (raw: TsExpression): boolean => {
    const e = unwrapExpr(ts, raw)
    if (!ts.isBinaryExpression(e)) return false
    if (e.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsEqualsToken && e.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsToken) return false
    const check = (a: TsExpression, b: TsExpression): boolean => {
      const lhs = unwrapExpr(ts, a)
      const rhs = unwrapExpr(ts, b)
      if (!ts.isPropertyAccessExpression(lhs) || lhs.name.text !== "protocol") return false
      const obj = unwrapExpr(ts, lhs.expression)
      return ts.isIdentifier(obj) && getId(obj) === urlVarId && ts.isStringLiteralLike(rhs) && ALLOWED_PROTOCOLS.has(rhs.text)
    }
    return check(e.left, e.right) || check(e.right, e.left)
  }
  return checkClause(cond.left) && checkClause(cond.right)
}

const hasUnexpectedReturnOrJump = (ts: DataflowProgram["ts"], root: TsNode, allowedReturn: tsM.ReturnStatement | undefined, disallowLoopJump: boolean): boolean => {
  let bad = false
  const visit = (n: TsNode): void => {
    if (bad || ts.isFunctionLike(n)) return
    if (ts.isReturnStatement(n) && n !== allowedReturn) {
      bad = true
      return
    }
    if (disallowLoopJump && (ts.isBreakStatement(n) || ts.isContinueStatement(n))) {
      bad = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return bad
}

const isExactEmptyLengthCheck = async (prog: DataflowProgram, condRaw: TsExpression, addrId: string): Promise<boolean> => {
  const { ts } = prog
  const cond = unwrapExpr(ts, condRaw)
  if (ts.isBinaryExpression(cond) && (cond.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || cond.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken)) {
    const check = async (a: TsExpression, b: TsExpression): Promise<boolean> => {
      const lhs = unwrapExpr(ts, a)
      const rhs = unwrapExpr(ts, b)
      return (
        ts.isPropertyAccessExpression(lhs) && lhs.name.text === "length" && (await isExactSym(prog, lhs.expression, addrId)) && ts.isNumericLiteral(rhs) && Number(rhs.text) === 0
      )
    }
    return (await check(cond.left, cond.right)) || (await check(cond.right, cond.left))
  }
  return false
}

const checksAllLookupAddresses = async (prog: DataflowProgram, stmts: readonly tsM.Statement[], startIdx: number, addrId: string, hostId: string): Promise<boolean> => {
  const { ts } = prog
  let lookedUp = false
  let checkedEmpty = false
  let checkedAllLoop = false
  for (let i = startIdx; i < stmts.length; i++) {
    const stmt = stmts[i]!
    const scanTry = (node: TsNode): tsM.CallExpression | undefined => {
      let found: tsM.CallExpression | undefined
      const visit = (n: TsNode): void => {
        if (found !== undefined || ts.isFunctionLike(n)) return
        if (ts.isCallExpression(n)) found = n
        ts.forEachChild(n, visit)
      }
      visit(node)
      return found
    }
    if (ts.isTryStatement(stmt) && stmt.catchClause !== undefined && isUnconditionalThrow(ts, stmt.catchClause.block)) {
      const call = scanTry(stmt.tryBlock)
      if (call !== undefined && (await isDnsLookupBinding(prog, call.expression)) && call.arguments[0] !== undefined && (await isExactSym(prog, call.arguments[0], hostId))) {
        const optsArg = call.arguments[1]
        const hasAllTrue =
          optsArg !== undefined &&
          ts.isObjectLiteralExpression(unwrapExpr(ts, optsArg)) &&
          (unwrapExpr(ts, optsArg) as tsM.ObjectLiteralExpression).properties.some(
            (p) => ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && p.name.text === "all" && unwrapExpr(ts, p.initializer).kind === ts.SyntaxKind.TrueKeyword
          )
        if (hasAllTrue) lookedUp = true
      }
    }
    if (ts.isIfStatement(stmt) && isUnconditionalThrow(ts, stmt.thenStatement) && (await isExactEmptyLengthCheck(prog, stmt.expression, addrId))) {
      checkedEmpty = true
    }
    if (ts.isForOfStatement(stmt) && (await isExactSym(prog, stmt.expression, addrId))) {
      if (hasUnexpectedReturnOrJump(ts, stmt.statement, undefined, true)) return false
      const elemName = ts.isVariableDeclarationList(stmt.initializer) && stmt.initializer.declarations[0] !== undefined ? stmt.initializer.declarations[0].name : undefined
      let elemId: string | undefined
      if (elemName !== undefined && ts.isIdentifier(elemName)) elemId = await prog.symbolId(elemName)
      else if (elemName !== undefined && ts.isObjectBindingPattern(elemName)) {
        const prop = elemName.elements.find((el) => el.name !== undefined && (el.propertyName?.getText() ?? el.name.getText()) === "address")
        if (prop?.name !== undefined && ts.isIdentifier(prop.name)) elemId = await prog.symbolId(prop.name)
      }
      if (elemId !== undefined) {
        const bodyStmts = ts.isBlock(stmt.statement) ? stmt.statement.statements : [stmt.statement]
        for (const bs of bodyStmts) {
          if (ts.isIfStatement(bs) && isUnconditionalThrow(ts, bs.thenStatement)) {
            const c = unwrapExpr(ts, bs.expression)
            if (ts.isCallExpression(c) && c.arguments[0] !== undefined && (await isExactSym(prog, c.arguments[0], elemId))) {
              if (await isVerifiedIpBlockPredicate(prog, c.expression)) checkedAllLoop = true
            }
          }
        }
      }
    }
  }
  return lookedUp && checkedEmpty && checkedAllLoop
}

/** Verify a URL guard helper like `assertUrlAllowed(url, opts)` via structural URL + protocol + ipaddr.js + dns.lookup lowering. */
export const verifyUrlIpGuardHelper = async (prog: DataflowProgram, fn: tsM.FunctionLikeDeclaration, paramKey: string, callOptArg: TsExpression | undefined): Promise<boolean> => {
  const { ts } = prog
  if (fn.body === undefined || !ts.isBlock(fn.body)) return false
  if (!(await callerOptionsSafe(prog, callOptArg))) return false
  const stmts = fn.body.statements
  const idCache = new Map<TsNode, string | undefined>()
  const primeIds = async (n: TsNode): Promise<void> => {
    const stack: TsNode[] = [n]
    while (stack.length > 0) {
      const cur = stack.pop()!
      if (ts.isIdentifier(cur)) idCache.set(cur, await prog.symbolId(cur))
      ts.forEachChild(cur, (c) => {
        stack.push(c)
      })
    }
  }
  await primeIds(fn.body)
  const getId = (n: TsNode): string | undefined => idCache.get(n)

  let urlVarId: string | undefined
  let hostVarId: string | undefined
  let addrVarId: string | undefined
  let allowedReturn: tsM.ReturnStatement | undefined
  let hasProtocolGuard = false
  let hasLiteralIpBranch = false
  let lookupIdx = -1

  for (let i = 0; i < stmts.length; i++) {
    const stmt = stmts[i]!
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name)) continue
        const did = getId(d.name)
        if (did === undefined) continue
        if (d.initializer !== undefined) {
          const init = unwrapExpr(ts, d.initializer)
          const stripped = isStripBracketsReplace(ts, init) ?? init
          if (ts.isPropertyAccessExpression(stripped) && stripped.name.text === "hostname" && getId(unwrapExpr(ts, stripped.expression)) === urlVarId) {
            hostVarId = did
          }
        } else if (lookupIdx === -1 && hostVarId !== undefined && d.type !== undefined) {
          addrVarId = did
          lookupIdx = i
        }
      }
    }
    if (ts.isTryStatement(stmt) && stmt.catchClause !== undefined && isUnconditionalThrow(ts, stmt.catchClause.block)) {
      for (const bs of stmt.tryBlock.statements) {
        if (ts.isExpressionStatement(bs) && ts.isBinaryExpression(bs.expression) && bs.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
          const rhs = unwrapExpr(ts, bs.expression.right)
          if (
            ts.isNewExpression(rhs) &&
            (await standardConstructor(prog, rhs.expression, "URL")) &&
            rhs.arguments?.[0] !== undefined &&
            getId(unwrapExpr(ts, rhs.arguments[0])) === paramKey
          ) {
            urlVarId = getId(unwrapExpr(ts, bs.expression.left))
          }
        }
      }
      if (urlVarId !== undefined && lookupIdx === -1 && hostVarId !== undefined) lookupIdx = i
    }
    if (urlVarId !== undefined && isProtocolGuardStmt(ts, stmt, urlVarId, getId)) hasProtocolGuard = true
    if (hostVarId !== undefined && ts.isIfStatement(stmt)) {
      const cond = unwrapExpr(ts, stmt.expression)
      if (ts.isCallExpression(cond) && (await isIpaddrMethod(prog, cond, "isValid")) && cond.arguments[0] !== undefined && getId(unwrapExpr(ts, cond.arguments[0])) === hostVarId) {
        const inner = ts.isBlock(stmt.thenStatement) ? stmt.thenStatement.statements : [stmt.thenStatement]
        let throwIdx = -1
        for (let j = 0; j < inner.length; j++) {
          const s = inner[j]!
          if (ts.isIfStatement(s) && isUnconditionalThrow(ts, s.thenStatement)) {
            const c = unwrapExpr(ts, s.expression)
            if (ts.isCallExpression(c) && c.arguments[0] !== undefined && getId(unwrapExpr(ts, c.arguments[0])) === hostVarId) {
              if (await isVerifiedIpBlockPredicate(prog, c.expression)) throwIdx = j
            }
          }
        }
        const retIdx = inner.findIndex((s) => ts.isReturnStatement(s))
        if (throwIdx !== -1 && retIdx > throwIdx) {
          hasLiteralIpBranch = true
          allowedReturn = inner[retIdx] as tsM.ReturnStatement
        }
      }
    }
  }
  if (hasUnexpectedReturnOrJump(ts, fn.body, allowedReturn, false)) return false
  if (urlVarId === undefined || hostVarId === undefined || !hasProtocolGuard || !hasLiteralIpBranch || addrVarId === undefined) return false
  return await checksAllLookupAddresses(prog, stmts, Math.max(0, lookupIdx), addrVarId, hostVarId)
}
