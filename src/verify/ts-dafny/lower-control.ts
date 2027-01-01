// Statement lowering helpers for loops, expression statements, and pure body-expression extraction.
import { mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsModule, type TsStatement } from "./../ast-utils"
import { childrenOf } from "./ir-children"
import { lowerJsCondition } from "./lower-js-condition"
import { lowerReferenceArrayEdit } from "./lower-reference-array-edit"
import { lowerReferenceMapEdit } from "./lower-reference-map-edit"
import { lowerScalarSetEdit } from "./lower-reference-set"
import type { ParsedContracts } from "./contracts"
import { lowerTsExpr, parseContractExpr, type ExprLowerCtx } from "./lower-expr"
import { rewriteContractExpr } from "./lower-expr-guards"
import { inferExprType, isMapExpr, isSetExpr } from "./lower-expr-types"
import { dafnySafeName } from "./lower-stmt-helpers"
import { instDecl } from "./lower-type-shapes"
import { lowerTypeNode, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { liftReferenceOption, referenceFieldType, referenceReceiver } from "./reference-targets"
import { lowerUtf16Iterator } from "./lower-utf16"
import { owned, ownFlag, ownProperty } from "./record-own-properties"
import { unsupportedStatement } from "./statement-transfers"
import type { ContractDirective, IrExpr, IrStmt } from "./types"

const UNSUPPORTED_MUTATION_METHODS = new Set(["sort", "splice", "fill", "copyWithin"])
const ARRAY_EDIT_METHODS = new Set(["push", "pop", "shift", "unshift", "reverse"])

export const extractLoopContracts = async (
  body: TsStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  loopNode?: TsStatement
): Promise<{ readonly invs: IrExpr[]; readonly invariantClauses: ContractDirective[]; readonly decs: IrExpr[] }> => {
  const invs: IrExpr[] = []
  const invariantClauses: ContractDirective[] = []
  const decs: IrExpr[] = []
  const consume = async (dirs: readonly import("./types").ContractDirective[]): Promise<void> => {
    for (const d of dirs) {
      if (parsed.readSet.has(d)) continue
      if (d.kind === "invariant") {
        parsed.markRead([d])
        invariantClauses.push(d)
        invs.push(await rewriteContractExpr(await parseContractExpr(d.expr, exprCtx), exprCtx))
      } else if (d.kind === "decreases") {
        parsed.markRead([d])
        decs.push(await rewriteContractExpr(await parseContractExpr(d.expr, exprCtx), exprCtx))
      }
    }
  }
  if (loopNode !== undefined) {
    const attached = [loopNode]
    let source = loopNode
    while (source.parent && ts.isLabeledStatement(source.parent) && source.parent.statement === source) {
      source = source.parent
      attached.push(source)
    }
    for (const statement of attached.reverse()) await consume(parsed.forNodeLeading(statement))
  }
  if (ts.isBlock(body)) await consume(parsed.forBlockStart(body))
  return { invs, invariantClauses, decs }
}

export const lowerIncrement = async (expr: import("../../lang/ts").Expression, ts: TsModule, exprCtx: ExprLowerCtx): Promise<readonly IrStmt[]> => {
  if ((ts.isPostfixUnaryExpression(expr) || ts.isPrefixUnaryExpression(expr)) && ts.isIdentifier(expr.operand)) {
    if (expr.operator !== ts.SyntaxKind.PlusPlusToken && expr.operator !== ts.SyntaxKind.MinusMinusToken) return []
    const name = exprCtx.localNameMap?.get(expr.operand.text) ?? expr.operand.text
    const op = expr.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-"
    const variable: IrExpr = { kind: "var", name }
    const type = resolveTypeAlias(inferExprType(variable, exprCtx), exprCtx.typeDecls)
    if (type.kind !== "prim" || (type.name !== "int" && type.name !== "real" && type.name !== "nat")) return []
    const one: IrExpr = { kind: "int", value: 1, ...(type.kind === "prim" && type.runtime === "bigint" ? { raw: "1" } : {}) }
    return [{ kind: "assign", target: name, value: { kind: "binop", op, left: variable, right: one } }]
  }
  if (ts.isBinaryExpression(expr) && ts.isIdentifier(expr.left)) {
    const name = exprCtx.localNameMap?.get(expr.left.text) ?? expr.left.text
    const k = expr.operatorToken.kind
    if (k === ts.SyntaxKind.EqualsToken) {
      const type = inferExprType({ kind: "var", name }, exprCtx)
      const expected = resolveTypeAlias(type, exprCtx.typeDecls)
      const value = await lowerTsExpr(expr.right, { ...exprCtx, expectedType: expected.kind === "option" ? expected.inner : type })
      return [{ kind: "assign", target: name, value }]
    }
    const rhs = await lowerTsExpr(expr.right, exprCtx)
    const op =
      k === ts.SyntaxKind.PlusEqualsToken
        ? "+"
        : k === ts.SyntaxKind.MinusEqualsToken
          ? "-"
          : k === ts.SyntaxKind.AsteriskEqualsToken
            ? "*"
            : k === ts.SyntaxKind.SlashEqualsToken
              ? "/"
              : k === ts.SyntaxKind.PercentEqualsToken
                ? "%"
                : undefined
    if (op !== undefined) return [{ kind: "assign", target: name, value: { kind: "binop", op, left: { kind: "var", name }, right: rhs } }]
  }
  return []
}

export const lowerExprStmt = async (source: import("../../lang/ts").Expression, ts: TsModule, exprCtx: ExprLowerCtx): Promise<readonly IrStmt[]> => {
  const expr = unwrapExpr(ts, source)
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.CommaToken) {
    return [...(await lowerExprStmt(expr.left, ts, exprCtx)), ...(await lowerExprStmt(expr.right, ts, exprCtx))]
  }
  const inc = await lowerIncrement(expr, ts, exprCtx)
  if (inc.length > 0) return inc
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
    if (ts.isElementAccessExpression(expr.left)) {
      const receiver = await referenceReceiver(expr.left.expression, ts, exprCtx)
      if (receiver && (receiver.type.kind === "seq" || (receiver.type.kind === "map" && receiver.base.kind === "var"))) {
        const array = receiver.type.kind === "seq"
        const elem = receiver.type.kind === "seq" ? receiver.type.elem : receiver.type.value
        const value = liftReferenceOption(await lowerTsExpr(expr.right, { ...exprCtx, expectedType: elem }), elem, exprCtx)
        if (array) exprCtx.referenceMutationSites?.add(expr.getStart())
        return [
          {
            kind: "assign",
            target: receiver.name,
            index: await lowerTsExpr(expr.left.argumentExpression, exprCtx),
            value,
            ...(array ? { mutatesReference: "array-write" as const, referenceTarget: receiver.base } : {}),
          },
        ]
      }
    }
    if (ts.isPropertyAccessExpression(expr.left)) {
      const receiver = await referenceReceiver(expr.left.expression, ts, exprCtx)
      const property = expr.left.name.text
      const fieldType = receiver ? referenceFieldType(receiver.type, property, exprCtx) : undefined
      if (receiver && fieldType) {
        exprCtx.referenceMutationSites?.add(expr.getStart())
        const value = liftReferenceOption(await lowerTsExpr(expr.right, { ...exprCtx, expectedType: fieldType }), fieldType, exprCtx)
        const record = instDecl(receiver.type, exprCtx.typeDecls)
        const flag = record?.kind === "record" ? ownFlag(record.fields, property) : undefined
        const updates = [{ name: property, value }, ...(flag ? [ownProperty(flag, owned)] : [])]
        const update: IrExpr = { kind: "recordUpdate", base: receiver.base, updates }
        return [{ kind: "assign", target: receiver.name, value: update, mutatesReference: "record-field", referenceTarget: receiver.base }]
      }
      exprCtx.addTrustNote({
        name: expr.left.getText(),
        reason: `Property mutation "${expr.left.getText()} = ..." cannot be soundly lowered.`,
        line: exprCtx.lineOfPos(expr.getStart()),
        filePath: exprCtx.filePath,
        kind: "unsupported-stmt",
      })
      return [{ kind: "expr", expr: { kind: "raw", code: "/* unsupported-prop-assign */ __Unlowerable__" } }]
    }
  }
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
    const method = expr.expression.name.text
    const isArrayChange = ARRAY_EDIT_METHODS.has(method)
    if (isArrayChange && !expr.questionDotToken && !expr.expression.questionDotToken && !expr.arguments.some(ts.isSpreadElement)) {
      const receiver = await referenceReceiver(expr.expression.expression, ts, exprCtx)
      if (receiver?.type.kind === "seq") {
        const { base, name, type } = receiver
        const args = await mapAsync(expr.arguments, async (arg) => liftReferenceOption(await lowerTsExpr(arg, { ...exprCtx, expectedType: type.elem }), type.elem, exprCtx))
        const items: IrExpr = { kind: "seq", elems: args }
        const call = (helper: string, ...params: IrExpr[]): IrExpr => {
          exprCtx.usePrelude(helper)
          return { kind: "call", name: helper, args: params }
        }
        const one: IrExpr = { kind: "int", value: 1 }
        const size: IrExpr = { kind: "len", target: base }
        const value =
          method === "push"
            ? call("SeqAppendJs", base, items)
            : method === "unshift"
              ? call("SeqAppendJs", items, base)
              : method === "pop"
                ? call("SeqTake", base, { kind: "binop", op: "-", left: size, right: one })
                : method === "shift"
                  ? call("SeqDrop", base, one)
                  : call("SeqReverse", base)
        // The argument expressions of pop/shift/reverse are still evaluated by JavaScript.
        if (method === "push" || method === "unshift" || args.length === 0) {
          exprCtx.referenceMutationSites?.add(expr.getStart())
          return [{ kind: "assign", target: name, value, mutatesReference: "array-edit", referenceTarget: base }]
        }
      }
    }
    if (isArrayChange) {
      const value = await lowerReferenceArrayEdit(expr, exprCtx, lowerTsExpr)
      if (value) return [{ kind: "expr", expr: value }]
    }
    const collectionEdit = (await lowerReferenceMapEdit(expr, exprCtx, lowerTsExpr)) ?? (await lowerScalarSetEdit(expr, exprCtx, lowerTsExpr))
    if (collectionEdit) return [collectionEdit]
    if (ts.isIdentifier(expr.expression.expression)) {
      const target = exprCtx.localNameMap?.get(expr.expression.expression.text) ?? expr.expression.expression.text
      const args = await mapAsync(expr.arguments, async (a) => await lowerTsExpr(a, exprCtx))
      if (method === "set" && args.length === 2) {
        return [{ kind: "assign", target, index: args[0]!, value: args[1]! }]
      }
      if (method === "add" && args.length === 1) {
        return [
          { kind: "assign", target, collectionEdit: "set-edit", value: { kind: "binop", op: "+", left: { kind: "var", name: target }, right: { kind: "set", elems: [args[0]!] } } },
        ]
      }
      if (method === "delete" && args.length === 1) {
        const v: IrExpr = { kind: "var", name: target }
        if (isMapExpr(v, exprCtx) || isSetExpr(v, exprCtx)) {
          return [
            {
              kind: "assign",
              target,
              collectionEdit: isMapExpr(v, exprCtx) ? "map-edit" : "set-edit",
              value: { kind: "binop", op: "-", left: v, right: { kind: "set", elems: [args[0]!] } },
            },
          ]
        }
      }
      if (method === "clear" && args.length === 0) {
        const v: IrExpr = { kind: "var", name: target }
        if (isMapExpr(v, exprCtx)) return [{ kind: "assign", target, collectionEdit: "map-edit", value: { kind: "map", entries: [] } }]
        if (isSetExpr(v, exprCtx)) return [{ kind: "assign", target, collectionEdit: "set-edit", value: { kind: "set", elems: [] } }]
      }
    }
    if (UNSUPPORTED_MUTATION_METHODS.has(method) || isArrayChange || method === "delete" || method === "clear") {
      exprCtx.addTrustNote({
        name: `${expr.expression.expression.getText()}.${method}`,
        reason: `Mutating method call ".${method}(...)" cannot be soundly lowered.`,
        line: exprCtx.lineOfPos(expr.getStart()),
        filePath: exprCtx.filePath,
        kind: "unsupported-stmt",
      })
      return [{ kind: "expr", expr: { kind: "raw", code: `/* unsupported-mutation: ${method} */ __Unlowerable__` } }]
    }
  }
  const value = await lowerTsExpr(source, exprCtx)
  if (value.kind === "bool" || value.kind === "int" || value.kind === "real" || value.kind === "string" || value.kind === "null") return []
  const type = inferExprType(value, exprCtx)
  const temp = exprCtx.freshTemp?.("spDiscard")
  if (!temp || value.kind === "raw" || (type.kind === "prim" && type.name === "unit")) return [{ kind: "expr", expr: value }]
  return [{ kind: "varDecl", name: exprCtx.allocLocal?.(temp) ?? temp, init: value, mutable: false }]
}

export type LowerStmtFn = (stmt: TsStatement, ts: TsModule, parsed: ParsedContracts, exprCtx: ExprLowerCtx, tempGen: () => string, env: TypeEnv) => Promise<readonly IrStmt[]>

export const lowerForStmt = async (
  stmt: import("../../lang/ts").ForStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: () => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): Promise<readonly IrStmt[]> => {
  const initStmts: IrStmt[] = []
  let bodyCtx = exprCtx
  if (stmt.initializer !== undefined) {
    if (ts.isVariableDeclarationList(stmt.initializer)) {
      if (stmt.initializer.flags & ts.NodeFlags.Using) return [unsupportedStatement(stmt, exprCtx, "A using initializer requires a disposal model.")]
      const nextMap = new Map(exprCtx.localNameMap)
      const irVarTypes = new Map(exprCtx.irVarTypes)
      for (const d of stmt.initializer.declarations) {
        if (!ts.isIdentifier(d.name)) return [unsupportedStatement(stmt, exprCtx, "A destructured for initializer needs a binding model.")]
        const safe = exprCtx.allocLocal ? exprCtx.allocLocal(d.name.text) : dafnySafeName(d.name.text)
        const declared = d.type && (await lowerTypeNode(ts, d.type, env, exprCtx.realMode))
        const init = d.initializer && (await lowerTsExpr(d.initializer, { ...bodyCtx, expectedType: declared }))
        const type = declared ?? (init && inferExprType(init, bodyCtx))
        initStmts.push({
          kind: "varDecl",
          name: safe,
          ...(type && type.kind !== "unknown" ? { type } : {}),
          ...(init ? { init } : {}),
          mutable: !(stmt.initializer.flags & ts.NodeFlags.Const),
        })
        nextMap.set(d.name.text, safe)
        if (type) irVarTypes.set(safe, type)
        bodyCtx = { ...exprCtx, localNameMap: nextMap, irVarTypes }
      }
    } else {
      initStmts.push(...(await lowerExprStmt(stmt.initializer, ts, exprCtx)))
    }
  }
  const { invs, invariantClauses, decs } = await extractLoopContracts(stmt.statement, ts, parsed, bodyCtx, stmt)
  const cond: IrExpr = stmt.condition !== undefined ? await lowerJsCondition(await lowerTsExpr(stmt.condition, bodyCtx), bodyCtx) : { kind: "bool", value: true }
  const body = await lowerStmt(stmt.statement, ts, parsed, bodyCtx, tempGen, env)
  const step = stmt.incrementor !== undefined ? await lowerExprStmt(stmt.incrementor, ts, bodyCtx) : []
  return [...initStmts, { kind: "while", cond, invariants: invs, invariantClauses, explicitDecreases: decs.length > 0, decreases: decs, body, step }]
}

export const lowerForOfStmt = async (
  stmt: import("../../lang/ts").ForOfStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): Promise<readonly IrStmt[]> => {
  const source = await lowerTsExpr(stmt.expression, exprCtx)
  const stringIterator = lowerUtf16Iterator(source, exprCtx)
  const sourceType = resolveTypeAlias(inferExprType(source, exprCtx), exprCtx.typeDecls)
  if (stmt.awaitModifier || (stringIterator === undefined && sourceType.kind !== "seq")) {
    return [unsupportedStatement(stmt, exprCtx, "for...of requires a synchronous array or string iterator model.")]
  }
  const itemType = sourceType.kind === "seq" && stringIterator === undefined ? sourceType.elem : ({ kind: "prim", name: "string" } as const)
  const sourceName = tempGen("spForSource")
  const arr: IrExpr = { kind: "var", name: sourceName }
  const idxName = tempGen()
  const item: IrExpr = { kind: "index", target: arr, index: { kind: "var", name: idxName } }
  let binding: IrStmt
  let bodyCtx = exprCtx
  if (ts.isVariableDeclarationList(stmt.initializer) && stmt.initializer.declarations.length === 1 && ts.isIdentifier(stmt.initializer.declarations[0]!.name)) {
    if (!(stmt.initializer.flags & ts.NodeFlags.BlockScoped)) return [unsupportedStatement(stmt, exprCtx, "A var iterator binding requires a function-scoped model.")]
    if (stmt.initializer.flags & ts.NodeFlags.Using) return [unsupportedStatement(stmt, exprCtx, "A using iterator binding requires a disposal model.")]
    const rawItem = stmt.initializer.declarations[0]!.name.text
    const itemName = exprCtx.allocLocal ? exprCtx.allocLocal(rawItem) : dafnySafeName(rawItem)
    bodyCtx = {
      ...exprCtx,
      localNameMap: new Map(exprCtx.localNameMap).set(rawItem, itemName),
      irVarTypes: new Map(exprCtx.irVarTypes).set(itemName, itemType),
    }
    binding = { kind: "varDecl", name: itemName, type: itemType, init: item, mutable: !(stmt.initializer.flags & ts.NodeFlags.Const) }
  } else if (ts.isIdentifier(stmt.initializer)) {
    const target = exprCtx.localNameMap?.get(stmt.initializer.text) ?? stmt.initializer.text
    binding = { kind: "assign", target, value: item }
  } else {
    return [unsupportedStatement(stmt, exprCtx, "A compound for...of target needs an iteration binding model.")]
  }
  const { invs, invariantClauses, decs } = await extractLoopContracts(stmt.statement, ts, parsed, bodyCtx, stmt)
  // A write can shorten the same array between iterations. The current
  // length belongs in the guard; the iterator's index need not be below it.
  const boundInv: IrExpr = { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: { kind: "var", name: idxName } }
  const body: IrStmt[] = [binding, ...(await lowerStmt(stmt.statement, ts, parsed, bodyCtx, tempGen, env))]
  const step: IrStmt[] = [{ kind: "assign", target: idxName, value: { kind: "binop", op: "+", left: { kind: "var", name: idxName }, right: { kind: "int", value: 1 } } }]
  return [
    { kind: "varDecl", name: sourceName, type: { kind: "seq", elem: itemType }, init: stringIterator ?? source, mutable: false },
    { kind: "varDecl", name: idxName, type: { kind: "prim", name: "int" }, init: { kind: "int", value: 0 }, mutable: true },
    {
      kind: "while",
      cond: { kind: "binop", op: "<", left: { kind: "var", name: idxName }, right: { kind: "len", target: arr } },
      invariants: [
        boundInv,
        ...(stringIterator ? [{ kind: "binop" as const, op: "<=" as const, left: { kind: "var" as const, name: idxName }, right: { kind: "len" as const, target: arr } }] : []),
        ...invs,
      ],
      invariantClauses,
      explicitDecreases: decs.length > 0,
      decreases: decs,
      body,
      step,
    },
  ]
}

const readsTotalState = (expr: IrExpr, ctx: ExprLowerCtx): boolean => {
  const total = (value: IrExpr): boolean => readsTotalState(value, ctx)
  switch (expr.kind) {
    case "bool":
    case "int":
    case "real":
    case "string":
    case "null":
      return true
    case "var":
      return ctx.irVarTypes?.has(expr.name) === true || ctx.constTypes?.has(expr.name) === true
    case "field": {
      const type = resolveTypeAlias(inferExprType(expr.target, ctx), ctx.typeDecls)
      const record = instDecl(type, ctx.typeDecls)
      return record?.kind === "record" && record.fields.some((field) => field.name === expr.field) && total(expr.target)
    }
    case "unop":
      return total(expr.expr)
    case "binop":
      return ["==", "!=", "<=", "<", ">=", ">", "&&", "||", "==>"].includes(expr.op) && total(expr.left) && total(expr.right)
    default:
      return false
  }
}

const mayCallSource = (expr: IrExpr, ctx: ExprLowerCtx): boolean =>
  (expr.kind === "call" && (expr.arrayEdit !== undefined || ctx.fnReturnTypes?.has(expr.name) === true)) || childrenOf(expr).some((child) => mayCallSource(child, ctx))

/** The first iteration skips the test. Later iterations evaluate it at the loop head. */
export const lowerDoStmt = async (
  stmt: import("../../lang/ts").DoStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): Promise<readonly IrStmt[]> => {
  const { invs, invariantClauses, decs } = await extractLoopContracts(stmt.statement, ts, parsed, exprCtx, stmt)
  const body = await lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env)
  const cond = await lowerJsCondition(await lowerTsExpr(stmt.expression, exprCtx), exprCtx)
  const flag = tempGen("sp_do")
  const flagVar: IrExpr = { kind: "var", name: flag }
  const mutated = new Set<string>()
  const declared = new Set<string>()
  const collectMut = (list: readonly IrStmt[]): void => {
    for (const s of list) {
      if (s.kind === "assign" && s.index === undefined) mutated.add(s.target)
      else if (s.kind === "varDecl") declared.add(s.name)
      else if (s.kind === "block") collectMut(s.stmts)
      else if (s.kind === "if") {
        collectMut(s.thenBranch)
        if (s.elseBranch !== undefined) collectMut(s.elseBranch)
      } else if (s.kind === "while") {
        collectMut(s.body)
        if (s.step) collectMut(s.step)
      }
    }
  }
  collectMut(body)
  const snapDecls: IrStmt[] = []
  const snapEqs: IrExpr[] = []
  for (const v of mutated) {
    if (declared.has(v)) continue
    const snap = tempGen("sp_do_pre")
    snapDecls.push({ kind: "varDecl", name: snap, init: { kind: "var", name: v }, mutable: false })
    snapEqs.push({ kind: "binop", op: "==", snapshotEquality: true, left: { kind: "var", name: v }, right: { kind: "var", name: snap } })
  }
  if (mayCallSource(cond, exprCtx)) {
    // An effectful guard can write through an alias even though the guard
    // has yet to run on the first iteration. Keep the entry values of total
    // invariant observations without requiring the invariants to hold there.
    for (const inv of invs) {
      if (!readsTotalState(inv, exprCtx)) continue
      const snap = tempGen("spDoEntry")
      snapDecls.push({ kind: "varDecl", name: snap, type: { kind: "prim", name: "bool" }, init: inv, mutable: false })
      snapEqs.push({ kind: "binop", op: "==", left: inv, right: { kind: "var", name: snap } })
    }
  }
  const loopInvs: IrExpr[] = [
    ...(snapEqs.length > 0
      ? [{ kind: "binop" as const, op: "==>" as const, left: flagVar, right: snapEqs.reduce((a, b) => ({ kind: "binop", op: "&&", left: a, right: b })) }]
      : []),
    ...invs.map((inv): IrExpr => ({ kind: "binop", op: "||", left: flagVar, right: inv })),
  ]
  const condDec: readonly IrExpr[] =
    decs.length > 0
      ? decs
      : cond.kind === "binop" && (cond.op === "<" || cond.op === "<=")
        ? [{ kind: "binop", op: "-", left: cond.right, right: cond.left }]
        : cond.kind === "binop" && (cond.op === ">" || cond.op === ">=")
          ? [{ kind: "binop", op: "-", left: cond.left, right: cond.right }]
          : []
  const loopDecs: readonly IrExpr[] =
    condDec.length > 0 ? [{ kind: "ternary", cond: flagVar, thenExpr: { kind: "int", value: 1 }, elseExpr: { kind: "int", value: 0 } }, ...condDec] : []
  return [
    ...snapDecls,
    { kind: "varDecl", name: flag, type: { kind: "prim", name: "bool" }, init: { kind: "bool", value: true }, mutable: true },
    {
      kind: "while",
      cond: { kind: "binop", op: "||", left: flagVar, right: cond },
      invariants: loopInvs,
      invariantClauses,
      explicitDecreases: decs.length > 0,
      decreases: loopDecs,
      body: [{ kind: "assign", target: flag, value: { kind: "bool", value: false } }, ...body],
    },
  ]
}

/** Extract a pure Dafny expression from a list of return/if statements so contract-bearing helpers can emit as `function`. */
export const extractPureBodyExpr = (stmts: readonly IrStmt[]): IrExpr | undefined => {
  if (stmts.length === 0) return undefined
  const first = stmts[0]!
  if (first.kind === "return") return first.value
  if (first.kind === "if") {
    const thenVal = extractPureBodyExpr([...first.thenBranch, ...stmts.slice(1)])
    if (thenVal === undefined) return undefined
    const elseStmts = [...(first.elseBranch ?? []), ...stmts.slice(1)]
    const elseVal = extractPureBodyExpr(elseStmts)
    if (elseVal === undefined) return undefined
    return { kind: "ternary", cond: first.cond, thenExpr: thenVal, elseExpr: elseVal }
  }
  return undefined
}
