// Lowers TypeScript functions, statements, loops, and mixed-IO modules to Dafny IR.
import { lineOf, unwrapExpr, type TsModule, type TsNode, type TsSourceFile, type TsStatement } from "./../ast-utils"
import { parseContracts, type ParsedContracts } from "./contracts"
import { lowerTsExpr, parseContractExpr, type ExprLowerCtx } from "./lower-expr"
import { collectTypeDecls, createTypeEnv, lowerTypeNode, subtreeHasFloatLiteral, type TypeEnv } from "./lower-types"
import type { ContractDirective, ContractFinding, IrConst, IrExpr, IrFunction, IrModule, IrParam, IrStmt, IrType, TrustBoundaryNote } from "./types"

type FnNode = import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression

import { dafnySafeName, detectImperativeFeatures, detectMixedIo, hasAsyncModifier, moduleNameFromPath } from "./lower-stmt-helpers"

const classifyVarType = (t: IrType, env: TypeEnv): "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown" => {
  if (t.kind === "prim") return t.name === "unit" ? "unknown" : t.name === "nat" ? "int" : t.name
  if (t.kind === "seq") return "seq"
  if (t.kind === "set") return "set"
  if (t.kind === "map") return "map"
  if (t.kind === "named" && env.stringLiteralUnions.has(t.name)) return "string"
  return "unknown"
}

const lowerStmt = (stmt: TsStatement, ts: TsModule, parsed: ParsedContracts, exprCtx: ExprLowerCtx, tempGen: () => string, env: TypeEnv): readonly IrStmt[] => {
  const lead = parsed.forNodeLeading(stmt)
  const asserts: IrStmt[] = []
  for (const d of lead) {
    if (d.kind === "assert") {
      parsed.markRead([d])
      asserts.push({ kind: "assert", expr: parseContractExpr(d.expr, exprCtx) })
    } else if (d.kind === "ghost") {
      parsed.markRead([d])
      asserts.push({ kind: "ghost", code: d.expr })
    }
  }
  if (ts.isBlock(stmt)) return [...asserts, ...stmt.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env))]
  if (ts.isReturnStatement(stmt)) {
    return [...asserts, stmt.expression !== undefined ? { kind: "return", value: lowerTsExpr(stmt.expression, exprCtx) } : { kind: "return" }]
  }
  if (ts.isBreakStatement(stmt)) return [...asserts, { kind: "break" }]
  if (ts.isContinueStatement(stmt)) return [...asserts, { kind: "continue" }]
  if (ts.isVariableStatement(stmt)) {
    const mutable = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
    const out: IrStmt[] = []
    for (const d of stmt.declarationList.declarations) {
      if (ts.isIdentifier(d.name)) {
        const type = d.type !== undefined ? lowerTypeNode(ts, d.type, env, exprCtx.realMode) : undefined
        const init = d.initializer !== undefined ? lowerTsExpr(d.initializer, exprCtx) : undefined
        out.push({ kind: "varDecl", name: d.name.text, ...(type !== undefined ? { type } : {}), ...(init !== undefined ? { init } : {}), mutable })
      } else if (ts.isObjectBindingPattern(d.name) && d.initializer !== undefined) {
        const base = lowerTsExpr(d.initializer, exprCtx)
        const tmp = tempGen()
        out.push({ kind: "varDecl", name: tmp, init: base, mutable: false })
        for (const el of d.name.elements) {
          if (ts.isIdentifier(el.name)) {
            const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name.text
            out.push({ kind: "varDecl", name: el.name.text, init: { kind: "field", target: { kind: "var", name: tmp }, field: prop }, mutable })
          }
        }
      } else if (ts.isArrayBindingPattern(d.name) && d.initializer !== undefined) {
        const base = lowerTsExpr(d.initializer, exprCtx)
        const tmp = tempGen()
        out.push({ kind: "varDecl", name: tmp, init: base, mutable: false })
        d.name.elements.forEach((el, idx) => {
          if (ts.isBindingElement(el) && ts.isIdentifier(el.name)) {
            out.push({ kind: "varDecl", name: el.name.text, init: { kind: "index", target: { kind: "var", name: tmp }, index: { kind: "int", value: idx } }, mutable })
          }
        })
      }
    }
    return [...asserts, ...out]
  }
  if (ts.isIfStatement(stmt)) {
    const cond = lowerTsExpr(stmt.expression, exprCtx)
    const thenBranch = lowerStmt(stmt.thenStatement, ts, parsed, exprCtx, tempGen, env)
    const elseBranch = stmt.elseStatement !== undefined ? lowerStmt(stmt.elseStatement, ts, parsed, exprCtx, tempGen, env) : undefined
    return [...asserts, { kind: "if", cond, thenBranch, ...(elseBranch !== undefined ? { elseBranch } : {}) }]
  }
  if (ts.isSwitchStatement(stmt)) {
    const disc = lowerTsExpr(stmt.expression, exprCtx)
    const clauses = stmt.caseBlock.clauses
    let chain: readonly IrStmt[] | undefined
    for (let i = clauses.length - 1; i >= 0; i -= 1) {
      const cl = clauses[i]!
      const body = cl.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env)).filter((s) => s.kind !== "break")
      if (ts.isDefaultClause(cl)) {
        chain = body
      } else {
        const cond: IrExpr = { kind: "binop", op: "==", left: disc, right: lowerTsExpr(cl.expression, exprCtx) }
        chain = [{ kind: "if", cond, thenBranch: body, ...(chain !== undefined ? { elseBranch: chain } : {}) }]
      }
    }
    return [...asserts, ...(chain ?? [])]
  }
  if (ts.isForStatement(stmt)) return [...asserts, ...lowerForStmt(stmt, ts, parsed, exprCtx, tempGen, env)]
  if (ts.isForOfStatement(stmt)) return [...asserts, ...lowerForOfStmt(stmt, ts, parsed, exprCtx, tempGen, env)]
  if (ts.isWhileStatement(stmt)) {
    const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, exprCtx)
    const cond = lowerTsExpr(stmt.expression, exprCtx)
    const body = lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env)
    return [...asserts, { kind: "while", cond, invariants: invs, decreases: decs, body }]
  }
  if (ts.isDoStatement(stmt)) {
    const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, exprCtx)
    const body = lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env)
    const cond = lowerTsExpr(stmt.expression, exprCtx)
    return [...asserts, ...body, { kind: "while", cond, invariants: invs, decreases: decs, body }]
  }
  if (ts.isTryStatement(stmt)) {
    const tryBody = stmt.tryBlock.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env))
    return [...asserts, ...tryBody]
  }
  if (ts.isExpressionStatement(stmt)) return [...asserts, ...lowerExprStmt(stmt.expression, ts, exprCtx)]
  return asserts
}

const extractLoopContracts = (body: TsStatement, ts: TsModule, parsed: ParsedContracts, exprCtx: ExprLowerCtx): { readonly invs: IrExpr[]; readonly decs: IrExpr[] } => {
  const invs: IrExpr[] = []
  const decs: IrExpr[] = []
  if (ts.isBlock(body)) {
    for (const d of parsed.forBlockStart(body)) {
      if (d.kind === "invariant") {
        parsed.markRead([d])
        invs.push(parseContractExpr(d.expr, exprCtx))
      } else if (d.kind === "decreases") {
        parsed.markRead([d])
        decs.push(parseContractExpr(d.expr, exprCtx))
      }
    }
  }
  return { invs, decs }
}

const lowerIncrement = (expr: import("typescript").Expression, ts: TsModule, exprCtx: ExprLowerCtx): readonly IrStmt[] => {
  if ((ts.isPostfixUnaryExpression(expr) || ts.isPrefixUnaryExpression(expr)) && ts.isIdentifier(expr.operand)) {
    const op = expr.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-"
    return [{ kind: "assign", target: expr.operand.text, value: { kind: "binop", op, left: { kind: "var", name: expr.operand.text }, right: { kind: "int", value: 1 } } }]
  }
  if (ts.isBinaryExpression(expr) && ts.isIdentifier(expr.left)) {
    const name = expr.left.text
    const k = expr.operatorToken.kind
    const rhs = lowerTsExpr(expr.right, exprCtx)
    if (k === ts.SyntaxKind.EqualsToken) return [{ kind: "assign", target: name, value: rhs }]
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

const lowerExprStmt = (expr: import("typescript").Expression, ts: TsModule, exprCtx: ExprLowerCtx): readonly IrStmt[] => {
  const inc = lowerIncrement(expr, ts, exprCtx)
  if (inc.length > 0) return inc
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isElementAccessExpression(expr.left) && ts.isIdentifier(expr.left.expression)) {
    return [{ kind: "assign", target: expr.left.expression.text, index: lowerTsExpr(expr.left.argumentExpression, exprCtx), value: lowerTsExpr(expr.right, exprCtx) }]
  }
  return [{ kind: "expr", expr: lowerTsExpr(expr, exprCtx) }]
}

const lowerForStmt = (
  stmt: import("typescript").ForStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: () => string,
  env: TypeEnv
): readonly IrStmt[] => {
  const initStmts: IrStmt[] = []
  if (stmt.initializer !== undefined) {
    if (ts.isVariableDeclarationList(stmt.initializer)) {
      for (const d of stmt.initializer.declarations) {
        if (ts.isIdentifier(d.name)) {
          initStmts.push({
            kind: "varDecl",
            name: d.name.text,
            type: { kind: "prim", name: "int" },
            ...(d.initializer !== undefined ? { init: lowerTsExpr(d.initializer, exprCtx) } : {}),
            mutable: true,
          })
        }
      }
    } else {
      initStmts.push(...lowerExprStmt(stmt.initializer, ts, exprCtx))
    }
  }
  const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, exprCtx)
  const cond: IrExpr = stmt.condition !== undefined ? lowerTsExpr(stmt.condition, exprCtx) : { kind: "bool", value: true }
  const body = lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env)
  const step = stmt.incrementor !== undefined ? lowerIncrement(stmt.incrementor, ts, exprCtx) : []
  return [...initStmts, { kind: "while", cond, invariants: invs, decreases: decs, body, step }]
}

const lowerForOfStmt = (
  stmt: import("typescript").ForOfStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: () => string,
  env: TypeEnv
): readonly IrStmt[] => {
  const arr = lowerTsExpr(stmt.expression, exprCtx)
  const idxName = tempGen()
  const itemName =
    ts.isVariableDeclarationList(stmt.initializer) && stmt.initializer.declarations[0] && ts.isIdentifier(stmt.initializer.declarations[0].name)
      ? stmt.initializer.declarations[0].name.text
      : tempGen()
  const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, exprCtx)
  const boundInv: IrExpr = {
    kind: "binop",
    op: "&&",
    left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: { kind: "var", name: idxName } },
    right: { kind: "binop", op: "<=", left: { kind: "var", name: idxName }, right: { kind: "len", target: arr } },
  }
  const body: IrStmt[] = [
    { kind: "varDecl", name: itemName, init: { kind: "index", target: arr, index: { kind: "var", name: idxName } }, mutable: false },
    ...lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env),
  ]
  const step: IrStmt[] = [{ kind: "assign", target: idxName, value: { kind: "binop", op: "+", left: { kind: "var", name: idxName }, right: { kind: "int", value: 1 } } }]
  return [
    { kind: "varDecl", name: idxName, type: { kind: "prim", name: "int" }, init: { kind: "int", value: 0 }, mutable: true },
    {
      kind: "while",
      cond: { kind: "binop", op: "<", left: { kind: "var", name: idxName }, right: { kind: "len", target: arr } },
      invariants: [boundInv, ...invs],
      decreases: decs,
      body,
      step,
    },
  ]
}

const collectFnEntries = (
  ts: TsModule,
  sf: TsSourceFile,
  parsed: ParsedContracts
): readonly { readonly name: string; readonly fn: FnNode; readonly leadNode: TsNode; readonly directives: readonly ContractDirective[] }[] => {
  const entries: { name: string; fn: FnNode; leadNode: TsNode; directives: ContractDirective[] }[] = []
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined) {
      const directives = [...parsed.forNodeLeading(stmt), ...parsed.forBlockStart(stmt.body)]
      entries.push({ name: stmt.name.text, fn: stmt, leadNode: stmt, directives })
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) continue
        const bodyDirectives = ts.isBlock(init.body) ? parsed.forBlockStart(init.body) : []
        const directives = [...parsed.forNodeLeading(stmt), ...bodyDirectives]
        entries.push({ name: d.name.text, fn: init, leadNode: stmt, directives })
      }
    }
  }
  return entries
}

/** Lower a TypeScript `SourceFile` (plus optional imported helper files) into an `IrModule`. */
export const lowerTsModule = (ts: TsModule, sf: TsSourceFile, extraFiles: readonly TsSourceFile[] = []): IrModule => {
  const parsed = parseContracts(ts, sf)
  const findings: ContractFinding[] = [...parsed.findings]
  const trustNotes: TrustBoundaryNote[] = []
  const options: Record<string, string> = {}
  const preludeSet = new Set<string>()
  const env = createTypeEnv()
  let backend: string | undefined
  let hasMixedIo = false
  let tempCounter = 0
  const tempGen = (): string => `__sp_${(tempCounter += 1)}`

  // Process module-level directives (header directives before first function or declare-type / option / backend).
  for (const d of parsed.directives) {
    if (d.kind === "declare-type" && d.typeName !== undefined) {
      env.opaqueTypes.add(d.typeName)
      env.decls.set(d.typeName, { kind: "opaque", name: d.typeName })
      parsed.markRead([d])
    } else if (d.kind === "option") {
      const [k, v] = d.expr.split(/\s+/)
      if (k !== undefined) options[k] = v ?? "true"
      parsed.markRead([d])
    } else if (d.kind === "backend") {
      backend = d.expr.trim()
      parsed.markRead([d])
    } else if (d.kind === "type" && d.varName !== undefined && (d.typeName === "nat" || d.typeName === "int" || d.typeName === "real")) {
      env.typeHints.set(d.varName, d.typeName)
      parsed.markRead([d])
    }
  }

  for (const extra of extraFiles) collectTypeDecls(ts, extra, env)
  collectTypeDecls(ts, sf, env)

  const consts: IrConst[] = []
  const constNames = new Set<string>()
  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt) && (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) continue
        if (ts.isNumericLiteral(init) || ts.isStringLiteral(init) || init.kind === ts.SyntaxKind.TrueKeyword || init.kind === ts.SyntaxKind.FalseKeyword) {
          const val: IrExpr = ts.isNumericLiteral(init)
            ? init.text.includes(".")
              ? { kind: "real", value: Number(init.text), raw: init.text }
              : { kind: "int", value: Number(init.text) }
            : ts.isStringLiteral(init)
              ? { kind: "string", value: init.text }
              : { kind: "bool", value: init.kind === ts.SyntaxKind.TrueKeyword }
          const t: IrType = ts.isNumericLiteral(init)
            ? { kind: "prim", name: init.text.includes(".") ? "real" : "int" }
            : ts.isStringLiteral(init)
              ? { kind: "prim", name: "string" }
              : { kind: "prim", name: "bool" }
          consts.push({ name: d.name.text, type: t, value: val, line: lineOf(sf, d) })
          constNames.add(d.name.text)
        }
      }
    }
  }

  const allEntries = [...extraFiles.flatMap((extra) => collectFnEntries(ts, extra, parseContracts(ts, extra))), ...collectFnEntries(ts, sf, parsed)]
  const knownFns = new Set(allEntries.map((e) => e.name))
  const fnNameMap = new Map(allEntries.map((e) => [e.name, dafnySafeName(e.name)]))
  const functions: IrFunction[] = []

  for (const entry of collectFnEntries(ts, sf, parsed)) {
    const { name, fn, leadNode, directives } = entry
    const line = lineOf(sf, leadNode)
    const isSkip = directives.some((d) => d.kind === "skip")
    const externDir = directives.find((d) => d.kind === "extern")
    const contractDirs = directives.filter((d) => d.kind === "requires" || d.kind === "ensures" || d.kind === "decreases")
    const typeDirs = directives.filter((d) => d.kind === "type")
    parsed.markRead(directives.filter((d) => d.kind !== "assume"))

    if (isSkip) {
      trustNotes.push({ name, reason: "Skipped via //@ skip directive.", line, filePath: sf.fileName, kind: "skip" })
      continue
    }
    const ioReason = hasAsyncModifier(ts, fn) ? "async function" : fn.body !== undefined ? detectMixedIo(ts, fn.body) : undefined
    if (externDir !== undefined) {
      trustNotes.push({ name, reason: externDir.reason ?? "marked //@ extern", line, filePath: sf.fileName, kind: "extern" })
      continue
    }
    if (ioReason !== undefined) {
      hasMixedIo = true
      trustNotes.push({ name, reason: `Mixed-IO extraction skipped "${name}" (${ioReason}).`, line, filePath: sf.fileName, kind: "mixed-io" })
      continue
    }

    const fnReal = (fn.body !== undefined && subtreeHasFloatLiteral(ts, fn.body)) || directives.some((d) => /\d+\.\d+/.test(d.expr))
    const localHints = new Map(env.typeHints)
    for (const td of typeDirs) {
      if (td.varName !== undefined && (td.typeName === "nat" || td.typeName === "int" || td.typeName === "real")) localHints.set(td.varName, td.typeName)
    }
    const params: IrParam[] = fn.parameters.map((p) => {
      const pName = ts.isIdentifier(p.name) ? p.name.text : tempGen()
      const hint = localHints.get(pName)
      const baseType = lowerTypeNode(ts, p.type, env, hint === "real" || (hint === undefined && fnReal && p.type?.kind === ts.SyntaxKind.NumberKeyword))
      const finalType: IrType =
        hint === "nat" ? { kind: "prim", name: "nat" } : hint === "real" ? { kind: "prim", name: "real" } : hint === "int" ? { kind: "prim", name: "int" } : baseType
      return { name: pName, type: finalType }
    })
    const returnType = lowerTypeNode(ts, fn.type, env, fnReal)
    const varTypes = new Map(params.map((p) => [p.name, classifyVarType(p.type, env)]))
    const fnTrust: TrustBoundaryNote[] = []
    const exprCtx: ExprLowerCtx = {
      ts,
      filePath: sf.fileName,
      knownFns,
      fnNameMap,
      constNames,
      usePrelude: (h) => {
        preludeSet.add(h)
      },
      addTrustNote: (note) => {
        fnTrust.push(note)
        trustNotes.push(note)
      },
      lineOfPos: (pos) => lineOf(sf, pos),
      varTypes,
      realMode: fnReal,
      freshTemp: tempGen,
    }

    const reqs = contractDirs.filter((d) => d.kind === "requires").map((d) => parseContractExpr(d.expr, exprCtx))
    const enss = contractDirs.filter((d) => d.kind === "ensures").map((d) => parseContractExpr(d.expr, exprCtx))
    const decs = contractDirs.filter((d) => d.kind === "decreases").map((d) => parseContractExpr(d.expr, exprCtx))

    const bodyNode = fn.body
    if (bodyNode === undefined) continue
    const features = detectImperativeFeatures(ts, bodyNode, name)
    const isMethod =
      features.hasLoop || features.hasMutation || features.hasTry || (ts.isBlock(bodyNode) && bodyNode.statements.some((s) => !ts.isReturnStatement(s) && !ts.isIfStatement(s)))

    const body: IrStmt[] = ts.isBlock(bodyNode)
      ? bodyNode.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env))
      : [{ kind: "return", value: lowerTsExpr(bodyNode, exprCtx) }]
    const bodyExpr: IrExpr | undefined =
      !isMethod && !ts.isBlock(bodyNode)
        ? lowerTsExpr(bodyNode, exprCtx)
        : !isMethod && ts.isBlock(bodyNode) && bodyNode.statements.length === 1 && ts.isReturnStatement(bodyNode.statements[0]!) && bodyNode.statements[0]!.expression !== undefined
          ? lowerTsExpr(bodyNode.statements[0]!.expression!, exprCtx)
          : undefined

    functions.push({
      name,
      dafnyName: fnNameMap.get(name) ?? dafnySafeName(name),
      params,
      returnType,
      typeParams: (fn.typeParameters ?? []).map((tp) => tp.name.text),
      isMethod: isMethod || contractDirs.length > 0,
      isPure: fnTrust.length === 0,
      isExtern: false,
      isRecursive: features.isRecursive,
      requires: reqs,
      ensures: enss,
      decreases: decs,
      body,
      ...(bodyExpr !== undefined ? { bodyExpr } : {}),
      line,
      filePath: sf.fileName,
      hasContracts: contractDirs.length > 0,
      trustNotes: fnTrust,
      usesPrelude: preludeSet.size > 0,
    })
  }

  findings.push(...parsed.getUnreadFindings(sf.fileName))

  return {
    name: moduleNameFromPath(sf.fileName),
    filePath: sf.fileName,
    types: [...env.decls.values()],
    consts,
    functions,
    trustNotes,
    findings,
    options,
    ...(backend !== undefined ? { backend } : {}),
    hasMixedIo,
    preludeHelpers: [...preludeSet],
  }
}
