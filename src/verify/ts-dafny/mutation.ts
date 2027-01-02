// Lightweight mutation testing confirming Bayleaf refutes operator-flipped contract implementations.
import { lineOf, loadTypeScript, parseSourceFile, unwrapExpr, type TsModule, type TsNode } from "./../ast-utils"
import { proveDafnyWithBayleaf } from "./../bayleaf"
import { parseContracts } from "./contracts"
import { emitTsModuleDafny } from "./emit"
import { lowerTsModule } from "./lower-stmt"
import type { ContractMutant, IrExpr, IrFunction, MutationCheckResult, MutationDetail, TsDafnyVerifyOptions } from "./types"
import { verifyTsModuleWithBayleaf } from "./verify"

const buildFlipTable = (ts: TsModule): Readonly<Partial<Record<import("../../lang/ts").SyntaxKind, { readonly orig: string; readonly flipped: string }>>> => ({
  [ts.SyntaxKind.LessThanToken]: { orig: "<", flipped: "<=" },
  [ts.SyntaxKind.LessThanEqualsToken]: { orig: "<=", flipped: "<" },
  [ts.SyntaxKind.GreaterThanToken]: { orig: ">", flipped: ">=" },
  [ts.SyntaxKind.GreaterThanEqualsToken]: { orig: ">=", flipped: ">" },
  [ts.SyntaxKind.EqualsEqualsEqualsToken]: { orig: "===", flipped: "!==" },
  [ts.SyntaxKind.ExclamationEqualsEqualsToken]: { orig: "!==", flipped: "===" },
  [ts.SyntaxKind.EqualsEqualsToken]: { orig: "==", flipped: "!=" },
  [ts.SyntaxKind.ExclamationEqualsToken]: { orig: "!=", flipped: "==" },
  [ts.SyntaxKind.PlusToken]: { orig: "+", flipped: "-" },
  [ts.SyntaxKind.MinusToken]: { orig: "-", flipped: "+" },
  [ts.SyntaxKind.AsteriskToken]: { orig: "*", flipped: "+" },
  [ts.SyntaxKind.SlashToken]: { orig: "/", flipped: "*" },
  [ts.SyntaxKind.AmpersandAmpersandToken]: { orig: "&&", flipped: "||" },
  [ts.SyntaxKind.BarBarToken]: { orig: "||", flipped: "&&" },
})

const STRING_RETURN_METHODS = new Set(["trim", "trimStart", "trimEnd", "toLowerCase", "toUpperCase", "slice", "join", "concat", "repeat"])

const collectStringNames = (ts: TsModule, fn: import("../../lang/ts").FunctionLikeDeclarationBase, body: TsNode): ReadonlySet<string> => {
  const names = new Set<string>()
  for (const p of fn.parameters) {
    if (ts.isIdentifier(p.name) && p.type?.kind === ts.SyntaxKind.StringKeyword) names.add(p.name.text)
  }
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) {
      if (n.type?.kind === ts.SyntaxKind.StringKeyword) names.add(n.name.text)
      else if (n.initializer !== undefined && isStringLikeExpr(ts, n.initializer, names)) names.add(n.name.text)
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return names
}

const isStringLikeExpr = (ts: TsModule, n: TsNode, strNames: ReadonlySet<string>): boolean => {
  if (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n)) return isStringLikeExpr(ts, n.expression, strNames)
  if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n) || ts.isTemplateExpression(n)) return true
  if (ts.isIdentifier(n)) return strNames.has(n.text)
  if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    return isStringLikeExpr(ts, n.left, strNames) || isStringLikeExpr(ts, n.right, strNames)
  }
  if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
    const m = n.expression.name.text
    if (STRING_RETURN_METHODS.has(m)) return isStringLikeExpr(ts, n.expression.expression, strNames)
    if (m === "join") return true
  }
  return false
}

const isExportDefault = (ts: TsModule, node: TsNode): boolean => ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword) ?? false)

/** Generate single-operator mutants inside executable bodies of contract-bearing functions (per-function budget). */
export const generateContractMutants = async (ts: TsModule, code: string, filePath = "module.ts", maxMutants = 12): Promise<readonly ContractMutant[]> => {
  const sf = await parseSourceFile(ts, filePath, code)
  const parsed = parseContracts(ts, sf)
  const flips = buildFlipTable(ts)
  const mutants: ContractMutant[] = []

  const collectFromBody = (fnName: string, fn: import("../../lang/ts").FunctionLikeDeclarationBase, body: TsNode): void => {
    const strNames = collectStringNames(ts, fn, body)
    let fnCount = 0
    const visit = (n: TsNode): void => {
      if (fnCount >= maxMutants) return
      if (n !== body && ts.isFunctionLike(n)) return
      if (ts.isBinaryExpression(n)) {
        const flip = flips[n.operatorToken.kind]
        const isStrConcat = n.operatorToken.kind === ts.SyntaxKind.PlusToken && (isStringLikeExpr(ts, n.left, strNames) || isStringLikeExpr(ts, n.right, strNames))
        if (flip !== undefined && !isStrConcat) {
          const start = n.operatorToken.getStart(sf)
          const end = n.operatorToken.getEnd()
          const ln = lineOf(sf, start)
          fnCount += 1
          mutants.push({
            id: `${fnName}:L${ln}:${mutants.length + 1}`,
            functionName: fnName,
            line: ln,
            originalOp: flip.orig,
            mutatedOp: flip.flipped,
            mutatedCode: `${code.slice(0, start)}${flip.flipped}${code.slice(end)}`,
          })
        }
      } else if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.MinusToken && !ts.isNumericLiteral(n.operand)) {
        const start = n.getStart(sf)
        const ln = lineOf(sf, start)
        fnCount += 1
        mutants.push({
          id: `${fnName}:L${ln}:${mutants.length + 1}`,
          functionName: fnName,
          line: ln,
          originalOp: "-",
          mutatedOp: "+",
          mutatedCode: `${code.slice(0, start)}${code.slice(start + 1)}`,
        })
      }
      ts.forEachChild(n, visit)
    }
    visit(body)
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined) {
      const dirs = [...parsed.forNodeLeading(stmt), ...parsed.forBlockStart(stmt.body)]
      const name = stmt.name?.text ?? (isExportDefault(ts, stmt) ? "default" : undefined)
      if (name !== undefined && dirs.some((d) => d.kind === "ensures")) collectFromBody(name, stmt, stmt.body)
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) continue
        const dirs = [...parsed.forNodeLeading(stmt), ...(ts.isBlock(init.body) ? parsed.forBlockStart(init.body) : [])]
        if (dirs.some((dir) => dir.kind === "ensures")) collectFromBody(d.name.text, init, init.body)
      }
    } else if (ts.isClassDeclaration(stmt)) {
      for (const member of stmt.members) {
        if (!ts.isMethodDeclaration(member) || member.body === undefined || !ts.isIdentifier(member.name)) continue
        const dirs = [...parsed.forNodeLeading(member), ...parsed.forBlockStart(member.body)]
        if (dirs.some((d) => d.kind === "ensures")) collectFromBody(member.name.text, member, member.body)
      }
    }
  }
  return mutants
}

const isEquivalentMutant = async (ts: TsModule, origCode: string, mutCode: string, fnName: string, filePath: string, opts: TsDafnyVerifyOptions): Promise<boolean> => {
  const origMod = await lowerTsModule(ts, await parseSourceFile(ts, filePath, origCode))
  const mutMod = await lowerTsModule(ts, await parseSourceFile(ts, filePath, mutCode))
  const origFn = origMod.functions.find((f) => f.name === fnName && !f.isMethod && f.bodyExpr !== undefined)
  const mutFn = mutMod.functions.find((f) => f.name === fnName && !f.isMethod && f.bodyExpr !== undefined)
  if (origFn === undefined || mutFn === undefined) return false
  const eqArgs: IrExpr[] = origFn.params.map((p) => ({ kind: "var", name: p.name }))
  const eqFn: IrFunction = {
    ...origFn,
    dafnyName: "spEq",
    isMethod: true,
    isLemma: true,
    isRecursive: false,
    body: [],
    bodyExpr: undefined,
    ensures: [
      {
        kind: "binop",
        op: "==",
        left: { kind: "call", name: "spOrig", args: eqArgs, returnType: origFn.returnType },
        right: { kind: "call", name: "spMut", args: eqArgs, returnType: mutFn.returnType },
      },
    ],
    decreases: [],
    hasContracts: true,
  }
  const origHelpers = origMod.helperFunctions ?? []
  const mutHelpers = (mutMod.helperFunctions ?? []).filter((h) => !origHelpers.some((o) => o.dafnyName === h.dafnyName))
  const combined = (
    await emitTsModuleDafny({
      ...origMod,
      helperFunctions: [...origHelpers, ...mutHelpers],
      functions: [{ ...origFn, dafnyName: "spOrig", ensures: [] }, { ...mutFn, dafnyName: "spMut", ensures: [] }, eqFn],
      preludeHelpers: [...new Set([...origMod.preludeHelpers, ...mutMod.preludeHelpers])],
    })
  ).dfySource
  const res = await proveDafnyWithBayleaf(combined, {
    fileName: `${origMod.name}_eq.dfy`,
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    ruleId: "ts-dafny/mutant-eq",
    backend: opts.backend ?? "auto",
    ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    skipVacuityCheck: true,
    memberPrefixes: ["spEq"],
  })
  return res.members.some((m) => m.name.endsWith("spEq") && m.outcome === "Correct")
}

/** Verify that Bayleaf refutes operator-flipped mutants of contract-bearing functions in `code`. */
export const checkContractMutations = async (
  code: string,
  opts: TsDafnyVerifyOptions & { readonly maxMutants?: number; readonly skipOriginalCheck?: boolean } = {}
): Promise<MutationCheckResult> => {
  const filePath = opts.filePath ?? "module.ts"
  const ts = await loadTypeScript(opts.ts)
  if (ts === undefined) {
    return { filePath, originalVerified: false, totalMutants: 0, killed: 0, survived: 0, inconclusive: 0, details: [], reason: "typescript peer dependency is unavailable" }
  }

  if (!opts.skipOriginalCheck) {
    const orig = await verifyTsModuleWithBayleaf(code, { ...opts, filePath })
    if (orig.status !== "verified") {
      return {
        filePath,
        originalVerified: false,
        totalMutants: 0,
        killed: 0,
        survived: 0,
        inconclusive: 0,
        details: [],
        reason: `original module did not verify (status: ${orig.status}): ${orig.reason ?? ""}`.trim(),
      }
    }
  }

  const mutants = await generateContractMutants(ts, code, filePath, opts.maxMutants ?? 12)
  const details: MutationDetail[] = []
  let killed = 0
  let survived = 0
  let inconclusive = 0

  for (const mutant of mutants) {
    const res = await verifyTsModuleWithBayleaf(mutant.mutatedCode, { ...opts, filePath, skipVacuityCheck: true })
    if (res.status === "sat") {
      killed += 1
      details.push({ mutant, outcome: "killed", status: res.status, ...(res.counterexample !== undefined ? { reason: res.counterexample } : {}) })
    } else if (res.status === "verified") {
      const equiv = await isEquivalentMutant(ts, code, mutant.mutatedCode, mutant.functionName, filePath, opts)
      if (equiv) {
        killed += 1
        details.push({ mutant, outcome: "killed", status: res.status, reason: "equivalent mutant (proved equal under requires)" })
      } else {
        survived += 1
        details.push({ mutant, outcome: "survived", status: res.status, reason: "mutant still passed verification" })
      }
    } else {
      inconclusive += 1
      details.push({ mutant, outcome: "inconclusive", status: res.status, ...(res.reason !== undefined ? { reason: res.reason } : {}) })
    }
  }

  return { filePath, originalVerified: true, totalMutants: mutants.length, killed, survived, inconclusive, details }
}
