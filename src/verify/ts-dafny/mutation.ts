// Lightweight mutation testing confirming Bayleaf refutes operator-flipped contract implementations.
import { lineOf, loadTypeScript, parseSourceFile, unwrapExpr, type TsModule, type TsNode } from "./../ast-utils"
import { parseContracts } from "./contracts"
import type { ContractMutant, MutationCheckResult, MutationDetail, TsDafnyVerifyOptions } from "./types"
import { verifyTsModuleWithBayleaf } from "./verify"

const FLIP_TABLE: Readonly<Partial<Record<import("typescript").SyntaxKind, { readonly orig: string; readonly flipped: string }>>> = {}

const buildFlipTable = (ts: TsModule): Readonly<Partial<Record<import("typescript").SyntaxKind, { readonly orig: string; readonly flipped: string }>>> => ({
  ...FLIP_TABLE,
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
})

const isStringLiteralLike = (ts: TsModule, n: TsNode): boolean => ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n) || ts.isTemplateExpression(n)

/** Generate single-operator mutants inside executable bodies of contract-bearing functions. */
export const generateContractMutants = (ts: TsModule, code: string, filePath = "module.ts", maxMutants = 12): readonly ContractMutant[] => {
  const sf = parseSourceFile(ts, filePath, code)
  const parsed = parseContracts(ts, sf)
  const flips = buildFlipTable(ts)
  const mutants: ContractMutant[] = []

  const collectFromBody = (fnName: string, body: TsNode): void => {
    const visit = (n: TsNode): void => {
      if (mutants.length >= maxMutants) return
      if (ts.isBinaryExpression(n)) {
        const flip = flips[n.operatorToken.kind]
        const isStrConcat = n.operatorToken.kind === ts.SyntaxKind.PlusToken && (isStringLiteralLike(ts, n.left) || isStringLiteralLike(ts, n.right))
        if (flip !== undefined && !isStrConcat) {
          const start = n.operatorToken.getStart(sf)
          const end = n.operatorToken.getEnd()
          const mutatedCode = `${code.slice(0, start)}${flip.flipped}${code.slice(end)}`
          const ln = lineOf(sf, start)
          mutants.push({
            id: `${fnName}:L${ln}:${mutants.length + 1}`,
            functionName: fnName,
            line: ln,
            originalOp: flip.orig,
            mutatedOp: flip.flipped,
            mutatedCode,
          })
        }
      }
      ts.forEachChild(n, visit)
    }
    visit(body)
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined) {
      const dirs = [...parsed.forNodeLeading(stmt), ...parsed.forBlockStart(stmt.body)]
      if (dirs.some((d) => d.kind === "ensures")) collectFromBody(stmt.name.text, stmt.body)
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) continue
        const dirs = [...parsed.forNodeLeading(stmt), ...(ts.isBlock(init.body) ? parsed.forBlockStart(init.body) : [])]
        if (dirs.some((dir) => dir.kind === "ensures")) collectFromBody(d.name.text, init.body)
      }
    }
  }

  return mutants
}

/** Verify that Bayleaf refutes operator-flipped mutants of contract-bearing functions in `code`. */
export const checkContractMutations = async (code: string, opts: TsDafnyVerifyOptions & { readonly maxMutants?: number } = {}): Promise<MutationCheckResult> => {
  const filePath = opts.filePath ?? "module.ts"
  const ts = await loadTypeScript(opts.ts)
  if (ts === undefined) {
    return { filePath, originalVerified: false, totalMutants: 0, killed: 0, survived: 0, inconclusive: 0, details: [], reason: "typescript peer dependency is unavailable" }
  }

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

  const mutants = generateContractMutants(ts, code, filePath, opts.maxMutants ?? 12)
  const details: MutationDetail[] = []
  let killed = 0
  let survived = 0
  let inconclusive = 0

  for (const mutant of mutants) {
    const res = await verifyTsModuleWithBayleaf(mutant.mutatedCode, { ...opts, filePath, skipVacuityCheck: false })
    if (res.status === "sat") {
      killed += 1
      details.push({ mutant, outcome: "killed", status: res.status, ...(res.counterexample !== undefined ? { reason: res.counterexample } : {}) })
    } else if (res.status === "verified") {
      survived += 1
      details.push({ mutant, outcome: "survived", status: res.status, reason: "mutant still passed verification" })
    } else {
      inconclusive += 1
      details.push({ mutant, outcome: "inconclusive", status: res.status, ...(res.reason !== undefined ? { reason: res.reason } : {}) })
    }
  }

  return { filePath, originalVerified: true, totalMutants: mutants.length, killed, survived, inconclusive, details }
}
