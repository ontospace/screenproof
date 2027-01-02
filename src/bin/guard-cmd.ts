// Generates zero-dependency `*.guarded.ts` runtime precondition validators from //@ requires / @screenproof-requires.
import { syntaxErrorsOf } from "../lang/ts"
import { mapAsync } from "../lang/ts/async"
import { parseSource } from "../lang/ts/client"
import { existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from "node:fs"
import { basename, dirname, join, relative, resolve } from "node:path"
import { loadTypeScript } from "../verify/ast-utils"
import { isScriptFile } from "../verify/script-files"
import { hasContractDirective, parseContracts } from "../verify/ts-dafny/contracts"
import { EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { scanProjectFiles } from "./fs-scan"
import { lowerRuntimeContract } from "./guard-contract"

export type GuardMode = "throw" | "log"

export interface GenerateGuardsOptions {
  readonly targetPath: string
  readonly outDir?: string
  readonly mode?: GuardMode
}

export interface GeneratedGuardFile {
  readonly sourcePath: string
  readonly outputPath: string
  readonly functionNames: readonly string[]
  readonly code: string
  readonly warnings: readonly string[]
}

export interface GenerateGuardsResult {
  readonly files: readonly GeneratedGuardFile[]
  readonly skippedCount: number
}

interface GuardParam {
  readonly name: string
  readonly decl: string
  readonly isNumeric: boolean
  readonly isReal: boolean
  readonly canSnapshot: boolean
  /** The declared type has an order, but it is not the order of numbers. */
  readonly isOtherType: boolean
}

interface ExportedGuardTarget {
  readonly name: string
  readonly exportName: string
  readonly isDefault: boolean
  readonly params: readonly GuardParam[]
  readonly requires: readonly string[]
  /** Parameters that a precondition compares as numbers. */
  readonly numeric: ReadonlySet<string>
  readonly warnings: readonly string[]
}

const hasMod = (ts: typeof import("../lang/ts"), node: import("../lang/ts").Node, kind: import("../lang/ts").SyntaxKind): boolean =>
  ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === kind) ?? false)

const hasFloatLiteral = (ts: typeof import("../lang/ts"), node: import("../lang/ts").Node): boolean => {
  let found = false
  const visit = (cur: import("../lang/ts").Node): void => {
    if (found) return
    if (ts.isNumericLiteral(cur) && cur.text.includes(".")) {
      found = true
      return
    }
    ts.forEachChild(cur, visit)
  }
  visit(node)
  return found
}

const isNumericType = (ts: typeof import("../lang/ts"), typeNode: import("../lang/ts").TypeNode | undefined, init: import("../lang/ts").Expression | undefined): boolean => {
  if (typeNode?.kind === ts.SyntaxKind.NumberKeyword) return true
  if (init !== undefined && ts.isNumericLiteral(init)) return true
  if (init !== undefined && ts.isPrefixUnaryExpression(init) && init.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(init.operand)) return true
  return false
}

const collectTargets = async (ts: typeof import("../lang/ts"), sf: import("../lang/ts").SourceFile): Promise<readonly ExportedGuardTarget[]> => {
  const contracts = parseContracts(ts, sf)
  const localFns = new Map<string, { readonly fn: import("../lang/ts").FunctionLikeDeclarationBase; readonly anchor: import("../lang/ts").Node }>()
  const reExports = new Map<string, string>()

  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier === undefined && stmt.exportClause !== undefined && ts.isNamedExports(stmt.exportClause)) {
      for (const el of stmt.exportClause.elements) {
        reExports.set(el.propertyName?.text ?? el.name.text, el.name.text)
      }
    }
  }

  const out: ExportedGuardTarget[] = []
  const pushTarget = async (
    name: string,
    exportName: string,
    isDefault: boolean,
    fn: import("../lang/ts").FunctionLikeDeclarationBase,
    anchor: import("../lang/ts").Node
  ): Promise<void> => {
    const leading = contracts.forNodeLeading(anchor)
    const blockStart = fn.body !== undefined && ts.isBlock(fn.body) ? contracts.forBlockStart(fn.body) : []
    const allDirs = [...leading, ...blockStart]
    const typeHints = new Map<string, "nat" | "int" | "real">()
    for (const c of allDirs) {
      if (c.kind === "type" && c.varName !== undefined && (c.typeName === "nat" || c.typeName === "int" || c.typeName === "real")) {
        typeHints.set(c.varName, c.typeName)
      }
    }
    const contractsRead = await mapAsync(
      allDirs.filter((directive) => directive.kind !== "type"),
      async (directive) => ({ directive, ...(await lowerRuntimeContract(directive.expr)) })
    )
    const fnReal = (fn.body !== undefined && hasFloatLiteral(ts, fn.body)) || contractsRead.some(({ hasFraction }) => hasFraction)
    const requires: string[] = []
    const warnings: string[] = []
    const numeric = new Set<string>()
    for (const { directive, code, unsupported, numeric: compared } of contractsRead) {
      if (directive.kind !== "requires" || directive.expr.length === 0) continue
      if (code === undefined) {
        warnings.push(`Skipped non-runtime precondition (${unsupported}) in "${exportName}": ${directive.expr}`)
        continue
      }
      requires.push(code)
      for (const param of compared) numeric.add(param)
    }
    if (requires.length === 0) return
    const params: GuardParam[] = fn.parameters.map((p) => {
      const canSnapshot = ts.isIdentifier(p.name) && p.dotDotDotToken === undefined
      const pName = ts.isIdentifier(p.name) ? p.name.text : p.name.getText(sf)
      const hint = typeHints.get(pName)
      const isNum = isNumericType(ts, p.type, p.initializer)
      const isReal = hint === "real" || (hint === undefined && fnReal && isNum)
      return {
        name: pName,
        decl: p.getText(sf),
        isNumeric: isNum,
        isReal,
        canSnapshot,
        isOtherType: p.type?.kind === ts.SyntaxKind.StringKeyword || p.type?.kind === ts.SyntaxKind.BigIntKeyword,
      }
    })
    out.push({ name, exportName, isDefault, params, requires, numeric, warnings })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined) {
      const isExp = hasMod(ts, stmt, ts.SyntaxKind.ExportKeyword)
      const isDef = hasMod(ts, stmt, ts.SyntaxKind.DefaultKeyword)
      if (isExp) await pushTarget(stmt.name.text, isDef ? "default" : stmt.name.text, isDef, stmt, stmt)
      else localFns.set(stmt.name.text, { fn: stmt, anchor: stmt })
    } else if (ts.isVariableStatement(stmt)) {
      const isExp = hasMod(ts, stmt, ts.SyntaxKind.ExportKeyword)
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer !== undefined && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          if (isExp) await pushTarget(decl.name.text, decl.name.text, false, decl.initializer, stmt)
          else localFns.set(decl.name.text, { fn: decl.initializer, anchor: stmt })
        }
      }
    }
  }
  for (const [localName, exportName] of reExports) {
    const entry = localFns.get(localName)
    if (entry !== undefined) await pushTarget(exportName, exportName, exportName === "default", entry.fn, entry.anchor)
  }
  return out
}

const formatGuardCheck = (fnName: string, reqExpr: string, mode: GuardMode): string => {
  const msg = JSON.stringify(`Screenproof precondition failed in ${fnName}: ${reqExpr}`)
  if (mode === "log") return `  if (!(${reqExpr})) console.warn(${msg})`
  return `  if (!(${reqExpr})) throw new Error(${msg})`
}

const buildImportSpecifier = (sourceAbs: string, outputAbs: string): string => {
  let rel = relative(dirname(outputAbs), sourceAbs).replaceAll("\\", "/")
  if (/\.(?:tsx?|mts|cts)$/.test(rel)) rel = rel.replace(/\.(?:tsx?|mts|cts)$/, "")
  return rel.startsWith(".") ? rel : `./${rel}`
}

const buildGuardedSource = async (
  ts: typeof import("../lang/ts"),
  sourceAbs: string,
  outputAbs: string,
  targets: readonly ExportedGuardTarget[],
  mode: GuardMode
): Promise<GeneratedGuardFile | undefined> => {
  if (targets.length === 0) return undefined
  const warnings = targets.flatMap((t) => t.warnings)
  const isJs = /\.(?:jsx?|mjs|cjs)$/i.test(sourceAbs)
  const isCjs = /\.cjs$/i.test(sourceAbs)
  const importSpec = buildImportSpecifier(sourceAbs, outputAbs)
  const wrappers = targets.map((t) => {
    const sigParams = t.params.map((p) => p.decl).join(", ")
    const callArgs = t.params.map((p) => p.name).join(", ")
    const numParams = t.params.filter((p) => p.canSnapshot && (p.isNumeric || (!p.isOtherType && t.numeric.has(p.name))))
    const numChecks = numParams.map((p) => {
      const guard = p.isReal ? `typeof ${p.name} === "number" && Number.isFinite(${p.name})` : `typeof ${p.name} === "number" && Number.isSafeInteger(${p.name})`
      return formatGuardCheck(t.exportName, guard, mode)
    })
    const checks = [...numChecks, ...t.requires.map((expr) => formatGuardCheck(t.exportName, expr, mode))].join("\n")
    const callee = t.isDefault ? (isCjs ? "raw" : "raw.default") : `raw.${t.exportName}`
    const body = [checks, `  return ${callee}(${callArgs})`].filter((l) => l.length > 0).join("\n")
    const ret = isJs ? "" : t.isDefault ? ": ReturnType<typeof raw.default>" : `: ReturnType<typeof raw.${t.exportName}>`
    if (isCjs) return `function ${t.name}(${sigParams}) {\n${body}\n}`
    if (t.isDefault) return `export default function ${t.name}(${sigParams})${ret} {\n${body}\n}`
    return `export function ${t.exportName}(${sigParams})${ret} {\n${body}\n}`
  })
  const header = isCjs
    ? [`// Generated by \`screenproof guard\` (${mode} mode) from //@ requires / @screenproof-requires.`, `const raw = require(${JSON.stringify(importSpec)})`]
    : [`// Generated by \`screenproof guard\` (${mode} mode) from //@ requires / @screenproof-requires.`, `import * as raw from "${importSpec}"`, `export * from "${importSpec}"`]
  const footer = isCjs ? `\n\nmodule.exports = { ...raw, ${targets.map((t) => (t.exportName === t.name ? t.name : `${t.exportName}: ${t.name}`)).join(", ")} }` : ""
  const code = `${header.join("\n")}\n\n${wrappers.join("\n\n")}${footer}\n`
  const checkSf = await parseSource(basename(outputAbs), code)
  const diags = syntaxErrorsOf(checkSf)
  if (diags.length > 0) {
    const msg = diags[0]!.text
    throw new Error(`Generated guard file "${outputAbs}" has a syntax error: ${msg}`)
  }
  return { sourcePath: sourceAbs, outputPath: outputAbs, functionNames: targets.map((t) => t.name), code, warnings }
}

const outputPathFor = (sourceAbs: string, rootDir: string, outDir: string | undefined): string => {
  const base = /\.(?:jsx?|mjs|cjs)$/i.test(sourceAbs)
    ? sourceAbs.replace(/\.(?:jsx?|mjs|cjs)$/i, (ext) => `.guarded${ext.toLowerCase().replace("jsx", "js")}`)
    : sourceAbs.replace(/\.(?:tsx?|mts|cts)$/i, ".guarded.ts")
  if (outDir === undefined) return base
  const rel = relative(rootDir, base)
  return join(resolve(outDir), rel.startsWith("..") ? basename(base) : rel)
}

/** Generate zero-dependency runtime precondition validator modules (`*.guarded.ts`). */
export const generateGuardFiles = async (opts: GenerateGuardsOptions): Promise<GenerateGuardsResult> => {
  const ts = await loadTypeScript()
  if (ts === undefined) throw new Error("TypeScript compiler API is required for `screenproof guard`.")
  const abs = resolve(opts.targetPath)
  if (!existsSync(abs)) throw new Error(`Path does not exist: ${opts.targetPath}`)
  const mode: GuardMode = opts.mode ?? "throw"
  const st = statSync(abs)
  const rootDir = st.isFile() ? dirname(abs) : abs
  const relFiles = st.isFile() ? [basename(abs)] : scanProjectFiles(abs).files
  const files: GeneratedGuardFile[] = []
  let skippedCount = 0

  for (const rel of relFiles) {
    if (!isScriptFile(rel) || /\.guarded\.(?:ts|js|mjs|cjs)$/i.test(rel)) continue
    const sourceAbs = resolve(rootDir, rel)
    const code = readFileSync(sourceAbs, "utf8")
    if (!hasContractDirective(code) && !/\/\/@\s*requires\b|@screenproof-requires\b/.test(code)) {
      skippedCount += 1
      continue
    }
    const sf = await parseSource(rel, code)
    const generated = await buildGuardedSource(ts, sourceAbs, outputPathFor(sourceAbs, rootDir, opts.outDir), await collectTargets(ts, sf), mode)
    if (generated === undefined) {
      skippedCount += 1
      continue
    }
    files.push(generated)
  }
  return { files, skippedCount }
}

/** CLI handler for `screenproof guard [PATH] [--out DIR] [--mode throw|log] [--dry-run] [--json]`. */
export const runGuardCommand = async (cli: ParsedCli): Promise<number> => {
  const target = cli.positionals[0] ?? "."
  const outDir = cli.outDir
  const mode: GuardMode = cli.guardMode ?? "throw"
  const result = await generateGuardFiles({ targetPath: target, ...(outDir !== undefined ? { outDir } : {}), mode })
  if (!cli.dryRun) {
    for (const file of result.files) {
      mkdirSync(dirname(file.outputPath), { recursive: true })
      writeFileSync(file.outputPath, file.code, "utf8")
    }
  }
  for (const file of result.files) {
    for (const w of file.warnings) process.stderr.write(`screenproof guard warning (${file.sourcePath}): ${w}\n`)
  }
  if (cli.json) {
    process.stdout.write(
      `${JSON.stringify({ ok: true, mode, dryRun: cli.dryRun, generated: result.files.map((f) => ({ source: f.sourcePath, output: f.outputPath, functions: f.functionNames, warnings: f.warnings })), skippedCount: result.skippedCount })}\n`
    )
    return EXIT_OK
  }
  if (result.files.length === 0) {
    process.stdout.write("screenproof guard: no exported functions with runtime-checkable preconditions found.\n")
    return EXIT_OK
  }
  for (const file of result.files) {
    const verb = cli.dryRun ? "would write" : "wrote"
    process.stdout.write(`screenproof guard: ${verb} ${file.outputPath} (${file.functionNames.join(", ")})\n`)
  }
  return EXIT_OK
}

export const GUARD_EXIT_USAGE = EXIT_USAGE
