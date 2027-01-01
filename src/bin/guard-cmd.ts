// Generates zero-dependency `*.guarded.ts` runtime precondition validators from //@ requires / @screenproof-requires.
import { existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from "node:fs"
import { basename, dirname, join, relative, resolve } from "node:path"
import { loadTypeScript } from "../verify/ast-utils"
import { hasContractDirective, parseContracts } from "../verify/ts-dafny/contracts"
import { EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { scanProjectFiles } from "./fs-scan"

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
}

interface ExportedGuardTarget {
  readonly name: string
  readonly exportName: string
  readonly isDefault: boolean
  readonly params: readonly GuardParam[]
  readonly requires: readonly string[]
  readonly warnings: readonly string[]
}

const hasMod = (ts: typeof import("typescript"), node: import("typescript").Node, kind: import("typescript").SyntaxKind): boolean =>
  ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === kind) ?? false)

const stripTrailingComment = (expr: string): string => {
  let quote: string | undefined
  for (let i = 0; i < expr.length; i += 1) {
    const ch = expr[i]!
    if (quote !== undefined) {
      if (ch === "\\") i += 1
      else if (ch === quote) quote = undefined
      continue
    }
    if (ch === '"' || ch === "'" || ch === "`") quote = ch
    else if (ch === "/" && expr[i + 1] === "/") return expr.slice(0, i).trim()
  }
  return expr.trim()
}

const rewriteLooseEquality = (expr: string): string => {
  let out = ""
  let quote: string | undefined
  for (let i = 0; i < expr.length; i += 1) {
    const ch = expr[i]!
    if (quote !== undefined) {
      out += ch
      if (ch === "\\" && i + 1 < expr.length) out += expr[++i]!
      else if (ch === quote) quote = undefined
      continue
    }
    if (ch === '"' || ch === "'" || ch === "`") {
      quote = ch
      out += ch
      continue
    }
    if ((ch === "=" || ch === "!") && expr[i + 1] === "=") {
      if (expr[i + 2] === "=" || expr[i + 2] === ">") {
        out += expr.slice(i, i + 3)
        i += 2
      } else {
        out += `${ch}==`
        i += 1
      }
      continue
    }
    out += ch
  }
  return out
}

const lowerImplication = (expr: string): string => {
  const parts: string[] = []
  let quote: string | undefined
  let depth = 0
  let start = 0
  for (let i = 0; i < expr.length; i += 1) {
    const ch = expr[i]!
    if (quote !== undefined) {
      if (ch === "\\") i += 1
      else if (ch === quote) quote = undefined
      continue
    }
    if (ch === '"' || ch === "'" || ch === "`") quote = ch
    else if (ch === "(" || ch === "[" || ch === "{") depth += 1
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1)
    else if (depth === 0 && expr.startsWith("==>", i)) {
      parts.push(expr.slice(start, i).trim())
      i += 2
      start = i + 1
    }
  }
  if (parts.length === 0) return expr
  parts.push(expr.slice(start).trim())
  return parts.reduceRight((rhs, lhs) => `(!(${lhs}) || (${rhs}))`)
}

const normalizePrecondition = (raw: string): string => rewriteLooseEquality(lowerImplication(stripTrailingComment(raw)))

const stripStringLiterals = (expr: string): string => {
  let out = ""
  let quote: string | undefined
  for (let i = 0; i < expr.length; i += 1) {
    const ch = expr[i]!
    if (quote !== undefined) {
      if (ch === "\\") i += 1
      else if (ch === quote) {
        quote = undefined
        out += '""'
      }
      continue
    }
    if (ch === '"' || ch === "'" || ch === "`") quote = ch
    else out += ch
  }
  return out
}

const findUnsupportedDafnyOp = (expr: string): string | undefined => {
  const scanned = stripStringLiterals(expr)
  if (/<==>/.test(scanned)) return "<==>"
  if (/\.(?:Some|None)\?/.test(scanned)) return ".Some?/.None?"
  if (/\b(?:forall|exists|old)\b/.test(scanned)) return "forall/exists/old"
  if (/(?<!\|)\|(?!\|)[^|\n]+?(?<!\|)\|(?!\|)/.test(scanned)) return "|...|"
  return undefined
}

const hasFloatLiteral = (ts: typeof import("typescript"), node: import("typescript").Node): boolean => {
  let found = false
  const visit = (cur: import("typescript").Node): void => {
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

const isNumericType = (ts: typeof import("typescript"), typeNode: import("typescript").TypeNode | undefined, init: import("typescript").Expression | undefined): boolean => {
  if (typeNode?.kind === ts.SyntaxKind.NumberKeyword) return true
  if (init !== undefined && ts.isNumericLiteral(init)) return true
  if (init !== undefined && ts.isPrefixUnaryExpression(init) && init.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(init.operand)) return true
  return false
}

const collectTargets = (ts: typeof import("typescript"), sf: import("typescript").SourceFile): readonly ExportedGuardTarget[] => {
  const contracts = parseContracts(ts, sf)
  const localFns = new Map<string, { readonly fn: import("typescript").FunctionLikeDeclarationBase; readonly anchor: import("typescript").Node }>()
  const reExports = new Map<string, string>()

  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier === undefined && stmt.exportClause !== undefined && ts.isNamedExports(stmt.exportClause)) {
      for (const el of stmt.exportClause.elements) {
        reExports.set(el.propertyName?.text ?? el.name.text, el.name.text)
      }
    }
  }

  const out: ExportedGuardTarget[] = []
  const pushTarget = (name: string, exportName: string, isDefault: boolean, fn: import("typescript").FunctionLikeDeclarationBase, anchor: import("typescript").Node): void => {
    const leading = contracts.forNodeLeading(anchor)
    const blockStart = fn.body !== undefined && ts.isBlock(fn.body) ? contracts.forBlockStart(fn.body) : []
    const allDirs = [...leading, ...blockStart]
    const typeHints = new Map<string, "nat" | "int" | "real">()
    for (const c of allDirs) {
      if (c.kind === "type" && c.varName !== undefined && (c.typeName === "nat" || c.typeName === "int" || c.typeName === "real")) {
        typeHints.set(c.varName, c.typeName)
      }
    }
    const fnReal = (fn.body !== undefined && hasFloatLiteral(ts, fn.body)) || allDirs.some((d) => d.kind !== "type" && /\d+\.\d+/.test(d.expr))
    const requires: string[] = []
    const warnings: string[] = []
    for (const c of allDirs) {
      if (c.kind !== "requires") continue
      const stripped = stripTrailingComment(c.expr)
      if (stripped.length === 0) continue
      const unsupported = findUnsupportedDafnyOp(stripped)
      if (unsupported !== undefined) {
        warnings.push(`Skipped non-runtime precondition (${unsupported}) in "${exportName}": ${stripped}`)
        continue
      }
      requires.push(normalizePrecondition(stripped))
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
      }
    })
    out.push({ name, exportName, isDefault, params, requires, warnings })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined) {
      const isExp = hasMod(ts, stmt, ts.SyntaxKind.ExportKeyword)
      const isDef = hasMod(ts, stmt, ts.SyntaxKind.DefaultKeyword)
      if (isExp) pushTarget(stmt.name.text, isDef ? "default" : stmt.name.text, isDef, stmt, stmt)
      else localFns.set(stmt.name.text, { fn: stmt, anchor: stmt })
    } else if (ts.isVariableStatement(stmt)) {
      const isExp = hasMod(ts, stmt, ts.SyntaxKind.ExportKeyword)
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer !== undefined && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          if (isExp) pushTarget(decl.name.text, decl.name.text, false, decl.initializer, stmt)
          else localFns.set(decl.name.text, { fn: decl.initializer, anchor: stmt })
        }
      }
    }
  }
  for (const [localName, exportName] of reExports) {
    const entry = localFns.get(localName)
    if (entry !== undefined) pushTarget(exportName, exportName, exportName === "default", entry.fn, entry.anchor)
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
  rel = rel.replace(/\.(?:tsx?|mts|cts)$/, "")
  return rel.startsWith(".") ? rel : `./${rel}`
}

const inferredNumericFromReqs = (paramName: string, reqs: readonly string[]): boolean => {
  const esc = paramName.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
  const cmpRe = new RegExp(`(?:\\b${esc}\\b\\s*(?:[<>]=?)|[<>]=?\\s*\\b${esc}\\b)`)
  return reqs.some((r) => cmpRe.test(r))
}

const buildGuardedSource = (
  ts: typeof import("typescript"),
  sourceAbs: string,
  outputAbs: string,
  targets: readonly ExportedGuardTarget[],
  mode: GuardMode
): GeneratedGuardFile | undefined => {
  if (targets.length === 0) return undefined
  const warnings = targets.flatMap((t) => t.warnings)
  const wrappers = targets.map((t) => {
    const sigParams = t.params.map((p) => p.decl).join(", ")
    const callArgs = t.params.map((p) => p.name).join(", ")
    const numParams = t.params.filter((p) => p.canSnapshot && (p.isNumeric || inferredNumericFromReqs(p.name, t.requires)))
    const numChecks = numParams.map((p) => {
      const guard = p.isReal ? `typeof ${p.name} === "number" && Number.isFinite(${p.name})` : `typeof ${p.name} === "number" && Number.isSafeInteger(${p.name})`
      return formatGuardCheck(t.exportName, guard, mode)
    })
    const checks = [...numChecks, ...t.requires.map((expr) => formatGuardCheck(t.exportName, expr, mode))].join("\n")
    const callee = t.isDefault ? "raw.default" : `raw.${t.exportName}`
    const body = [checks, `  return ${callee}(${callArgs})`].filter((l) => l.length > 0).join("\n")
    if (t.isDefault) return `export default function ${t.name}(${sigParams}): ReturnType<typeof raw.default> {\n${body}\n}`
    return `export function ${t.exportName}(${sigParams}): ReturnType<typeof raw.${t.exportName}> {\n${body}\n}`
  })
  const importSpec = buildImportSpecifier(sourceAbs, outputAbs)
  const header = [
    `// Generated by \`screenproof guard\` (${mode} mode) from //@ requires / @screenproof-requires.`,
    `import * as raw from "${importSpec}"`,
    `export * from "${importSpec}"`,
  ].join("\n")
  const code = `${header}\n\n${wrappers.join("\n\n")}\n`
  const checkSf = ts.createSourceFile(basename(outputAbs), code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
  const diags = (checkSf as { readonly parseDiagnostics?: readonly import("typescript").Diagnostic[] }).parseDiagnostics ?? []
  if (diags.length > 0) {
    const msg = ts.flattenDiagnosticMessageText(diags[0]!.messageText, "\n")
    throw new Error(`Generated guard file "${outputAbs}" has a syntax error: ${msg}`)
  }
  return { sourcePath: sourceAbs, outputPath: outputAbs, functionNames: targets.map((t) => t.name), code, warnings }
}

const outputPathFor = (sourceAbs: string, rootDir: string, outDir: string | undefined): string => {
  const base = sourceAbs.replace(/\.(?:tsx?|mts|cts)$/, ".guarded.ts")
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
    if (!/\.(?:tsx?|mts|cts)$/i.test(rel) || /\.guarded\.ts$/i.test(rel)) continue
    const sourceAbs = resolve(rootDir, rel)
    const code = readFileSync(sourceAbs, "utf8")
    if (!hasContractDirective(code) && !/\/\/@\s*requires\b|@screenproof-requires\b/.test(code)) {
      skippedCount += 1
      continue
    }
    const sf = ts.createSourceFile(rel, code, ts.ScriptTarget.ES2024, true, rel.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
    const generated = buildGuardedSource(ts, sourceAbs, outputPathFor(sourceAbs, rootDir, opts.outDir), collectTargets(ts, sf), mode)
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
