import type * as ts from "typescript"
import type { I18nKeyUse, I18nOpenObligation } from "../check/i18n/types"
import type { TsModule } from "../verify/ast-utils"
import { createDataflowProgram, type DataflowFile, type DataflowProgram } from "../verify/ts-dataflow/index"
import { translationPackage } from "./i18n-binding"
import { exploreI18nEntries } from "./i18n-entries"
import { executeSourceFile } from "./i18n-flow"
import { cap, freshState, markOpen, type Completion, type Env, type Execution } from "./i18n-model"

export interface I18nProgramOptions {
  readonly files: readonly DataflowFile[]
  readonly ts: TsModule
  readonly maxStates?: number
  readonly maxSteps?: number
  readonly signal?: AbortSignal
  readonly legacy?: boolean
}

export interface LoweredI18nProgram {
  readonly uses: readonly I18nKeyUse[]
  readonly open: readonly I18nOpenObligation[]
  readonly steps: number
  readonly modules: number
}

interface ModuleInfo {
  readonly dependencies: readonly ts.SourceFile[]
  readonly direct: boolean
  readonly external: boolean
}

const AMBIENT_NAMES = new Set(["t", "i18n", "i18next", "intl"])
const I18N_MODULE_NAME = /(?:^|[/@])(?:i18n|localization|translations?)(?:$|\/)/i

const discoverModules = (prog: DataflowProgram, files: readonly ts.SourceFile[], legacy: boolean): Map<ts.SourceFile, ModuleInfo> => {
  const { ts: api, checker } = prog
  const moduleSet = new Set(files)
  const result = new Map<ts.SourceFile, ModuleInfo>()
  for (const file of files) {
    const dependencies = new Set<ts.SourceFile>()
    let direct = legacy && !file.isDeclarationFile
    for (const statement of file.statements) {
      if (api.isImportDeclaration(statement) && statement.importClause?.isTypeOnly) continue
      if (api.isExportDeclaration(statement) && statement.isTypeOnly) continue
      if (api.isImportDeclaration(statement) || api.isExportDeclaration(statement)) {
        const spec = statement.moduleSpecifier
        if (!spec || !api.isStringLiteralLike(spec)) continue
        const dependency = checker.getSymbolAtLocation(spec)?.declarations?.find(api.isSourceFile)
        if (dependency && moduleSet.has(dependency)) dependencies.add(dependency)
        else if (translationPackage(spec.text) || I18N_MODULE_NAME.test(spec.text)) direct = true
      }
    }
    const visit = (node: ts.Node): void => {
      if (direct) return
      if (api.isCallExpression(node)) {
        const { expression, arguments: args } = node
        if (
          args[0] &&
          api.isStringLiteralLike(args[0]) &&
          (expression.kind === api.SyntaxKind.ImportKeyword || (api.isIdentifier(expression) && expression.text === "require" && !checker.getSymbolAtLocation(expression))) &&
          translationPackage(args[0].text)
        )
          direct = true
      }
      if (api.isIdentifier(node) && AMBIENT_NAMES.has(node.text)) {
        const parent = node.parent
        if (
          (api.isCallExpression(parent) && parent.expression === node) ||
          ((api.isPropertyAccessExpression(parent) || api.isElementAccessExpression(parent)) && parent.expression === node)
        ) {
          const symbol = checker.getSymbolAtLocation(node)
          const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
          if (!decl || decl.getSourceFile().isDeclarationFile || (api.getCombinedModifierFlags(decl as ts.Declaration) & api.ModifierFlags.Ambient) !== 0) direct = true
        }
      }
      api.forEachChild(node, visit)
    }
    if (!direct && !file.isDeclarationFile) visit(file)
    result.set(file, { dependencies: [...dependencies], direct, external: api.isExternalModule(file) })
  }
  return result
}

const initialize = (
  execution: Execution,
  modules: ReadonlyMap<ts.SourceFile, ModuleInfo>,
  root: ts.SourceFile
): { readonly rows: readonly Completion[]; readonly order: readonly ts.SourceFile[] } => {
  const pending = new Set<ts.SourceFile>()
  const done = new Set<ts.SourceFile>()
  const order: ts.SourceFile[] = []
  const visit = (file: ts.SourceFile): void => {
    if (done.has(file)) return
    const ctx = { execution, env: execution.modules.get(file)!, depth: 0 }
    if (pending.has(file)) {
      markOpen(ctx, file, "Circular module initialization requires an unmodeled live-binding order.")
      return
    }
    pending.add(file)
    for (const dependency of modules.get(file)?.dependencies ?? []) visit(dependency)
    pending.delete(file)
    done.add(file)
    order.push(file)
  }
  visit(root)
  let rows: Completion[] = [{ state: freshState(), kind: "next", value: undefined }]
  for (const file of order) {
    const ctx = { execution, env: execution.modules.get(file)!, depth: 0 }
    for (const diagnostic of execution.program.program.getSyntacticDiagnostics(file)) {
      markOpen(ctx, file, `TypeScript could not parse source in the translation module: ${execution.program.ts.flattenDiagnosticMessageText(diagnostic.messageText, " ")}.`)
    }
    rows = cap(
      ctx,
      file,
      rows.flatMap((row) => (row.kind === "next" ? executeSourceFile(ctx, row.state) : [row]))
    )
    if (execution.exhausted || rows.every((row) => row.kind !== "next")) break
  }
  return { rows, order }
}

/** Lower project modules and execute finite translation-key paths over lexical cells and an alias-aware heap. */
export const lowerI18nProgram = (options: I18nProgramOptions): LoweredI18nProgram => {
  const prog = createDataflowProgram(options.ts, options.files)
  const paths = new Map<ts.SourceFile, string>()
  for (const input of options.files) {
    const file = prog.getSourceFile(input.path)
    if (file) paths.set(file, input.path)
  }
  const legacy = options.legacy ?? false
  const modules = discoverModules(prog, [...paths.keys()], legacy)
  const involved = new Set([...modules].filter(([, info]) => info.direct).map(([file]) => file))
  let changed = true
  while (changed) {
    changed = false
    for (const [file, info] of modules) {
      if (involved.has(file) || !info.dependencies.some((dependency) => involved.has(dependency))) continue
      involved.add(file)
      changed = true
    }
  }
  const uses = new Map<string, I18nKeyUse>()
  const open = new Map<string, I18nOpenObligation>()
  const activeFiles = new Set(paths.keys())
  let steps = 0
  for (const file of involved) {
    const envs = new Map([...modules].map(([source]) => [source, { cells: new Map(), module: source, isFunction: true } as Env]))
    const execution: Execution = {
      program: prog,
      modules: envs,
      uses,
      open,
      legacy,
      maxPaths: Math.max(1, Math.min(512, options.maxStates ?? 512)),
      maxSteps: Math.max(1, options.maxSteps ?? 50_000),
      ...(options.signal ? { signal: options.signal } : {}),
      pathOf: (sf) => paths.get(sf) ?? sf.fileName,
      activeFiles,
      nextId: 1,
      steps: 0,
      exhausted: false,
    }
    const ctx = { execution, env: envs.get(file)!, depth: 0 }
    if (options.signal?.aborted) {
      markOpen(ctx, file, "Translation analysis was cancelled.")
      break
    }
    const { rows, order } = initialize(execution, modules, file)
    for (const row of rows) {
      if (row.kind !== "next" || execution.exhausted) continue
      exploreI18nEntries(ctx, row.state, file, order, (source) => modules.get(source)?.external ?? true)
    }
    steps += execution.steps
  }
  return {
    uses: [...uses.values()].sort(
      (a, b) => (a.site?.file ?? "").localeCompare(b.site?.file ?? "") || (a.site?.line ?? 0) - (b.site?.line ?? 0) || (a.site?.column ?? 0) - (b.site?.column ?? 0)
    ),
    open: [...open.values()],
    steps,
    modules: involved.size,
  }
}
