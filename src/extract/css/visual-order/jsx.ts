import { flatMapAsync, mapAsync } from "../../../lang/ts/async"
import type { Node, SourceFile } from "../../../lang/ts"
import { isTsxRel, lineOf, resolveLocalTsImport, type TsModule } from "../../../verify/ast-utils"
import { readDeclaration, readExport, readName } from "../../../verify/jsx-audit/bindings"
import { makeModel, SourceExecution } from "../../../verify/jsx-audit/execution"
import { bounded, type Path, type State } from "../../../verify/jsx-audit/model"
import { exportSymbols, importsOf } from "../../../verify/jsx-audit/source-index"
import { getOrCreateDataflowProgram, type DataflowFile } from "../../../verify/ts-dataflow"
import { resolveCssPath } from "../paths"
import type { CssSite, CssSource } from "../syntax"
import { mountJsxDocument, type JsxDocument } from "./jsx-dom"
import { expandRender, JsxLayoutGap, visitRenderAssignments } from "./jsx-render"

export interface JsxLayoutRoot {
  readonly file: string
  readonly line: number
  readonly name: string
  readonly documents: readonly JsxDocument[]
  readonly issues: readonly (CssSite & { readonly reason: string })[]
}

export interface JsxLayoutOptions {
  readonly maxStates: number
  readonly signal?: AbortSignal
  readonly deadline?: number
  readonly onlyFiles?: ReadonlySet<string>
}

const rel = (file: SourceFile): string => (file.fileName.startsWith("/") ? file.fileName.slice(1) : file.fileName)
const atSite = (node: Node): CssSite => ({ file: rel(node.getSourceFile()), line: lineOf(node.getSourceFile(), node) })

const containsJsx = (ts: TsModule, node: Node): boolean => {
  if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node)) return true
  return ts.forEachChild(node, (child) => containsJsx(ts, child) || undefined) === true
}

const scriptEntries = async (execution: SourceExecution, state: State, source: SourceFile): Promise<readonly { name: string; values: readonly Path[] }[]> => {
  const { ts } = execution.model.program
  if (ts.isExternalModule(source)) {
    return await mapAsync(
      (await exportSymbols(execution.model, source)).filter(({ flags }) => (flags & (ts.SymbolFlags.Value | ts.SymbolFlags.Alias)) !== 0),
      async ({ name }) => ({ name, values: await readExport(execution.model, state, source, name) })
    )
  }
  return await flatMapAsync(source.statements, async (node) => {
    if (ts.isFunctionDeclaration(node) && node.name !== undefined && node.body !== undefined)
      return [{ name: node.name.text, values: await readDeclaration(execution.model, state, node, node) }]
    if (!ts.isVariableStatement(node)) return []
    return await flatMapAsync(node.declarationList.declarations, async ({ name }) =>
      ts.isIdentifier(name) ? [{ name: name.text, values: await readName(execution.model, state, name) }] : []
    )
  })
}

const cssFile = (path: string): boolean => path.toLowerCase().endsWith(".css")

export const lowerJsxDocuments = async (
  ts: TsModule,
  code: readonly DataflowFile[],
  files: ReadonlyMap<string, CssSource>,
  options: JsxLayoutOptions
): Promise<readonly JsxLayoutRoot[]> => {
  const paths = new Set(code.map(({ path }) => path))
  const program = await getOrCreateDataflowProgram(ts, code)
  const sources = [...paths].flatMap((path) => program.getSourceFile(path) ?? [])
  const model = makeModel(program, sources, paths, options, false)
  const execution = new SourceExecution(model)
  const output: JsxLayoutRoot[] = []
  let remaining = options.maxStates
  const spend = (): string | undefined => {
    if (options.signal?.aborted) return "JSX layout rendering was cancelled."
    if (options.deadline !== undefined && globalThis.performance.now() >= options.deadline) return "JSX layout reached its time limit."
    return remaining-- > 0 ? undefined : "JSX layout exceeded the configured rendering state budget."
  }
  for (const source of sources) {
    const owner = rel(source)
    if (!isTsxRel(owner) || !containsJsx(ts, source)) continue
    const css = new Map<string, CssSource>()
    const imports = new Set<string>()
    const unresolved: (CssSite & { reason: string })[] = []
    const collectModule = (module: SourceFile): void => {
      const path = rel(module)
      if (imports.has(path)) return
      imports.add(path)
      for (const { specifier, at } of importsOf(ts, module)) {
        if (cssFile(specifier)) {
          const ref = resolveCssPath(path, specifier)
          const sheet = ref === undefined ? undefined : files.get(ref)
          if (sheet !== undefined) css.set(sheet.filePath, sheet)
          else unresolved.push({ ...atSite(at), reason: `Imported stylesheet '${specifier}' is missing from the local snapshot.` })
        } else {
          const codePath = resolveLocalTsImport(path, specifier, paths)
          const child = codePath === undefined ? undefined : program.getSourceFile(codePath)
          if (child !== undefined) collectModule(child)
        }
      }
    }
    collectModule(source)
    if (
      options.onlyFiles !== undefined &&
      ![...imports].some((path) => options.onlyFiles?.has(path)) &&
      ![...options.onlyFiles].some((path) => cssFile(path) || path.toLowerCase().endsWith(".svg"))
    )
      continue
    const problem = spend()
    if (problem !== undefined) {
      output.push({ file: owner, line: 1, name: "JSX entry", documents: [], issues: [{ file: owner, line: 1, reason: problem }] })
      break
    }
    const syntactic = program.program.getSyntacticDiagnostics(source)[0]
    if (syntactic !== undefined) {
      output.push({
        file: owner,
        line: 1,
        name: "JSX entry",
        documents: [],
        issues: [{ file: owner, line: lineOf(source, syntactic.pos), reason: "JSX source contains a syntax error." }],
      })
      continue
    }
    const groups = new Map<string, { line: number; documents: JsxDocument[]; issues: (CssSite & { reason: string })[] }>()
    const getGroup = (name: string, at: Node) => {
      const present = groups.get(name)
      if (present !== undefined) return present
      const group = { line: at.getSourceFile() === source ? lineOf(source, at) : 1, documents: [], issues: [] }
      groups.set(name, group)
      return group
    }
    const recordGap = (messages: (CssSite & { reason: string })[], err: unknown): void => {
      if (!(err instanceof JsxLayoutGap)) throw err
      messages.push({ ...atSite(err.at), reason: err.message })
    }
    model.observed.gaps.length = 0
    const rootGap = (): (CssSite & { reason: string })[] => getGroup("JSX entry", source).issues
    for (const loaded of await execution.load(execution.start(source), source)) {
      if (loaded.value.kind === "throw") {
        rootGap().push({ file: owner, line: 1, reason: loaded.value.reason })
        continue
      }
      for (const entry of await scriptEntries(execution, loaded.state, source))
        for (const { state, value } of entry.values) {
          const at = value.kind === "function" ? value.fn : value.kind === "element" ? value.node : source
          const renderBearing = at !== source && containsJsx(ts, at)
          const returns =
            value.kind === "function"
              ? bounded(model, at, await flatMapAsync(await execution.entryArguments(state, value), async (args) => await execution.invoke(args.state, value, args.value, at)))
              : value.kind === "element" || value.kind === "record"
                ? [{ state, value }]
                : []
          for (const result of returns) {
            if (!renderBearing && result.value.kind !== "element" && result.value.kind !== "record") continue
            const group = getGroup(entry.name, at)
            try {
              const expansions = await expandRender(execution, result.state, result.value, at)
              for (const expanded of expansions)
                visitRenderAssignments(expanded, at, spend, (input) => {
                  try {
                    const document = mountJsxDocument(owner, at, expanded.value, expanded.state, input, [...css.values()], files)
                    if (document !== undefined) group.documents.push(document)
                  } catch (err) {
                    recordGap(group.issues, err)
                  }
                })
            } catch (err) {
              recordGap(group.issues, err)
            }
          }
        }
    }
    const executionGaps = model.observed.gaps.map(({ node, reason }) => ({ ...atSite(node), reason }))
    if (groups.size === 0 && (unresolved.length > 0 || executionGaps.length > 0)) getGroup("JSX entry", source)
    for (const [name, group] of groups) {
      const issues = [...group.issues, ...unresolved, ...executionGaps]
      if (group.documents.length > 0 || issues.length > 0) output.push({ file: owner, name, line: group.line, documents: group.documents, issues })
    }
  }
  return output
}
