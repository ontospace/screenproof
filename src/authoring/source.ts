import type * as ts from "../lang/ts"
import type { ProjectSnapshot } from "../kernel/types"
import { createPluginAstSync, type PluginAstFile } from "../plugins/ast"
import { lineOf, loadTypeScript, type TsModule } from "../verify/ast-utils"
import { lowerTypeScriptToHir, type HirModule } from "../verify/hir"
import { buildCfg, createDataflowProgram, findLoops, runDataflow, type CfgGraph, type CfgLoop, type DataflowProgram, type DataflowResult } from "../verify/ts-dataflow/index"
import { createBindingResolver, type ImportBinding } from "./bindings"
import { lowerInteger, propertyValue } from "./values"
import type { Integer } from "./terms"

export interface SourceCall {
  readonly file: PluginAstFile
  readonly node: ts.CallExpression
  readonly location: string
  readonly binding?: ImportBinding
  /** Read a positional argument, optionally descending into a record. */
  readonly argument: (index: number, ...fields: readonly string[]) => Promise<ts.Expression | undefined>
  /** Lower a JS safe-integer expression and preserve unsupported inputs. */
  readonly integer: (index: number, ...fields: readonly string[]) => Promise<Integer>
}

export interface FunctionFlow {
  readonly graph: CfgGraph
  readonly loops: readonly CfgLoop[]
  readonly facts: DataflowResult
}

export interface SourceProject extends DataflowProgram {
  readonly files: readonly PluginAstFile[]
  readonly binding: (expression: ts.Expression) => Promise<ImportBinding | undefined>
  readonly calls: (target?: ImportBinding) => Promise<readonly SourceCall[]>
  readonly location: (node: ts.Node) => string
  readonly flow: (fn: ts.FunctionLikeDeclaration) => Promise<FunctionFlow>
  readonly hir: (file: PluginAstFile) => Promise<HirModule>
  readonly integer: (expression: ts.Expression | undefined) => Promise<Integer>
  readonly issues: readonly { readonly path: string; readonly reason: string }[]
}

const cacheNode = <K extends object, V>(cache: WeakMap<K, Promise<V>>, key: K, compute: () => Promise<V>): Promise<V> => {
  const hit = cache.get(key)
  if (hit) return hit
  const pending = compute()
  cache.set(key, pending)
  pending.catch(() => cache.delete(key))
  return pending
}

export const isSourcePath = (path: string): boolean => /\.[cm]?[tj]sx?$/i.test(path) && !/\.d\.[cm]?ts$/i.test(path)

/** A shared in-memory compiler program. Uses the supplied snapshot and a
 * small ambient library. Does not load a tsconfig, run code or read disk. */
export const createSourceProject = async (project: ProjectSnapshot, compiler?: TsModule): Promise<SourceProject> => {
  const ts = await loadTypeScript(compiler)
  if (!ts) throw new Error("TypeScript is required to lower project sources.")
  const issues: { path: string; reason: string }[] = []
  const inputs = project.files.filter(isSourcePath).flatMap((path) => {
    const code = project.readFile(path)
    if (code !== undefined) return [{ path, code }]
    issues.push({ path, reason: "Cannot read source." })
    return []
  })
  const p = await createDataflowProgram(ts, inputs)
  const binding = createBindingResolver(p)
  const paths = new Map<ts.SourceFile, string>()
  const files: PluginAstFile[] = []
  for (const { path, code } of inputs) {
    const sf = p.getSourceFile(path)
    if (!sf || p.program.getSyntacticDiagnostics(sf).length > 0) {
      issues.push({ path, reason: "Cannot build an unambiguous syntax tree." })
      continue
    }
    paths.set(sf, path)
    files.push(await createPluginAstSync(ts, path, code, sf))
  }

  const location = (node: ts.Node): string => {
    const sf = node.getSourceFile()
    return (paths.get(sf) ?? sf.fileName) + ":" + lineOf(sf, node)
  }
  const indexCalls = async (): Promise<readonly SourceCall[]> => {
    const out: SourceCall[] = []
    for (const file of files) {
      const calls: ts.CallExpression[] = []
      file.visit((n) => {
        if (ts.isCallExpression(n)) calls.push(n)
      })
      for (const n of calls) {
        const origin = await binding(n.expression)
        const argument = async (index: number, ...fields: readonly string[]): Promise<ts.Expression | undefined> => {
          if (!Number.isSafeInteger(index) || index < 0 || index >= n.arguments.length) return undefined
          for (let i = 0; i <= index; i++) if (ts.isSpreadElement(n.arguments[i]!)) return undefined
          return await propertyValue(p, n.arguments[index], ...fields)
        }
        out.push({
          file,
          node: n,
          location: location(n),
          ...(origin ? { binding: origin } : {}),
          argument,
          integer: async (index, ...fields) => await lowerInteger(p, await argument(index, ...fields)),
        })
      }
    }
    return out
  }
  let all: Promise<readonly SourceCall[]> | undefined
  const flowCache = new WeakMap<ts.FunctionLikeDeclaration, Promise<FunctionFlow>>()
  const hirCache = new WeakMap<ts.SourceFile, Promise<HirModule>>()
  return {
    ...p,
    files,
    binding,
    location,
    issues,
    integer: async (e) => await lowerInteger(p, e),
    calls: async (target) => {
      if (all === undefined) {
        all = indexCalls()
        all.catch(() => (all = undefined))
      }
      const found = await all
      return target ? found.filter((c) => c.binding?.from === target.from && c.binding.name === target.name) : found
    },
    flow: (fn) =>
      cacheNode(flowCache, fn, async () => {
        const graph = await buildCfg(p, fn)
        return { graph, loops: findLoops(graph), facts: await runDataflow(p, graph) }
      }),
    hir: (file) => cacheNode(hirCache, file.sourceFile, async () => await lowerTypeScriptToHir(file.code, file.path, file.sourceFile)),
  }
}
