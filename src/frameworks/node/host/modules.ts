import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { Node, SourceFile, Statement } from "../../../lang/ts"
import { resolveLocalTsImport } from "../../../verify/ast-utils"
import { hoist, hoistVar, statements, strictDirective } from "./control"
import { builtinModule, hostNamespace, namespaceMember } from "./host"
import { Environment, Uninitialized, callable, isRef, type Cell, type Code, type Ref, type Value } from "./model"
import type { Runtime } from "./runtime"
import { runCode } from "./scheduler"
import { Vm } from "./vm"

export interface Source {
  readonly path: string
  readonly ast: SourceFile
  readonly esm: boolean
}

const modified = (r: Runtime, node: Statement, kind: import("../../../lang/ts").SyntaxKind): boolean =>
  r.ts.canHaveModifiers(node) && (r.ts.getModifiers(node)?.some((token) => token.kind === kind) ?? false)
const named = (r: Runtime, node: Statement): boolean => modified(r, node, r.ts.SyntaxKind.ExportKeyword)
const isDefault = (r: Runtime, node: Statement): boolean => modified(r, node, r.ts.SyntaxKind.DefaultKeyword)

interface ModuleRecord {
  readonly source: Source
  readonly env: Environment
  readonly exports: Map<string, Cell>
  readonly cjs: Ref
  readonly namespace: Ref
}

export class Modules {
  readonly vm: Vm
  readonly modules = new Map<string, ModuleRecord>()
  readonly paths: ReadonlySet<string>
  readonly evaluating = new Set<string>()

  constructor(
    readonly r: Runtime,
    readonly sources: ReadonlyMap<string, Source>
  ) {
    this.paths = new Set(sources.keys())
    this.vm = new Vm(
      r,
      async (specifier, node) => await this.require(specifier, node),
      (stmt, value) => {
        const module = this.owner(stmt)
        if (stmt.isExportEquals) r.object(module.cjs).fields.set("exports", value)
        else module.exports.get("default")!.value = value
      }
    )
  }

  owner(node: Node): ModuleRecord {
    const file = node.getSourceFile().fileName.replace(/^\//, "")
    const record = this.modules.get(file)
    if (record === undefined) return this.r.unsupported(node, "The source's runtime module could not be resolved.")
    return record
  }

  async reserve(source: Source): Promise<ModuleRecord> {
    const old = this.modules.get(source.path)
    if (old !== undefined) return old
    const r = this.r
    const { ts } = r
    const exports = new Map<string, Cell>()
    const initial = r.alloc("object")
    const cjs = r.alloc("object")
    r.object(cjs).fields.set("exports", initial)
    const env = new Environment(undefined, source.esm ? undefined : initial, source.esm || strictDirective(ts, source.ast.statements))
    if (!source.esm) {
      env.values.set("global:module", { value: cjs })
      env.values.set("global:exports", { value: initial })
      env.values.set("global:__filename", { value: "/screenproof-project/" + source.path })
      env.values.set("global:__dirname", { value: "/screenproof-project/" + source.path.split("/").slice(0, -1).join("/") })
    }
    await hoistVar(this.vm, source.ast, env)
    await hoist(this.vm, source.ast.statements, env)
    for (const stmt of source.ast.statements) {
      if (ts.isExportAssignment(stmt) && !stmt.isExportEquals) exports.set("default", { value: Uninitialized })
      else if (named(r, stmt)) {
        if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined) {
          const name = stmt.name
          if (name === undefined) exports.set("default", { value: r.closure(stmt, env) })
          else exports.set(isDefault(r, stmt) ? "default" : name.text, env.find(await r.sourceBinding(name))!)
        } else if (ts.isVariableStatement(stmt)) {
          for (const decl of stmt.declarationList.declarations)
            if (ts.isIdentifier(decl.name)) {
              const cell = env.find(await r.sourceBinding(decl.name))
              if (cell !== undefined) exports.set(decl.name.text, cell)
            }
        }
      }
    }
    const namespace = r.alloc("namespace", { bindings: exports })
    const record = { source, env, exports, cjs, namespace }
    this.modules.set(source.path, record)
    r.modules.set(source.path, env)
    r.resources.set("local exports:" + source.path, namespace)
    r.resources.set("commonjs module:" + source.path, cjs)
    return record
  }

  target(from: Source, specifier: string): Source | undefined {
    const rel = resolveLocalTsImport(from.path, specifier, this.paths)
    return rel === undefined ? undefined : this.sources.get(rel)
  }

  private async require(specifier: string, node: Node): Promise<Value> {
    const owner = this.owner(node)
    if (owner.source.esm) return this.r.unsupported(node, "Bare require is unavailable in this ES module profile.")
    const native = builtinModule(specifier)
    if (native !== undefined) return hostNamespace(this.vm, native, true)
    const source = this.target(owner.source, specifier)
    if (source === undefined) return this.r.unsupported(node, "The required module '" + specifier + "' has no source projection.")
    if (source.esm) return this.r.unsupported(node, "CommonJS require of an ES module needs the synchronous ES evaluation contract.")
    const current = await this.reserve(source)
    if (!this.evaluating.has(source.path)) {
      await runCode(this.vm, this.initialize(source))
      if (!this.r.initialized.has(source.path)) return this.r.unsupported(node, "A CommonJS module suspended during require.")
    }
    return this.r.object(current.cjs).fields.get("exports")
  }

  private member(record: ModuleRecord, name: string, node: Node): Cell {
    const existing = record.exports.get(name)
    if (existing !== undefined) return existing
    if (!record.source.esm) {
      const value = this.r.object(record.cjs).fields.get("exports")
      if (name === "default") return { value }
      if (isRef(value)) return { value: this.vm.get(value, name, node) }
    }
    return this.r.unsupported(node, "The local module has no runtime export named '" + name + "'.")
  }

  private async bindImport(record: ModuleRecord, node: Node, cell: Cell): Promise<void> {
    const key = await this.r.sourceBinding(node)
    record.env.values.set(key, cell)
    record.env.readOnly.add(key)
  }

  async *initialize(source: Source): Code<Value> {
    const r = this.r
    const { ts } = r
    const record = await this.reserve(source)
    if (r.initialized.has(source.path)) return undefined
    if (this.evaluating.has(source.path)) return r.unsupported(source.ast, "Cyclic ES module evaluation needs a resolved initialization order.")
    this.evaluating.add(source.path)
    try {
      for (const line of source.ast.statements) {
        if (!ts.isImportDeclaration(line) && !ts.isExportDeclaration(line) && !ts.isImportEqualsDeclaration(line)) continue
        if (ts.isImportEqualsDeclaration(line)) {
          if (line.isTypeOnly) continue
          const expression = ts.isExternalModuleReference(line.moduleReference) ? line.moduleReference.expression : undefined
          if (expression === undefined || !ts.isStringLiteralLike(expression)) return r.unsupported(line, "This import assignment needs a resolved CommonJS reference.")
          await this.bindImport(record, line.name, { value: await this.require(expression.text, line) })
          continue
        }
        if (
          ts.isImportDeclaration(line) &&
          (isTypeOnlyImport(line.importClause) ||
            (line.importClause?.name === undefined &&
              line.importClause?.namedBindings !== undefined &&
              ts.isNamedImports(line.importClause.namedBindings) &&
              line.importClause.namedBindings.elements.length > 0 &&
              line.importClause.namedBindings.elements.every((element) => element.isTypeOnly)))
        )
          continue
        if (ts.isExportDeclaration(line) && line.isTypeOnly) continue
        const specifier = line.moduleSpecifier
        let importMember: ((name: string) => Cell) | undefined
        let namespace: Value
        if (specifier !== undefined) {
          const text = ts.isStringLiteralLike(specifier) ? specifier.text : undefined
          if (text === undefined) return r.unsupported(specifier, "The runtime import target is not a resolved string.")
          const native = builtinModule(text)
          if (native !== undefined) {
            namespace = hostNamespace(this.vm, native)
            importMember = (name) => ({ value: namespaceMember(this.vm, native, name, line) })
          } else {
            const dependency = this.target(source, text)
            if (dependency === undefined) return r.unsupported(line, "The imported module '" + text + "' has no source projection.")
            const child = await this.reserve(dependency)
            yield* this.initialize(dependency)
            namespace = child.namespace
            importMember = (name) => this.member(child, name, line)
          }
        }
        if (ts.isImportDeclaration(line)) {
          const clause = line.importClause
          if (clause?.name !== undefined) await this.bindImport(record, clause.name, importMember!("default"))
          const bindings = clause?.namedBindings
          if (bindings !== undefined && ts.isNamespaceImport(bindings)) await this.bindImport(record, bindings.name, { value: namespace })
          else if (bindings !== undefined)
            for (const element of bindings.elements) {
              if (!element.isTypeOnly) await this.bindImport(record, element.name, importMember!(element.propertyName?.text ?? element.name.text))
            }
        } else if (line.exportClause !== undefined) {
          if (ts.isNamespaceExport(line.exportClause)) record.exports.set(line.exportClause.name.text, { value: namespace })
          else
            for (const item of line.exportClause.elements) {
              if (item.isTypeOnly) continue
              const local = item.propertyName ?? item.name
              const target = await r.program.checker.getExportSpecifierLocalTargetSymbol(item)
              const declaration = target?.valueDeclaration ?? target?.declarations?.[0]
              const name = declaration === undefined ? local : ((declaration as { name?: Node }).name ?? local)
              const cell = importMember?.(local.text) ?? record.env.find(await r.sourceBinding(name))
              if (cell !== undefined) record.exports.set(item.name.text, cell)
              else r.issue(item, "The local export binding is not resolved.")
            }
        } else if (specifier !== undefined) {
          if (isRef(namespace) && r.object(namespace).bindings !== undefined) {
            for (const [name, cell] of r.object(namespace).bindings!) if (name !== "default" && !record.exports.has(name)) record.exports.set(name, cell)
          } else return r.unsupported(line, "Star export needs a resolved local module namespace.")
        }
      }
      yield* statements(this.vm, source.ast.statements, record.env)
      r.initialized.add(source.path)
      return undefined
    } finally {
      this.evaluating.delete(source.path)
    }
  }

  async entry(source: Source, name: string): Promise<Value> {
    const record = await this.reserve(source)
    const exported = record.exports.get(name)?.value
    if (exported !== undefined && exported !== Uninitialized) return exported
    const module = this.r.object(record.cjs).fields.get("exports")
    if (name === "default" && callable(module)) return module
    return isRef(module) ? this.r.object(module).fields.get(name) : undefined
  }
}
