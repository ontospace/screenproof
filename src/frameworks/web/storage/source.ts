import { isTypeOnlyImport } from "../../../lang/ts/compat"
import { URL } from "node:url"
import type { CallExpression, Expression, NewExpression, Node, SourceFile } from "../../../lang/ts"
import type { SourceBatch, SourceInput } from "../../../standard/define"
import { readCssDocument, type DocumentElement } from "../../../extract/css/document"
import { resolveLocalTsImport, unwrapExpr } from "../../../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../../verify/ts-dataflow"
import { atDocumentOffset } from "./html-scripts"
import { IDB, LOCK, RACE, STORAGE, TRANSFER, WAIT, inDocument, type StorageRule } from "./model"

export const origin = "https://screenproof.invalid"
const typedArrays = [
  "Int8Array",
  "Uint8Array",
  "Uint8ClampedArray",
  "Int16Array",
  "Uint16Array",
  "Int32Array",
  "Uint32Array",
  "Float16Array",
  "Float32Array",
  "Float64Array",
  "BigInt64Array",
  "BigUint64Array",
]

export const hostGlobals = new Set([
  ...typedArrays,
  "ArrayBuffer",
  "SharedArrayBuffer",
  "DataView",
  "OffscreenCanvas",
  "Atomics",
  "AbortController",
  "AbortSignal",
  "Worker",
  "SharedWorker",
  "MessageChannel",
  "MessagePort",
  "indexedDB",
  "navigator",
  "document",
  "location",
  "opener",
  "parent",
  "top",
  "localStorage",
  "sessionStorage",
  "crossOriginIsolated",
  "window",
  "self",
  "globalThis",
  "open",
  "postMessage",
  "addEventListener",
  "removeEventListener",
  "setTimeout",
  "clearTimeout",
  "queueMicrotask",
  "structuredClone",
  "fetch",
  "crypto",
])

export const relativeUrl = (owner: string, reference: string): string | undefined => {
  try {
    const url = new URL(reference, origin + "/" + owner)
    if (url.origin !== origin || url.username !== "" || url.password !== "") return undefined
    return decodeURIComponent(url.pathname.slice(1))
  } catch {
    return undefined
  }
}

export const fileOf = (source: SourceFile): string => (source.fileName.startsWith("/") ? source.fileName.slice(1) : source.fileName)

export interface Script {
  readonly path: string
  readonly module: boolean
  readonly deferred?: boolean
}

export interface DocumentPlan {
  readonly path: string
  readonly scripts: readonly Script[]
  readonly frames?: readonly string[]
  readonly incomplete?: string
}

interface Candidate {
  readonly node: Node
  readonly rules: readonly StorageRule[]
}

export interface Scene {
  readonly doc: DocumentPlan
  readonly paths: ReadonlySet<string>
  readonly candidates: readonly Candidate[]
  readonly libraryEntry?: string
}

export interface Project {
  readonly df: DataflowProgram
  readonly documents: ReadonlyMap<string, DocumentPlan>
  readonly files: ReadonlySet<string>
  readonly scriptUrls: ReadonlyMap<string, string>
  readonly scenes: readonly Scene[]
  readonly dependency: (owner: string, reference: string) => string | undefined
  readonly asset: (owner: string, reference: string) => string | undefined
}

export const ambient = async (df: DataflowProgram, node: Node): Promise<boolean> => {
  const sym = await df.symbolOf(node)
  if (sym === undefined) return true
  const d = sym.valueDeclaration
  if (d === undefined) return false
  // The shared program gives built-ins a declaration file and a synthetic
  // library declaration. An authored value shadows the host name.
  return d.getSourceFile().isDeclarationFile
}

const candidateRules = new Map<string, readonly StorageRule[]>([
  ["SharedArrayBuffer", [RACE, WAIT]],
  ["Atomics", [RACE, WAIT]],
  ["ArrayBuffer", [TRANSFER]],
  ["OffscreenCanvas", [TRANSFER]],
  ["structuredClone", [TRANSFER]],
  ["indexedDB", [IDB]],
  ["IDBDatabase", [IDB]],
  ["IDBTransaction", [IDB]],
  ["locks", [LOCK]],
  ["navigator", [LOCK]],
  ["localStorage", [STORAGE]],
  ["sessionStorage", [STORAGE]],
])

const selectCandidates = async (df: DataflowProgram, sf: SourceFile): Promise<Candidate[]> => {
  const { ts } = df
  const pending: { readonly node: Node; readonly rules: readonly StorageRule[]; readonly needsAmbient: boolean }[] = []
  const walk = (node: Node): void => {
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node)) {
      const rules = candidateRules.get(node.text)
      if (rules !== undefined) {
        const parent = node.parent
        const key = (ts.isPropertyAccessExpression(parent) && parent.name === node) || (ts.isElementAccessExpression(parent) && parent.argumentExpression === node)
        if (key) pending.push({ node, rules, needsAmbient: false })
        else if (ts.isIdentifier(node)) pending.push({ node, rules, needsAmbient: true })
      }
    }
    if (ts.isImportDeclaration(node) && ts.isStringLiteralLike(node.moduleSpecifier) && node.moduleSpecifier.text === "idb")
      pending.push({ node, rules: [IDB], needsAmbient: false })
    ts.forEachChild(node, walk)
  }
  walk(sf)
  const found: Candidate[] = []
  for (const item of pending) {
    if (!item.needsAmbient || (await ambient(df, item.node))) found.push({ node: item.node, rules: item.rules })
  }
  return found
}

export const imports = (df: DataflowProgram, sf: SourceFile): string[] => {
  const { ts } = df
  return sf.statements.flatMap((node) => {
    if (!ts.isImportDeclaration(node) && !ts.isExportDeclaration(node)) return []
    if (ts.isImportDeclaration(node) && isTypeOnlyImport(node.importClause)) return []
    if (ts.isExportDeclaration(node) && node.isTypeOnly) return []
    return node.moduleSpecifier !== undefined && ts.isStringLiteralLike(node.moduleSpecifier) ? [node.moduleSpecifier.text] : []
  })
}

const initializer = async (df: DataflowProgram, expr: Expression): Promise<Expression | undefined> => {
  const { ts } = df
  if (!ts.isIdentifier(expr)) return undefined
  const declaration = (await df.symbolOf(expr))?.valueDeclaration
  if (declaration === undefined || !ts.isVariableDeclaration(declaration) || (declaration.parent.flags & ts.NodeFlags.Const) === 0) return undefined
  return declaration.initializer
}

const unalias = async (df: DataflowProgram, expr: Expression): Promise<Expression> => {
  const visited = new Set<Expression>()
  let value = unwrapExpr(df.ts, expr)
  while (!visited.has(value)) {
    visited.add(value)
    const next = await initializer(df, value)
    if (next === undefined) return value
    value = unwrapExpr(df.ts, next)
  }
  return value
}

const platformName = async (df: DataflowProgram, target: Expression): Promise<string | undefined> => {
  const { ts } = df
  const value = await unalias(df, target)
  if (ts.isIdentifier(value) && (await ambient(df, value))) return value.text
  if (ts.isPropertyAccessExpression(value)) {
    const receiver = await unalias(df, value.expression)
    if (ts.isIdentifier(receiver) && (await ambient(df, receiver)) && ["window", "globalThis", "self"].includes(receiver.text)) return value.name.text
  }
  return undefined
}

interface ReferenceText {
  readonly url: string
  readonly moduleRelative: boolean
}

const literalReference = async (df: DataflowProgram, expr: Expression | undefined): Promise<ReferenceText | undefined> => {
  const { ts } = df
  if (expr === undefined) return undefined
  const e = await unalias(df, expr)
  if (ts.isStringLiteralLike(e)) return { url: e.text, moduleRelative: false }
  if (ts.isNewExpression(e) && (await platformName(df, e.expression)) === "URL") {
    const [specifier, base] = e.arguments ?? []
    const input = specifier === undefined ? undefined : await unalias(df, specifier)
    if (
      input !== undefined &&
      ts.isStringLiteralLike(input) &&
      base !== undefined &&
      ts.isPropertyAccessExpression(base) &&
      base.name.text === "url" &&
      ts.isMetaProperty(base.expression)
    )
      return { url: input.text, moduleRelative: true }
  }
  return undefined
}

interface References {
  readonly scripts: string[]
  readonly documents: string[]
}

const resourceTargets = new Set(["Worker", "SharedWorker", "open"])
const resourceRoots = new Set(["Worker", "SharedWorker", "open", "window", "globalThis", "self"])

const resourceReferences = async (df: DataflowProgram, sf: SourceFile, asset: Project["asset"], documentBases: readonly string[]): Promise<References> => {
  const { ts } = df
  const scripts: string[] = []
  const documents: string[] = []
  const path = fileOf(sf)
  const consts: { readonly name: string; readonly init: Expression }[] = []
  const sites: (NewExpression | CallExpression)[] = []
  const walk = (node: Node): void => {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined && (node.parent.flags & ts.NodeFlags.Const) !== 0)
      consts.push({ name: node.name.text, init: unwrapExpr(ts, node.initializer) })
    if (ts.isNewExpression(node) || ts.isCallExpression(node)) sites.push(node)
    ts.forEachChild(node, walk)
  }
  walk(sf)
  if (sites.length === 0) return { scripts, documents }
  const relevant = new Set(resourceRoots)
  let grew = true
  while (grew) {
    grew = false
    for (const c of consts) {
      if (relevant.has(c.name)) continue
      const match =
        (ts.isIdentifier(c.init) && relevant.has(c.init.text)) ||
        (ts.isPropertyAccessExpression(c.init) &&
          resourceTargets.has(c.init.name.text) &&
          ts.isIdentifier(unwrapExpr(ts, c.init.expression)) &&
          relevant.has(unwrapExpr(ts, c.init.expression).getText()))
      if (match) {
        relevant.add(c.name)
        grew = true
      }
    }
  }
  const couldMatch = (expr: Expression): boolean => {
    const u = unwrapExpr(ts, expr)
    if (ts.isIdentifier(u)) return relevant.has(u.text)
    if (ts.isPropertyAccessExpression(u)) return resourceTargets.has(u.name.text)
    return false
  }
  for (const node of sites) {
    if (!couldMatch(node.expression)) continue
    if (ts.isNewExpression(node) && ["Worker", "SharedWorker"].includes((await platformName(df, node.expression)) ?? "")) {
      const ref = await literalReference(df, node.arguments?.[0])
      if (ref !== undefined) {
        const bases = ref.moduleRelative ? [path] : [path, ...documentBases]
        for (const owner of bases) {
          const resolved = asset(owner, ref.url)
          if (resolved !== undefined) scripts.push(resolved)
        }
      }
    } else if (ts.isCallExpression(node) && (await platformName(df, node.expression)) === "open") {
      const ref = await literalReference(df, node.arguments[0])
      if (ref !== undefined) {
        const bases = ref.moduleRelative ? [path] : [path, ...documentBases]
        for (const owner of bases) {
          const resolved = relativeUrl(owner, ref.url)
          if (resolved !== undefined) documents.push(resolved)
        }
      }
    }
  }
  return { scripts, documents }
}

/** Template contents are inert: their scripts do not run and their frames do not load. */
const isInert = (element: DocumentElement): boolean => {
  for (let owner = element.parent; owner !== undefined; owner = owner.parent) if (owner.tag === "template") return true
  return false
}

const docPlan = (path: string, html: string, asset: Project["asset"], inline: SourceInput[]): DocumentPlan => {
  const parsed = readCssDocument({ filePath: path, source: html }, new Map())
  if (parsed === undefined) return { path, scripts: [], incomplete: "The document's script entries could not be resolved." }
  let incomplete: string | undefined
  const classic: Script[] = []
  const deferred: Script[] = []
  let index = 0
  for (const element of parsed.elements) {
    if (element.tag !== "script") continue
    index += 1
    if (isInert(element)) continue
    const body = element.raw
    const type = element.attributes.get("type")?.toLowerCase().trim()
    if (type !== undefined && type !== "module" && type !== "" && type !== "text/javascript" && type !== "application/javascript") continue
    const src = element.attributes.get("src")
    if (element.attributes.has("nomodule")) continue
    const script = src === undefined ? `${path}.screenproof-script-${index}.js` : asset(path, src)
    if (script === undefined || (src !== undefined && element.attributes.has("async")) || (src === undefined && body === undefined)) {
      incomplete = "The document contains an unavailable or asynchronously ordered script."
      continue
    }
    if (src === undefined && body !== undefined) inline.push({ path: script, code: atDocumentOffset(html, body.start, body.text) })
    const module = type === "module"
    const entries = module || (src !== undefined && element.attributes.has("defer")) ? deferred : classic
    entries.push({ path: script, module, deferred: entries === deferred })
  }
  if (parsed.elements.some((element) => element.tag === "base")) incomplete = "A document base URL changes runtime resource resolution."
  if (parsed.elements.some((element) => element.attributes.has("onload"))) incomplete = "An inline load handler requires full DOM event registration."
  const frames: string[] = []
  for (const frame of parsed.elements.filter((element) => element.tag === "iframe" && !isInert(element))) {
    const src = frame.attributes.get("src")
    const resolved = src === undefined ? undefined : relativeUrl(path, src)
    if (
      resolved === undefined ||
      frame.attributes.has("srcdoc") ||
      frame.attributes.has("sandbox") ||
      frame.attributes.has("credentialless") ||
      frame.attributes.get("loading") === "lazy"
    ) {
      incomplete = "An iframe needs unavailable URL, origin or lifecycle semantics."
      continue
    }
    frames.push(resolved)
  }
  return { path, scripts: [...classic, ...deferred], frames, incomplete }
}

export const lowerProject = async (ctx: SourceBatch): Promise<Project | undefined> => {
  const files = new Set(ctx.codeFiles.map((entry) => entry.path))
  const dependency = (owner: string, reference: string): string | undefined => resolveLocalTsImport(owner, reference, files)
  const asset = (owner: string, reference: string): string | undefined => {
    const path = relativeUrl(owner, reference)
    if (path === undefined) return undefined
    return files.has(path) ? path : dependency("index.html", "./" + path)
  }
  const documents = new Map<string, DocumentPlan>()
  const inline: SourceInput[] = []
  for (const path of ctx.opts.project.files) {
    if (!(path.endsWith(".html") || path.endsWith(".htm"))) continue
    const code = ctx.opts.project.readFile(path)
    if (code !== undefined) documents.set(path, docPlan(path, code, asset, inline))
  }
  // A script loaded by an HTML module tag has its own top-level scope
  // even if its source contains no import or export declarations.
  const moduleScripts = new Set([...documents.values()].flatMap((doc) => doc.scripts.filter((script) => script.module).map((script) => script.path)))
  const scriptUrls = new Map<string, string>()
  for (const item of inline) {
    files.add(item.path)
    const doc = [...documents.values()].find((entry) => entry.scripts.some((script) => script.path === item.path))!
    scriptUrls.set(item.path, doc.path)
  }
  const sources = [...ctx.codeFiles, ...inline]
  const inputs = moduleScripts.size === 0 ? sources : sources.map((file) => (moduleScripts.has(file.path) ? { ...file, code: file.code + "\nexport {};\n" } : file))
  const df = await getOrCreateDataflowProgram(ctx.ts, inputs)
  const byFile = new Map<string, Candidate[]>()
  const links = new Map<string, References>()
  const subordinate = new Set<string>()
  for (const [path, doc] of documents) {
    for (const script of doc.scripts) subordinate.add(script.path)
    links.set(path, { scripts: doc.scripts.map((script) => script.path), documents: [...(doc.frames ?? [])] })
  }
  for (const path of files) {
    const sf = df.getSourceFile(path)
    if (sf === undefined) continue
    const document = scriptUrls.get(path)
    if (document !== undefined) inDocument(sf, document)
    byFile.set(path, await selectCandidates(df, sf))
    const bases = [...documents.values()].filter((entry) => entry.scripts.some((script) => script.path === path)).map((entry) => entry.path)
    const references = await resourceReferences(df, sf, asset, bases)
    for (const specifier of imports(df, sf)) {
      const target = dependency(path, specifier)
      if (target !== undefined) references.scripts.push(target)
    }
    for (const script of references.scripts) subordinate.add(script)
    links.set(path, references)
  }
  if (![...byFile.values()].some((rows) => rows.length > 0)) return undefined
  const seen = new Set<string>()
  const makeScene = (doc: DocumentPlan, libraryEntry?: string): Scene | undefined => {
    const paths = new Set<string>()
    const visit = (path: string): void => {
      if (paths.has(path)) return
      paths.add(path)
      seen.add(path)
      const refs = links.get(path)
      if (refs === undefined) return
      for (const next of [...refs.scripts, ...refs.documents]) visit(next)
    }
    visit(doc.path)
    const candidates = [...paths].flatMap((path) => byFile.get(path) ?? [])
    return candidates.length === 0 ? undefined : { doc, paths, candidates, libraryEntry }
  }
  const scenes = [...documents.values()].flatMap((doc) => makeScene(doc) ?? [])
  const ordered = [...files].sort((a, b) => Number(subordinate.has(a)) - Number(subordinate.has(b)))
  for (const path of ordered) {
    if (seen.has(path)) continue
    const sf = df.getSourceFile(path)
    if (sf === undefined) continue
    const scene = makeScene({ path, scripts: [{ path, module: df.ts.isExternalModule(sf) }] }, path)
    if (scene !== undefined) scenes.push(scene)
  }
  return { df, documents, files, scriptUrls, scenes, dependency, asset }
}
