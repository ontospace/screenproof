// Fail when src/ contains a hand-written parser. Finds the loops that a scanner needs on the TypeScript tree
// and uses the type checker to tell strings from arrays. The allow-list names each exception with a reason.
import { readdirSync, readFileSync } from "node:fs"
import { createRequire } from "node:module"
import { dirname, join, relative, resolve } from "node:path"
import manifest from "tsrs/package.json" with { type: "json" }
import * as ts from "../src/lang/ts"

export interface ParserFinding {
  readonly file: string
  readonly line: number
  /** The enclosing named declaration. The allow-list uses it, because a line number moves. */
  readonly name: string
  readonly signal: string
}
export interface AllowedScanner {
  readonly file: string
  readonly name: string
  readonly reason: string
}
export interface ParserCheck {
  readonly findings: readonly ParserFinding[]
  /** Allow-list entries that match nothing. */
  readonly stale: readonly AllowedScanner[]
}

const CODE_UNIT_METHODS = new Set(["charAt", "charCodeAt", "codePointAt", "at"])
const SEARCH_METHODS = new Set(["indexOf", "search"])

const skipOuter = (node: ts.Node): ts.Node =>
  ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isSatisfiesExpression(node) ? skipOuter(node.expression) : node

const isLoop = (node: ts.Node): node is ts.IterationStatement =>
  ts.isForStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node) || ts.isForOfStatement(node) || ts.isForInStatement(node)

const nameOf = (node: ts.Node): string | undefined => {
  const { name } = node as ts.Node & { readonly name?: ts.Node }
  const named = ts.isVariableDeclaration(node) || ts.isFunctionDeclaration(node) || ts.isClassDeclaration(node) || ts.isMethodDeclaration(node) || ts.isPropertyDeclaration(node)
  return named && name !== undefined && ts.isIdentifier(name) ? name.text : undefined
}

/** Outer names joined with a dot, but only for declarations that hold the node in a function or a class. */
const enclosingName = (node: ts.Node): string => {
  const names: string[] = []
  for (let at: ts.Node | undefined = node.parent, child = node; at !== undefined; child = at, at = at.parent) {
    const name = nameOf(at)
    const holds = ts.isVariableDeclaration(at) ? at.initializer === child && /Function/.test(ts.SyntaxKind[skipOuter(child).kind]) : true
    if (name !== undefined && (holds || ts.isSourceFile(at.parent.parent.parent))) names.unshift(name)
  }
  return names.join(".") || "(module)"
}

/** Loops around the node. A function between them starts a new context, except a callback that runs inside the loop. */
const loopsAround = (node: ts.Node): readonly ts.IterationStatement[] => {
  const loops: ts.IterationStatement[] = []
  for (let child = node, at: ts.Node | undefined = node.parent; at !== undefined; child = at, at = at.parent) {
    if (!isLoop(at)) continue
    const once = (ts.isForStatement(at) && at.initializer === child) || ((ts.isForOfStatement(at) || ts.isForInStatement(at)) && at.statement !== child)
    if (!once) loops.push(at)
  }
  return loops
}

/** Names that an expression reads. */
const namesIn = (root: ts.Node): ReadonlySet<string> => {
  const out = new Set<string>()
  const visit = (node: ts.Node): void => {
    if (ts.isIdentifier(node)) out.add(node.text)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return out
}

const isAssignment = (node: ts.Node): node is ts.BinaryExpression =>
  ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment

/** Names that a loop assigns, and names that it declares again in each iteration. */
const changedIn = (loop: ts.Node, declared: boolean): ReadonlySet<string> => {
  const out = new Set<string>()
  const add = (target: ts.Node): void => namesIn(target).forEach((name) => out.add(name))
  const visit = (node: ts.Node): void => {
    if (isAssignment(node)) add(node.left)
    else if (ts.isPostfixUnaryExpression(node)) add(node.operand)
    else if (ts.isPrefixUnaryExpression(node) && (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)) add(node.operand)
    else if (declared && ts.isVariableDeclaration(node)) add(node.name)
    ts.forEachChild(node, visit)
  }
  visit(loop)
  return out
}

const parameterNames = (node: ts.Node): ReadonlySet<string> => {
  const out = new Set<string>()
  for (let at: ts.Node | undefined = node.parent; at !== undefined; at = at.parent) {
    if (!ts.isFunctionLike(at)) continue
    for (const parameter of (at as ts.FunctionLikeDeclarationBase).parameters) if (ts.isIdentifier(parameter.name)) out.add(parameter.name.text)
  }
  return out
}

interface Candidate {
  readonly node: ts.Node
  /** The expression that must be a string. Absent when the syntax is enough. */
  readonly text?: ts.Expression
  readonly signal: string
}

const methodCall = (node: ts.Node): { readonly receiver: ts.Expression; readonly method: string; readonly args: readonly ts.Expression[] } | undefined => {
  if (!ts.isCallExpression(node)) return undefined
  const callee = skipOuter(node.expression)
  return ts.isPropertyAccessExpression(callee) ? { receiver: callee.expression, method: callee.name.text, args: node.arguments } : undefined
}

/** `text[i] === "("`. This shows a string when a package type is not loaded and reads as `any`. */
const comparesCharacter = (node: ts.Node): boolean => {
  const { parent } = node
  if (!ts.isBinaryExpression(parent)) return false
  const other = skipOuter(parent.left === node ? parent.right : parent.left)
  return ts.isStringLiteralLike(other) && other.text.length === 1
}

/** True when the body compares the loop item with one character. */
const testsItem = (loop: ts.ForOfStatement): boolean => {
  const items = namesIn(loop.initializer)
  let found = false
  const visit = (node: ts.Node): void => {
    if (ts.isIdentifier(node) && items.has(node.text) && comparesCharacter(node)) found = true
    ts.forEachChild(node, visit)
  }
  visit(loop.statement)
  return found
}

const candidatesIn = (file: ts.SourceFile): readonly Candidate[] => {
  const out: Candidate[] = []
  const caches = { assigned: new Map<ts.Node, ReadonlySet<string>>(), declared: new Map<ts.Node, ReadonlySet<string>>() }
  const moves = (node: ts.Node, value: ts.Node, kind: keyof typeof caches = "declared"): boolean => {
    const names = [...namesIn(value)]
    return loopsAround(node).some((loop) => {
      const changed = caches[kind].get(loop) ?? changedIn(loop, kind === "declared")
      caches[kind].set(loop, changed)
      return names.some((name) => changed.has(name))
    })
  }
  const readAt = (node: ts.Node, text: ts.Expression, index: ts.Expression | undefined): void => {
    if (index === undefined) return
    if (moves(node, index)) out.push({ node, text, signal: "a loop reads a string at a moving index" })
    else if (comparesCharacter(node) && [...namesIn(index)].some((name) => parameterNames(node).has(name)))
      out.push({ node, text, signal: "a function tests a character at a cursor parameter" })
  }
  const visit = (node: ts.Node): void => {
    if (ts.isElementAccessExpression(node)) readAt(node, node.expression, node.argumentExpression)
    if (ts.isForOfStatement(node) && testsItem(node)) out.push({ node, text: node.expression, signal: "a loop tests each character of a string" })
    const call = methodCall(node)
    if (call !== undefined) {
      const [first, second] = call.args
      if (CODE_UNIT_METHODS.has(call.method)) readAt(node, call.receiver, first)
      if (SEARCH_METHODS.has(call.method) && loopsAround(node).length > 0 && ((second !== undefined && moves(node, second)) || moves(node, call.receiver, "assigned")))
        out.push({ node, text: call.receiver, signal: "a loop searches a string from a moving position" })
      if (call.method === "exec" && loopsAround(node).some((loop) => !ts.isForOfStatement(loop) && !ts.isForInStatement(loop) && namesInCondition(loop, node)))
        out.push({ node, signal: "a loop steps a regular expression over text" })
      if (call.method === "matchAll") out.push({ node, text: call.receiver, signal: "a global regular expression reads text as tokens" })
    }
    ts.forEachChild(node, visit)
  }
  visit(file)
  return out
}

/** True when the loop condition or step holds the call, or when the body assigns its result to a name of the condition. */
const namesInCondition = (loop: ts.Node, call: ts.Node): boolean => {
  const { expression, condition, incrementor } = loop as ts.Node & { readonly expression?: ts.Node; readonly condition?: ts.Node; readonly incrementor?: ts.Node }
  for (let at: ts.Node | undefined = call; at !== undefined && at !== loop; at = at.parent) {
    if (at === expression || at === condition || at === incrementor) return true
    if (isAssignment(at) && [...namesIn(at.left)].some((name) => [expression, condition].some((test) => test !== undefined && namesIn(test).has(name)))) return true
  }
  return expression?.kind === ts.SyntaxKind.TrueKeyword
}

const readsString = async (checker: ts.TypeChecker, node: ts.Node, text: ts.Expression): Promise<boolean> => {
  const type = await checker.getTypeAtLocation(text)
  if ((type.flags & ts.TypeFlags.Any) !== 0) return ts.isCallExpression(node) ? !SEARCH_METHODS.has(methodCall(node)?.method ?? "") : comparesCharacter(node)
  const members = type.isUnion() ? type.types : [type]
  return members.some((member) => (member.flags & ts.TypeFlags.StringLike) !== 0)
}

/** The tsrs platform package holds the library files. Every platform has the same files, so use the one that is installed. */
const libraryDirectory = (): string => {
  const { resolve: find } = createRequire(createRequire(import.meta.url).resolve("tsrs/package.json"))
  for (const name of Object.keys(manifest.optionalDependencies)) {
    try {
      return dirname(find(`${name}/package.json`))
    } catch {
      // This package is for another platform.
    }
  }
  throw new Error("No tsrs platform package is installed, so the language library is not available.")
}

/** The ECMAScript declarations. Without them, the result of `text.slice(1)` has no type. */
const languageLibrary = (): readonly { readonly path: string; readonly code: string }[] => {
  const directory = libraryDirectory()
  return readdirSync(directory)
    .filter((name) => /^lib\.es\d+(?:\.\w+)*\.d\.ts$/.test(name) && !name.endsWith(".full.d.ts"))
    .map((name) => ({ path: `/__lib/${name}`, code: readFileSync(join(directory, name), "utf8") }))
}

/** Check in-memory files. Paths are relative to the project root. */
export const findCustomParsers = async (sources: readonly { readonly path: string; readonly code: string }[], allowed: readonly AllowedScanner[]): Promise<ParserCheck> => {
  const program = await ts.createProgram([...languageLibrary(), ...sources.map(({ path, code }) => ({ path: `/${path}`, code }))], {
    target: ts.ScriptTarget.ESNext,
    module: 99,
    moduleResolution: 100,
    noLib: true,
    jsx: 4,
    strict: true,
    noEmit: true,
    noUncheckedIndexedAccess: true,
    types: [],
  })
  try {
    const all = new Map<string, ParserFinding>()
    for (const { path } of sources) {
      const file = program.getSourceFile(`/${path}`)!
      for (const { node, text, signal } of candidatesIn(file)) {
        if (text !== undefined && !(await readsString(program.checker, node, text))) continue
        const found = { file: path, line: file.getLineAndCharacterOfPosition(node.getStart(file)).line + 1, name: enclosingName(node), signal }
        const key = `${found.file}#${found.name}#${signal}`
        if (!all.has(key)) all.set(key, found)
      }
    }
    const used = new Set<AllowedScanner>()
    const findings = [...all.values()].filter((found) => {
      const entry = allowed.find((item) => item.file === found.file && (item.name === found.name || found.name.startsWith(`${item.name}.`)))
      if (entry !== undefined) used.add(entry)
      return entry === undefined
    })
    return { findings, stale: allowed.filter((entry) => !used.has(entry)) }
  } finally {
    await program.dispose()
  }
}

if (import.meta.main) {
  const root = resolve(import.meta.dir, "..")
  const { ALLOWED_SCANNERS } = await import("./custom-parsers-allowed")
  const sources = readdirSync(join(root, "src"), { recursive: true, withFileTypes: true })
    .filter((entry) => entry.isFile() && /\.tsx?$/.test(entry.name))
    .map((entry) => join(entry.parentPath, entry.name))
    .sort()
    .map((path) => ({ path: relative(root, path).replaceAll("\\", "/"), code: readFileSync(path, "utf8") }))
  const { findings, stale } = await findCustomParsers(sources, ALLOWED_SCANNERS)
  for (const { file, line, name, signal } of findings) console.error(`${file}:${line}: ${name}: ${signal}`)
  for (const { file, name } of stale) console.error(`scripts/custom-parsers-allowed.ts: no scanner is left for ${file} ${name}`)
  console.log(`check:parsers: ${findings.length} findings and ${stale.length} stale entries in ${sources.length} files`)
  await ts.closeCompiler()
  if (findings.length + stale.length > 0) process.exit(1)
}
