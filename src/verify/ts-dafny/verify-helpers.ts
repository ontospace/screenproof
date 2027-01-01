// Transitive trust-boundary propagation and balanced-delimiter Dafny signature extraction for ts-dafny verification.
import type { IrExpr, IrFunction, IrModule, IrStmt, TrustBoundaryNote } from "./types"

const collectCallsFromExpr = (e: IrExpr, out: Set<string>): void => {
  switch (e.kind) {
    case "call":
      out.add(e.name)
      for (const a of e.args) collectCallsFromExpr(a, out)
      return
    case "binop":
      collectCallsFromExpr(e.left, out)
      collectCallsFromExpr(e.right, out)
      return
    case "unop":
    case "old":
      collectCallsFromExpr(e.expr, out)
      return
    case "ternary":
      collectCallsFromExpr(e.cond, out)
      collectCallsFromExpr(e.thenExpr, out)
      collectCallsFromExpr(e.elseExpr, out)
      return
    case "field":
    case "len":
      collectCallsFromExpr(e.target, out)
      return
    case "index":
      collectCallsFromExpr(e.target, out)
      collectCallsFromExpr(e.index, out)
      return
    case "let":
      collectCallsFromExpr(e.value, out)
      collectCallsFromExpr(e.body, out)
      return
    case "quant":
      collectCallsFromExpr(e.body, out)
      return
    case "seq":
    case "set":
    case "tuple":
      for (const el of e.elems) collectCallsFromExpr(el, out)
      return
    case "map":
      for (const en of e.entries) {
        collectCallsFromExpr(en.key, out)
        collectCallsFromExpr(en.value, out)
      }
      return
    case "record":
      for (const f of e.fields) collectCallsFromExpr(f.value, out)
      return
    case "recordUpdate":
      collectCallsFromExpr(e.base, out)
      for (const u of e.updates) collectCallsFromExpr(u.value, out)
      return
    case "datatypeCtor":
      for (const a of e.args) collectCallsFromExpr(a.value, out)
      return
    case "isVariant":
      collectCallsFromExpr(e.target, out)
      return
    default:
      return
  }
}

const collectCallsFromStmts = (stmts: readonly IrStmt[], out: Set<string>): void => {
  for (const s of stmts) {
    if (s.kind === "varDecl" && s.init !== undefined) collectCallsFromExpr(s.init, out)
    else if (s.kind === "assign") {
      if (s.index !== undefined) collectCallsFromExpr(s.index, out)
      collectCallsFromExpr(s.value, out)
    } else if (s.kind === "return" && s.value !== undefined) collectCallsFromExpr(s.value, out)
    else if (s.kind === "assert" || s.kind === "expr") collectCallsFromExpr(s.expr, out)
    else if (s.kind === "block") collectCallsFromStmts(s.stmts, out)
    else if (s.kind === "if") {
      collectCallsFromExpr(s.cond, out)
      collectCallsFromStmts(s.thenBranch, out)
      if (s.elseBranch !== undefined) collectCallsFromStmts(s.elseBranch, out)
    } else if (s.kind === "while") {
      collectCallsFromExpr(s.cond, out)
      for (const e of [...s.invariants, ...s.decreases]) collectCallsFromExpr(e, out)
      collectCallsFromStmts(s.body, out)
      if (s.step !== undefined) collectCallsFromStmts(s.step, out)
    }
  }
}

/** Propagate trust notes transitively from called helper functions and skipped/extern targets to contract-bearing callers. */
export const collectTransitiveTrustNotes = (mod: IrModule, contractFns: readonly IrFunction[]): readonly TrustBoundaryNote[] => {
  const byDafny = new Map(mod.functions.map((f) => [f.dafnyName, f]))
  const byName = new Map(mod.functions.map((f) => [f.name, f]))
  const modNotesByName = new Map<string, TrustBoundaryNote[]>()
  for (const n of mod.trustNotes) {
    const arr = modNotesByName.get(n.name) ?? []
    arr.push(n)
    modNotesByName.set(n.name, arr)
  }
  const out: TrustBoundaryNote[] = []
  const seenNote = new Set<string>()
  const addNote = (n: TrustBoundaryNote): void => {
    const key = `${n.name}:${n.line}:${n.kind}:${n.reason}`
    if (seenNote.has(key)) return
    seenNote.add(key)
    out.push(n)
  }
  for (const root of contractFns) {
    const visited = new Set<string>()
    const queue: IrFunction[] = [root]
    while (queue.length > 0) {
      const fn = queue.shift()!
      if (visited.has(fn.dafnyName)) continue
      visited.add(fn.dafnyName)
      for (const n of fn.trustNotes) addNote(n)
      const calls = new Set<string>()
      for (const e of [...fn.requires, ...fn.ensures, ...fn.decreases]) collectCallsFromExpr(e, calls)
      if (fn.bodyExpr !== undefined) collectCallsFromExpr(fn.bodyExpr, calls)
      collectCallsFromStmts(fn.body, calls)
      for (const calleeName of calls) {
        const callee = byDafny.get(calleeName) ?? byName.get(calleeName)
        if (callee !== undefined) {
          if (!visited.has(callee.dafnyName)) queue.push(callee)
        } else {
          const extNotes = modNotesByName.get(calleeName)
          if (extNotes !== undefined) for (const en of extNotes) addNote(en)
        }
      }
    }
  }
  return out
}

const DFY_TEMP_PATH_RE =
  /(?:(?:\/private)?\/var\/folders\/[^\s:'")\],;]*|\/tmp\/[^\s:'")\],;]*|[A-Za-z]:\\[^\s:'")\],;]*(?:Temp|screenproof|SP_|\.dfy)[^\s:'")\],;]*|screenproof-bayleaf-[A-Za-z0-9_-]*[\\/]?|screenproo[A-Za-z0-9_-]*|SP_[A-Za-z0-9_-]*)/g
const DFY_GEN_LOC_RE = /(?:<generated\.dfy>|[^\s:'"]+\.dfy)(?:\(\d+,\d+\))?:\s*(?:Error:\s*)?/g
const DFY_COMPILER_BUG_RE =
  /(?:<generated\.dfy>\(\d+,\d+\):\s*Error:|Function body type mismatch|type mismatch:\s*expected|boolean literal used as if it had type|unresolved identifier:|target is not a callable function|invalid Ident|Option<[^>]*>?|SeqIncludes|SeqIndexOf|StrIncludes|DafnyDt!)/

/** Replace raw Dafny compiler/lowering diagnostics and temp paths with clean TypeScript-level messages. */
export const humanizeDafnyDiagnostic = (text: string): string => {
  const scrubbed = text
    .replace(DFY_TEMP_PATH_RE, "")
    .replace(DFY_GEN_LOC_RE, "")
    .replace(/\bDafny\b/g, "verifier")
    .replace(/\\result\b/g, "result")
    .replace(/<==>/g, "if and only if")
    .replace(/==>/g, "implies")
    .replace(/\s+/g, " ")
    .trim()
  if (DFY_COMPILER_BUG_RE.test(text)) {
    const fnMatch = /Cannot soundly verify "([^"]+)"/.exec(scrubbed)
    const label = fnMatch?.[1] !== undefined ? ` "${fnMatch[1]}"` : ""
    return `Cannot soundly verify${label}: unsupported TypeScript construct or optional-type mismatch during lowering.`
  }
  return scrubbed.replace(/\b(?:Option<[^>\s]*>?|SeqIncludes|SeqIndexOf|SeqLastIndexOf|StrIncludes|StrIndexOf|DafnyDt!|poly!|\$Heap)\b/g, "unsupported value")
}

/** Scrub temporary `.dfy` filesystem paths and raw verifier compiler output from diagnostic text. */
export const scrubDafnyTempPaths = (text: string): string => humanizeDafnyDiagnostic(text)

/** Extract a member's balanced parameter list and all `requires` lines before the body-opening `{`. */
export const extractMemberSignatureHeader = (dfySource: string, dafnyName: string): { readonly params: string; readonly reqLines: readonly string[] } | undefined => {
  const escaped = dafnyName.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
  const headRe = new RegExp(`(?:method|function)\\s+${escaped}(?:<[^>]*>)?\\(`)
  const hit = headRe.exec(dfySource)
  if (hit === null) return undefined
  let i = hit.index + hit[0].length
  let depth = 1
  while (i < dfySource.length && depth > 0) {
    const ch = dfySource[i]!
    if (ch === "(") depth += 1
    else if (ch === ")") depth -= 1
    i += 1
  }
  if (depth !== 0) return undefined
  const params = dfySource.slice(hit.index + hit[0].length, i - 1)
  const rest = dfySource.slice(i)
  const reqLines: string[] = []
  for (const line of rest.split(/\r?\n/)) {
    const trimmed = line.trim()
    if (trimmed === "{" || trimmed.startsWith("{")) break
    if (/^requires\s+/.test(trimmed)) reqLines.push(`    ${trimmed}`)
  }
  return { params, reqLines }
}
