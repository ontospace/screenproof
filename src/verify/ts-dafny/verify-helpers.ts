// Transitive trust-boundary propagation and balanced-delimiter Dafny signature extraction for ts-dafny verification.
import { childrenOf } from "./ir-children"
import { typeKey } from "./lower-type-shapes"
import type { IrExpr, IrFunction, IrModule, IrParam, IrStmt, TrustBoundaryNote } from "./types"

// All occurrences must transfer the same typed outputs. A call nested in a
// larger expression cannot inherit another occurrence's heap transfer.
type CallSites = Map<string, string | undefined>
const signature = (outputs?: readonly IrParam[]) => (outputs?.length ? JSON.stringify(outputs.map((p) => typeKey(p.type))) : undefined)
const collectCallsFromExpr = (e: IrExpr, out: CallSites, outputs?: readonly IrParam[]): void => {
  if (e.kind === "call") {
    const effect = signature(outputs)
    out.set(e.name, !out.has(e.name) || out.get(e.name) === effect ? effect : undefined)
  }
  for (const child of childrenOf(e)) collectCallsFromExpr(child, out)
}

const collectCallsFromStmts = (stmts: readonly IrStmt[], out: CallSites): void => {
  for (const s of stmts) {
    if (s.kind === "varDecl" && s.init !== undefined) collectCallsFromExpr(s.init, out, s.effects)
    else if (s.kind === "assign") {
      if (s.referenceTarget !== undefined) collectCallsFromExpr(s.referenceTarget, out)
      if (s.index !== undefined) collectCallsFromExpr(s.index, out)
      collectCallsFromExpr(s.value, out)
    } else if (s.kind === "return") {
      if (s.value !== undefined) collectCallsFromExpr(s.value, out)
      if (s.identity !== undefined) collectCallsFromExpr(s.identity, out)
    } else if (s.kind === "assert" || s.kind === "expr" || s.kind === "ghost") collectCallsFromExpr(s.expr, out)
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
  const functions = [...(mod.helperFunctions ?? []), ...mod.functions]
  const byDafny = new Map(functions.map((f) => [f.dafnyName, f]))
  const byName = new Map(functions.map((f) => [f.name, f]))
  const modNotesByName = new Map<string, TrustBoundaryNote[]>()
  for (const n of mod.trustNotes) {
    for (const name of new Set([n.name, n.dafnyName ?? n.name])) {
      const arr = modNotesByName.get(name) ?? []
      arr.push(n)
      modNotesByName.set(name, arr)
    }
  }
  const out: TrustBoundaryNote[] = []
  const seenNote = new Set<string>()
  const addNote = (n: TrustBoundaryNote): void => {
    const key = `${n.filePath}:${n.name}:${n.line}:${n.kind}:${n.reason}`
    if (seenNote.has(key)) return
    seenNote.add(key)
    out.push(n)
  }
  for (const root of contractFns) {
    const visited = new Set<IrFunction>()
    const queue: IrFunction[] = [root]
    while (queue.length > 0) {
      const fn = queue.shift()!
      if (visited.has(fn)) continue
      visited.add(fn)
      for (const n of fn.trustNotes) {
        if (n.check === "number-truthiness" && fn !== byDafny.get(fn.dafnyName)) continue
        addNote(n)
      }
      for (const name of fn.expandedCalls ?? []) {
        const lowered = byDafny.get(name)
        const original = mod.sourceFunctions?.get(name)
        const dependency = lowered?.ensures.length ? lowered : (original ?? lowered)
        if (dependency !== undefined) queue.push(dependency)
      }
      const calls: CallSites = new Map()
      for (const e of [...fn.requires, ...fn.ensures, ...fn.decreases]) collectCallsFromExpr(e, calls)
      if (fn.bodyExpr !== undefined) collectCallsFromExpr(fn.bodyExpr, calls)
      collectCallsFromStmts(fn.body, calls)
      for (const [calleeName, effects] of calls) {
        const callee = byDafny.get(calleeName) ?? byName.get(calleeName)
        if (callee !== undefined) {
          const outputs =
            callee.resultIdentityType && callee.resultIdentity && callee.postStateOutputs
              ? [{ name: callee.resultIdentity, type: callee.resultIdentityType }, ...callee.postStateOutputs]
              : undefined
          const transfer = fn.hasReferenceModel && callee.dafnyName === calleeName && callee.recursiveMap && effects && outputs && effects === signature(outputs)
          if (callee.hasReferenceModel && !transfer && fn === (byDafny.get(fn.dafnyName) ?? fn)) {
            addNote({
              name: fn.name,
              filePath: fn.filePath,
              line: fn.line,
              kind: "unlowerable-call",
              reason: `Call to "${callee.name}" needs to transfer object identities and heap updates across the call boundary.`,
            })
          }
          // Source-only edges in an expanded frame still carry trust notes.
          // Their statements already execute in the caller's heap model.
          if (fn === byDafny.get(fn.dafnyName) || !mod.sourceFunctions?.has(calleeName)) queue.push(callee)
          else queue.push(mod.sourceFunctions.get(calleeName)!)
        } else {
          const extNotes = modNotesByName.get(calleeName)
          if (extNotes !== undefined) for (const en of extNotes) addNote(en)
        }
      }
    }
  }
  return out
}

const DFY_GEN_LOC_RE = /(?:<generated\.dfy>|(?:(?:\/private)?\/var\/folders\/|\/tmp\/|[A-Za-z]:\\)?[^\s:'"()]+\.dfy)(?:\(\d+,\d+\))?:\s*(?:Error:\s*)?/gi
const DFY_ORPHAN_LOC_RE = /(?:^|[\s|]),\d+\):\s*(?:Error:\s*)?/g
const DFY_TEMP_PATH_RE =
  /(?:(?:\/private)?\/var\/folders\/[^\s:'")\],;]*|\/tmp\/[^\s:'")\],;]*|[A-Za-z]:\\[^\s:'")\],;]*(?:Temp|screenproof|SP_|\.dfy)[^\s:'")\],;]*|screenproof-bayleaf-[A-Za-z0-9_-]*[\\/]?|screenproo[A-Za-z0-9_-]*|SP_[A-Za-z0-9_-]*)/g
const DFY_SUMMARY_TAIL_RE = /\b\d+\s+(?:parse|resolution\/type|type)\s+errors?\s+detected(?:\s+in\s+\S*)?/gi
const DFY_BARE_EXT_RE = /(?:[^\s:'"()]*)?\.dfy\b/gi
const DFY_COMPILER_BUG_RE =
  /(?:<generated\.dfy>\(\d+,\d+\):\s*Error:|,\d+\):\s*Error:|Function body type mismatch|type mismatch:\s*expected|boolean literal used as if it had type|integer literal used as if it had type|string literal\b.*\bused as if it had type|Type or type parameter is not declared in this scope|unresolved identifier:|unresolved member|incorrect argument type|size operator expects a collection argument|arguments to\s+\S+\s+must be of a numeric type|target is not a callable function|not assignable to LHS|cannot declare identifier beginning with underscore|invalid Ident|invalid Suffix|invalid UnaryExpression|parse errors? detected|resolution\/type errors? detected|Option<[^>]*>?|SeqIncludes|SeqIndexOf|StrIncludes|DafnyDt!|DafnySeq!)/i

const classifyLoweringError = (raw: string): string => {
  if (/Type or type parameter is not declared in this scope|unresolved (?:identifier|member)/i.test(raw)) return "unresolved type or member during lowering"
  if (/parse errors? detected|invalid (?:Ident|Suffix|UnaryExpression)|cannot declare identifier beginning with underscore/i.test(raw)) return "unsupported syntax during lowering"
  if (/(?:type mismatch|literal.*used as if it had type|incorrect argument type|size operator expects|arguments to\s+\S+\s+must be|not assignable to LHS)/i.test(raw)) {
    return "incompatible type during lowering"
  }
  return "unsupported TypeScript construct or optional-type mismatch during lowering"
}

/** Replace raw Dafny compiler/lowering diagnostics and temp paths with clean TypeScript-level messages. */
export const humanizeDafnyDiagnostic = (text: string): string => {
  const scrubbed = text
    .replace(DFY_GEN_LOC_RE, " ")
    .replace(DFY_ORPHAN_LOC_RE, " ")
    .replace(DFY_TEMP_PATH_RE, "")
    .replace(DFY_SUMMARY_TAIL_RE, "")
    .replace(DFY_BARE_EXT_RE, "")
    .replace(/\bBayleaf\s+Dafny\b|\bBayleaf\b|\bDafny\b/gi, "verifier")
    .replace(/\bverifier\s+verifier\b/gi, "verifier")
    .replace(/\\result\b/g, "result")
    .replace(/<==>/g, "if and only if")
    .replace(/==>/g, "implies")
    .replace(/\s+/g, " ")
    .trim()
  if (DFY_COMPILER_BUG_RE.test(text)) {
    const fnMatch = /Cannot soundly verify "([^"]+)"/.exec(scrubbed)
    const label = fnMatch?.[1] !== undefined ? ` "${fnMatch[1]}"` : ""
    return `Cannot soundly verify${label}: ${classifyLoweringError(text)}.`
  }
  return scrubbed.replace(/\b(?:Option<[^>\s]*>?|SeqIncludes|SeqIndexOf|SeqLastIndexOf|StrIncludes|StrIndexOf|DafnyDt!|DafnySeq!|poly!|\$Heap)\b/g, "unsupported value")
}

/** Scrub temporary `.dfy` filesystem paths and raw verifier compiler output from diagnostic text. */
export const scrubDafnyTempPaths = (text: string): string => humanizeDafnyDiagnostic(text)
