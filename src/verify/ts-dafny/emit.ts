// Emits clean self-contained Dafny .dfy source from ts-dafny IR using TsPrelude definitions.
import { formatIrType } from "./lower-types"
import type { EmitDafnyResult, IrExpr, IrFunction, IrModule, IrStmt, IrTypeDecl } from "./types"

// Exact verified helper snippets copied from specs/core/TsPrelude.dfy so emitted .dfy files are 100% self-contained.
const PRELUDE_SNIPPETS: Readonly<Record<string, { readonly deps: readonly string[]; readonly code: string }>> = {
  Option: {
    deps: [],
    code: "datatype Option<T> = None | Some(value: T)",
  },
  Result: {
    deps: [],
    code: "datatype Result<T, E> = Ok(value: T) | Err(error: E)",
  },
  OptionGetOr: {
    deps: ["Option"],
    code: "function OptionGetOr<T>(o: Option<T>, fallback: T): T { match o { case Some(v) => v case None => fallback } }",
  },
  OptionIsSome: {
    deps: ["Option"],
    code: "predicate OptionIsSome<T>(o: Option<T>) { o.Some? }",
  },
  MathMin: {
    deps: [],
    code: "function MathMin(a: int, b: int): int { if a <= b then a else b }",
  },
  MathMax: {
    deps: [],
    code: "function MathMax(a: int, b: int): int { if a >= b then a else b }",
  },
  MathAbs: {
    deps: [],
    code: "function MathAbs(a: int): int { if a < 0 then -a else a }",
  },
  MathClamp: {
    deps: [],
    code: "function MathClamp(x: int, lo: int, hi: int): int requires lo <= hi ensures lo <= MathClamp(x, lo, hi) && MathClamp(x, lo, hi) <= hi { if x < lo then lo else if x > hi then hi else x }",
  },
  MathFloor: {
    deps: [],
    code: "function MathFloor(x: real): int { x.Floor }",
  },
  MathCeil: {
    deps: [],
    code: "function MathCeil(x: real): int { -((-x).Floor) }",
  },
  MathTrunc: {
    deps: [],
    code: "function MathTrunc(x: real): int { if x >= 0.0 then x.Floor else -((-x).Floor) }",
  },
  SeqClampIndex: {
    deps: [],
    code: "function SeqClampIndex(len: int, idx: int): int requires len >= 0 ensures 0 <= SeqClampIndex(len, idx) && SeqClampIndex(len, idx) <= len { var raw := if idx < 0 then len + idx else idx; if raw < 0 then 0 else if raw > len then len else raw }",
  },
  SeqSlice: {
    deps: ["SeqClampIndex"],
    code: "function SeqSlice<T>(s: seq<T>, start: int, end: int): seq<T> ensures |SeqSlice(s, start, end)| <= |s| { var lo := SeqClampIndex(|s|, start); var hi := SeqClampIndex(|s|, end); if lo >= hi then [] else s[lo..hi] }",
  },
  SeqAt: {
    deps: ["Option"],
    code: "function SeqAt<T>(s: seq<T>, i: int): Option<T> { if 0 <= i && i < |s| then Some(s[i]) else None }",
  },
  SeqIncludes: {
    deps: [],
    code: "predicate SeqIncludes<T(==)>(s: seq<T>, x: T) { x in s }",
  },
  SeqIndexOfFrom: {
    deps: [],
    code: "function SeqIndexOfFrom<T(==)>(s: seq<T>, x: T, from: nat): int requires from <= |s| ensures SeqIndexOfFrom(s, x, from) == -1 || (from <= SeqIndexOfFrom(s, x, from) && SeqIndexOfFrom(s, x, from) < |s|) ensures SeqIndexOfFrom(s, x, from) >= 0 ==> s[SeqIndexOfFrom(s, x, from)] == x decreases |s| - from { if from == |s| then -1 else if s[from] == x then from else SeqIndexOfFrom(s, x, from + 1) }",
  },
  SeqIndexOf: {
    deps: ["SeqIndexOfFrom"],
    code: "function SeqIndexOf<T(==)>(s: seq<T>, x: T): int ensures SeqIndexOf(s, x) == -1 || (0 <= SeqIndexOf(s, x) && SeqIndexOf(s, x) < |s|) ensures SeqIndexOf(s, x) >= 0 ==> s[SeqIndexOf(s, x)] == x { SeqIndexOfFrom(s, x, 0) }",
  },
  SeqLastIndexOfAt: {
    deps: [],
    code: "function SeqLastIndexOfAt<T(==)>(s: seq<T>, x: T, idx: int): int requires idx < |s| ensures SeqLastIndexOfAt(s, x, idx) == -1 || (0 <= SeqLastIndexOfAt(s, x, idx) && SeqLastIndexOfAt(s, x, idx) <= idx) ensures SeqLastIndexOfAt(s, x, idx) >= 0 ==> s[SeqLastIndexOfAt(s, x, idx)] == x decreases if idx < 0 then 0 else idx + 1 { if idx < 0 then -1 else if s[idx] == x then idx else SeqLastIndexOfAt(s, x, idx - 1) }",
  },
  SeqLastIndexOf: {
    deps: ["SeqLastIndexOfAt"],
    code: "function SeqLastIndexOf<T(==)>(s: seq<T>, x: T): int ensures SeqLastIndexOf(s, x) == -1 || (0 <= SeqLastIndexOf(s, x) && SeqLastIndexOf(s, x) < |s|) { SeqLastIndexOfAt(s, x, |s| - 1) }",
  },
  StrStartsWith: {
    deps: [],
    code: "predicate StrStartsWith(s: string, prefix: string) { |prefix| <= |s| && s[..|prefix|] == prefix }",
  },
  StrEndsWith: {
    deps: [],
    code: "predicate StrEndsWith(s: string, suffix: string) { |suffix| <= |s| && s[|s| - |suffix|..] == suffix }",
  },
  StrIndexOfFrom: {
    deps: [],
    code: "function StrIndexOfFrom(s: string, sub: string, from: nat): int requires from <= |s| ensures StrIndexOfFrom(s, sub, from) == -1 || (from <= StrIndexOfFrom(s, sub, from) && StrIndexOfFrom(s, sub, from) + |sub| <= |s|) decreases |s| - from { if from + |sub| > |s| then -1 else if s[from..from + |sub|] == sub then from else StrIndexOfFrom(s, sub, from + 1) }",
  },
  StrIndexOf: {
    deps: ["StrIndexOfFrom"],
    code: "function StrIndexOf(s: string, sub: string): int ensures StrIndexOf(s, sub) == -1 || (0 <= StrIndexOf(s, sub) && StrIndexOf(s, sub) + |sub| <= |s|) { StrIndexOfFrom(s, sub, 0) }",
  },
  StrIncludes: {
    deps: ["StrIndexOf"],
    code: "predicate StrIncludes(s: string, sub: string) { StrIndexOf(s, sub) >= 0 }",
  },
  IsWsChar: {
    deps: [],
    code: "predicate IsWsChar(c: char) { c == ' ' || c == '\\t' || c == '\\n' || c == '\\r' }",
  },
  StrTrimLeft: {
    deps: ["IsWsChar"],
    code: 'function StrTrimLeft(s: string): string ensures |StrTrimLeft(s)| <= |s| decreases |s| { if |s| == 0 then "" else if IsWsChar(s[0]) then StrTrimLeft(s[1..]) else s }',
  },
  StrTrimRight: {
    deps: ["IsWsChar"],
    code: 'function StrTrimRight(s: string): string ensures |StrTrimRight(s)| <= |s| decreases |s| { if |s| == 0 then "" else if IsWsChar(s[|s| - 1]) then StrTrimRight(s[..|s| - 1]) else s }',
  },
  StrTrim: {
    deps: ["StrTrimLeft", "StrTrimRight"],
    code: "function StrTrim(s: string): string ensures |StrTrim(s)| <= |s| { StrTrimRight(StrTrimLeft(s)) }",
  },
  StrSlice: {
    deps: ["SeqSlice"],
    code: "function StrSlice(s: string, start: int, end: int): string ensures |StrSlice(s, start, end)| <= |s| { SeqSlice(s, start, end) }",
  },
  StrJoin: {
    deps: [],
    code: 'function StrJoin(parts: seq<string>, sep: string): string decreases |parts| { if |parts| == 0 then "" else if |parts| == 1 then parts[0] else parts[0] + sep + StrJoin(parts[1..], sep) }',
  },
  StrSplitNonEmpty: {
    deps: ["StrIndexOf"],
    code: "function StrSplitNonEmpty(s: string, sep: string): seq<string> requires |sep| > 0 ensures |StrSplitNonEmpty(s, sep)| >= 1 decreases |s| { var idx := StrIndexOf(s, sep); if idx < 0 then [s] else [s[..idx]] + StrSplitNonEmpty(s[idx + |sep|..], sep) }",
  },
  StrSplit: {
    deps: ["StrSplitNonEmpty"],
    code: "function StrSplit(s: string, sep: string): seq<string> { if |sep| == 0 then [] else StrSplitNonEmpty(s, sep) }",
  },
  CharToLower: {
    deps: [],
    code: "function CharToLower(c: char): char { if 'A' <= c && c <= 'Z' then ((c as int) + 32) as char else c }",
  },
  CharToUpper: {
    deps: [],
    code: "function CharToUpper(c: char): char { if 'a' <= c && c <= 'z' then ((c as int) - 32) as char else c }",
  },
  StrToLower: {
    deps: ["CharToLower"],
    code: 'function StrToLower(s: string): string ensures |StrToLower(s)| == |s| decreases |s| { if |s| == 0 then "" else [CharToLower(s[0])] + StrToLower(s[1..]) }',
  },
  StrToUpper: {
    deps: ["CharToUpper"],
    code: 'function StrToUpper(s: string): string ensures |StrToUpper(s)| == |s| decreases |s| { if |s| == 0 then "" else [CharToUpper(s[0])] + StrToUpper(s[1..]) }',
  },
}

const escapeDafnyString = (s: string): string => `"${s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n").replace(/\r/g, "\\r").replace(/\t/g, "\\t")}"`

const formatReal = (n: number, raw?: string): string => {
  if (raw !== undefined && raw.includes(".")) return raw
  return Number.isInteger(n) ? `${n}.0` : String(n)
}

const exprMentionsReal = (e: IrExpr, realNames: ReadonlySet<string>): boolean => {
  switch (e.kind) {
    case "real":
      return true
    case "var":
      return realNames.has(e.name)
    case "unop":
      return exprMentionsReal(e.expr, realNames)
    case "binop":
      return exprMentionsReal(e.left, realNames) || exprMentionsReal(e.right, realNames)
    case "ternary":
      return exprMentionsReal(e.thenExpr, realNames) || exprMentionsReal(e.elseExpr, realNames)
    case "call":
      return e.args.some((a) => exprMentionsReal(a, realNames))
    default:
      return false
  }
}

const emitExpr = (e: IrExpr, realNames: ReadonlySet<string>, coerceReal = false): string => {
  switch (e.kind) {
    case "int":
      return coerceReal ? `${e.value}.0` : String(e.value)
    case "real":
      return formatReal(e.value, e.raw)
    case "bool":
      return e.value ? "true" : "false"
    case "string":
      return escapeDafnyString(e.value)
    case "null":
      return "None"
    case "result":
      return "result"
    case "var":
      return e.name
    case "old":
      return `old(${emitExpr(e.expr, realNames)})`
    case "field":
      return `${emitExpr(e.target, realNames)}.${e.field}`
    case "index":
      return `${emitExpr(e.target, realNames)}[${emitExpr(e.index, realNames)}]`
    case "len":
      return `|${emitExpr(e.target, realNames)}|`
    case "unop":
      return e.op === "!" ? `!(${emitExpr(e.expr, realNames)})` : `-(${emitExpr(e.expr, realNames, coerceReal)})`
    case "binop": {
      const isCmpOrArith =
        e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/" || e.op === "<" || e.op === "<=" || e.op === ">" || e.op === ">=" || e.op === "==" || e.op === "!="
      const needReal = isCmpOrArith && (exprMentionsReal(e.left, realNames) || exprMentionsReal(e.right, realNames))
      const l = emitExpr(e.left, realNames, needReal)
      const r = emitExpr(e.right, realNames, needReal)
      return `(${l} ${e.op} ${r})`
    }
    case "ternary": {
      const needReal = coerceReal || exprMentionsReal(e.thenExpr, realNames) || exprMentionsReal(e.elseExpr, realNames)
      return `(if ${emitExpr(e.cond, realNames)} then ${emitExpr(e.thenExpr, realNames, needReal)} else ${emitExpr(e.elseExpr, realNames, needReal)})`
    }
    case "let":
      return `(var ${e.name} := ${emitExpr(e.value, realNames)}; ${emitExpr(e.body, realNames, coerceReal)})`
    case "call":
      return `${e.name}(${e.args.map((a) => emitExpr(a, realNames)).join(", ")})`
    case "seq":
      return `[${e.elems.map((el) => emitExpr(el, realNames, coerceReal)).join(", ")}]`
    case "set":
      return `{${e.elems.map((el) => emitExpr(el, realNames)).join(", ")}}`
    case "map":
      return `map[${e.entries.map((en) => `${emitExpr(en.key, realNames)} := ${emitExpr(en.value, realNames)}`).join(", ")}]`
    case "tuple":
      return `(${e.elems.map((el) => emitExpr(el, realNames)).join(", ")})`
    case "record":
      return e.typeName.length > 0 ? `${e.typeName}(${e.fields.map((f) => emitExpr(f.value, realNames)).join(", ")})` : `0`
    case "recordUpdate":
      return `${emitExpr(e.base, realNames)}.(${e.updates.map((u) => `${u.name} := ${emitExpr(u.value, realNames)}`).join(", ")})`
    case "datatypeCtor":
      return `${e.ctorName}(${e.args.map((a) => emitExpr(a.value, realNames)).join(", ")})`
    case "isVariant":
      return `${emitExpr(e.target, realNames)}.${e.ctorName}?`
    case "quant": {
      const vars = e.vars.map((v) => (v.type !== undefined ? `${v.name}: ${formatIrType(v.type)}` : v.name)).join(", ")
      return `(${e.quantifier} ${vars} :: ${emitExpr(e.body, realNames)})`
    }
    case "raw":
      return e.code
  }
}

const emitStmt = (s: IrStmt, indent: string, realNames: ReadonlySet<string>, retIsReal: boolean, isVoid: boolean): readonly string[] => {
  switch (s.kind) {
    case "varDecl": {
      const ty = s.type !== undefined ? `: ${formatIrType(s.type)}` : ""
      if (s.init === undefined) return [`${indent}var ${s.name}${ty};`]
      const valReal = s.type?.kind === "prim" && s.type.name === "real"
      return [`${indent}var ${s.name}${ty} := ${emitExpr(s.init, realNames, valReal)};`]
    }
    case "assign":
      return s.index !== undefined
        ? [`${indent}${s.target} := ${s.target}[${emitExpr(s.index, realNames)} := ${emitExpr(s.value, realNames)}];`]
        : [`${indent}${s.target} := ${emitExpr(s.value, realNames, realNames.has(s.target))};`]
    case "return":
      if (s.value === undefined || isVoid) return [`${indent}return;`]
      return [`${indent}result := ${emitExpr(s.value, realNames, retIsReal)};`, `${indent}return;`]
    case "break":
      return [`${indent}break;`]
    case "continue":
      return [`${indent}continue;`]
    case "assert":
      return [`${indent}assert ${emitExpr(s.expr, realNames)};`]
    case "ghost":
      return [`${indent}ghost ${s.code}`]
    case "havoc": {
      const ty = s.type !== undefined ? `: ${formatIrType(s.type)}` : ""
      return [`${indent}var ${s.target}${ty} :| true;`]
    }
    case "expr":
      return [`${indent}// expr: ${emitExpr(s.expr, realNames)}`]
    case "block":
      return s.stmts.flatMap((st) => emitStmt(st, indent, realNames, retIsReal, isVoid))
    case "if": {
      const lines = [`${indent}if ${emitExpr(s.cond, realNames)} {`]
      for (const st of s.thenBranch) lines.push(...emitStmt(st, `${indent}  `, realNames, retIsReal, isVoid))
      if (s.elseBranch !== undefined && s.elseBranch.length > 0) {
        lines.push(`${indent}} else {`)
        for (const st of s.elseBranch) lines.push(...emitStmt(st, `${indent}  `, realNames, retIsReal, isVoid))
      }
      lines.push(`${indent}}`)
      return lines
    }
    case "while": {
      const lines = [`${indent}while ${emitExpr(s.cond, realNames)}`]
      for (const inv of s.invariants) lines.push(`${indent}  invariant ${emitExpr(inv, realNames)}`)
      for (const dec of s.decreases) lines.push(`${indent}  decreases ${emitExpr(dec, realNames)}`)
      lines.push(`${indent}{`)
      for (const st of s.body) lines.push(...emitStmt(st, `${indent}  `, realNames, retIsReal, isVoid))
      for (const st of s.step ?? []) lines.push(...emitStmt(st, `${indent}  `, realNames, retIsReal, isVoid))
      lines.push(`${indent}}`)
      return lines
    }
  }
}

const emitTypeDecl = (d: IrTypeDecl): string => {
  const tp = d.kind !== "opaque" && d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : ""
  switch (d.kind) {
    case "alias":
      return `  type ${d.name}${tp} = ${formatIrType(d.target)}`
    case "record":
      return `  datatype ${d.name}${tp} = ${d.name}(${d.fields.map((f) => `${f.name}: ${formatIrType(f.type)}`).join(", ")})`
    case "datatype":
      return `  datatype ${d.name}${tp} = ${d.variants.map((v) => (v.fields.length > 0 ? `${v.name}(${v.fields.map((f) => `${f.name}: ${formatIrType(f.type)}`).join(", ")})` : v.name)).join(" | ")}`
    case "opaque":
      return `  type ${d.name}`
  }
}

const expandPrelude = (requested: readonly string[]): readonly string[] => {
  const ordered: string[] = []
  const visited = new Set<string>()
  const add = (name: string): void => {
    if (visited.has(name)) return
    const spec = PRELUDE_SNIPPETS[name]
    if (spec === undefined) return
    visited.add(name)
    for (const dep of spec.deps) add(dep)
    ordered.push(name)
  }
  for (const r of requested) add(r)
  return ordered
}

const emitFunction = (fn: IrFunction): readonly string[] => {
  const tp = fn.typeParams.length > 0 ? `<${fn.typeParams.join(", ")}>` : ""
  const params = fn.params.map((p) => `${p.name}: ${formatIrType(p.type)}`).join(", ")
  const isVoid = fn.returnType.kind === "prim" && fn.returnType.name === "unit"
  const retIsReal = fn.returnType.kind === "prim" && fn.returnType.name === "real"
  const realNames = new Set(fn.params.filter((p) => p.type.kind === "prim" && p.type.name === "real").map((p) => p.name))

  const lines: string[] = []
  if (fn.isMethod || fn.bodyExpr === undefined) {
    const returnsClause = isVoid ? "" : ` returns (result: ${formatIrType(fn.returnType)})`
    lines.push(`  method ${fn.dafnyName}${tp}(${params})${returnsClause}`)
    for (const req of fn.requires) lines.push(`    requires ${emitExpr(req, realNames)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${emitExpr(ens, realNames)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${emitExpr(dec, realNames)}`)
    lines.push("  {")
    for (const st of fn.body) lines.push(...emitStmt(st, "    ", realNames, retIsReal, isVoid))
    lines.push("  }")
  } else {
    lines.push(`  function ${fn.dafnyName}${tp}(${params}): (result: ${formatIrType(fn.returnType)})`)
    for (const req of fn.requires) lines.push(`    requires ${emitExpr(req, realNames)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${emitExpr(ens, realNames)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${emitExpr(dec, realNames)}`)
    lines.push("  {")
    lines.push(`    ${emitExpr(fn.bodyExpr, realNames, retIsReal)}`)
    lines.push("  }")
  }
  return lines
}

/** Emit a standalone Dafny `.dfy` program from a lowered `IrModule`. */
export const emitTsModuleDafny = (mod: IrModule): EmitDafnyResult => {
  const memberMap = new Map<string, { readonly name: string; readonly line: number; readonly filePath: string }>()
  const neededHelpers = new Set(mod.preludeHelpers)
  for (const t of mod.types) {
    if (t.kind === "record" && t.fields.some((f) => f.type.kind === "option")) neededHelpers.add("Option")
    if (t.kind === "alias" && t.target.kind === "option") neededHelpers.add("Option")
  }
  for (const fn of mod.functions) {
    if (fn.returnType.kind === "option" || fn.params.some((p) => p.type.kind === "option")) neededHelpers.add("Option")
    if (fn.returnType.kind === "result" || fn.params.some((p) => p.type.kind === "result")) neededHelpers.add("Result")
  }
  const usedPrelude = expandPrelude([...neededHelpers])

  const lines: string[] = [`// Generated by Screenproof ts-dafny compiler from ${mod.filePath}`, `module ${mod.name} {`]
  if (usedPrelude.length > 0) {
    lines.push("  // --- TsPrelude helpers (verified in specs/core/TsPrelude.dfy) ---")
    for (const h of usedPrelude) lines.push(`  ${PRELUDE_SNIPPETS[h]!.code}`)
    lines.push("")
  }
  for (const td of mod.types) lines.push(emitTypeDecl(td))
  if (mod.types.length > 0) lines.push("")
  for (const c of mod.consts) lines.push(`  const ${c.name}: ${formatIrType(c.type)} := ${emitExpr(c.value, new Set())}`)
  if (mod.consts.length > 0) lines.push("")

  for (const fn of mod.functions) {
    memberMap.set(fn.dafnyName, { name: fn.name, line: fn.line, filePath: fn.filePath })
    memberMap.set(`${mod.name}.${fn.dafnyName}`, { name: fn.name, line: fn.line, filePath: fn.filePath })
    lines.push(...emitFunction(fn))
    lines.push("")
  }
  lines.push("}")

  return { dfySource: `${lines.join("\n")}\n`, memberMap, usedPrelude }
}
