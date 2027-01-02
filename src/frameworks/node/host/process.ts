import { TextDecoder, TextEncoder } from "node:util"
import type { Node } from "../../../lang/ts"
import { emit, emitter } from "./emitter"
import { FILE, RuntimeThrow, callable, constructor, isRef, isText, seq, textOf, type TextPart, type Value } from "./model"
import { objectOption, type Vm } from "./vm"

type Token = { readonly kind: "Blank"; readonly code: number } | { readonly kind: "SingleQuote" | "DoubleQuote" } | { readonly kind: "Literal"; readonly text: string }

interface ShellWords {
  readonly units: readonly Token[]
  readonly words: readonly string[]
  readonly closed: boolean
}

const utf8 = (value: string): string => new TextDecoder().decode(new TextEncoder().encode(value))
const codes = (text: string): number[] => Array.from({ length: text.length }, (_, index) => text.charCodeAt(index))

/** The portable simple-word fragment of a POSIX shell. Values inserted
 * by the source expression form atomic words in the intent projection. */
const words = (parts: readonly TextPart[], atomic: boolean): ShellWords | undefined => {
  const chars = parts.flatMap((part) => (part.argument && atomic ? [{ text: part.text, argument: true }] : [...part.text].map((text) => ({ text, argument: false }))))
  const units: Token[] = []
  const delivered: string[] = []
  let word = ""
  let active = false
  let quote = ""
  const append = (text: string): void => {
    active = true
    word += text
    const last = units.at(-1)
    if (last?.kind === "Literal") units[units.length - 1] = { kind: "Literal", text: last.text + text }
    else units.push({ kind: "Literal", text })
  }
  const finish = (): void => {
    if (active) delivered.push(word)
    word = ""
    active = false
  }
  for (let index = 0; index < chars.length; index++) {
    const ch = chars[index]!
    const t = ch.text
    if (ch.argument) {
      append(t)
      continue
    }
    if (t === "\\" && quote !== "'") {
      const next = chars[index + 1]
      if (next === undefined || next.argument) return undefined
      if (quote === '"' && !["$", "`", '"', "\\", "\n"].includes(next.text)) append(t)
      else {
        index++
        if (next.text !== "\n") append(next.text)
      }
      continue
    }
    if (t === "'" || t === '"') {
      if (quote === "" || quote === t) {
        quote = quote === "" ? t : ""
        active = true
        units.push({ kind: t === "'" ? "SingleQuote" : "DoubleQuote" })
      } else append(t)
      continue
    }
    if (t === " " || t === "\t") {
      const code = t.charCodeAt(0)
      units.push({ kind: "Blank", code })
      if (quote === "") finish()
      else {
        active = true
        word += t
      }
      continue
    }
    if (quote === "" && ("|&;<>()[*?~#\n\r".includes(t) || t === "=")) return undefined
    if (quote !== "'" && (t === "$" || t === "`")) return undefined
    append(t)
  }
  finish()
  return { units, words: delivered, closed: quote.length === 0 }
}

const token = (piece: Token): string => {
  if (piece.kind === "Blank") return constructor("Blank", piece.code)
  if (piece.kind === "Literal") return constructor("Literal", seq(codes(piece.text)))
  return piece.kind
}

const wordVector = (values: readonly string[]): string => seq(values.map((word) => seq(codes(word))))

export const invokeProcess = (vm: Vm, method: string, args: readonly Value[], node: Node): Value => {
  const r = vm.runtime
  const executable = textOf(args[0])
  if (executable === undefined || executable.includes("\0") || executable.trim() === "") throw new RuntimeThrow(r.error("Invalid child process executable or command"))
  const shell = method === "exec" || method === "execSync"
  const isAsync = !method.endsWith("Sync")
  const array = !shell && isRef(args[1]) ? r.object(args[1]).items : undefined
  const options = shell ? args[1] : array !== undefined ? args[2] : args[1]
  const shellOption = objectOption(vm, options, "shell", node)
  const direct = !shell && (shellOption === undefined || shellOption === false)
  const argsVector = [
    executable,
    ...(array ?? []).map((arg) => {
      const value = textOf(arg)
      if (value !== undefined) return value
      if (isRef(arg) || callable(arg)) return r.unsupported(node, "The argument needs object-to-string coercion before the child can receive it.")
      return String(arg)
    }),
  ].map(utf8)
  if (argsVector.some((word) => word.includes("\0"))) throw new RuntimeThrow(r.error("Invalid child process argument containing NUL"))
  let projected: string
  let expected: readonly string[]
  let delivered: readonly string[] | undefined
  let units: readonly Token[] | undefined
  let command: string | undefined
  if (direct) {
    expected = argsVector
    delivered = argsVector.slice()
    projected = constructor("Direct", wordVector(argsVector))
  } else {
    if (typeof shellOption === "string" && shellOption !== "/bin/sh") return r.unsupported(node, "This command uses a shell other than the POSIX simple-word profile.")
    const parts: readonly TextPart[] = shell
      ? isText(args[0])
        ? args[0].parts
        : [{ text: executable, argument: false }]
      : argsVector.flatMap((text, index) =>
          index === 0
            ? [{ text, argument: false }]
            : [
                { text: " ", argument: false },
                { text, argument: true },
              ]
        )
    const observed = words(parts, false)
    const intended = words(parts, true)
    if (observed === undefined || intended === undefined || !intended.closed || intended.words.length === 0)
      return r.unsupported(node, "The shell command needs expansion, compound grammar, or a resolved argument intent.")
    if ((isText(args[0]) && args[0].open) || (array?.some((arg) => isText(arg) && arg.open) ?? false)) r.issue(node, "Shell word handling was explored with sampled string inputs.")
    expected = intended.words
    delivered = observed.closed ? observed.words : undefined
    units = observed.units
    projected = constructor("Shell", seq(units.map(token)))
    command = parts.map((part) => part.text).join("")
  }
  r.record(node, "project child process arguments", { method, intended: expected, delivered, direct })
  r.observe(
    FILE,
    node,
    "child process argument fidelity",
    "The invocation preserves the intended child executable and argument boundaries.",
    "The shell changes argument boundaries before the child receives the command.",
    constructor("ArgumentFidelity", projected, wordVector(expected)),
    { method, direct, intended: expected, delivered, ...(command === undefined ? {} : { command }), ...(units === undefined ? {} : { units }) }
  )
  if (!isAsync) return undefined
  const child = emitter(r, "EventEmitter")
  const callback = args.find(callable)
  if (callback !== undefined || method === "spawn") {
    const completion = r.internal("internal child completion", [child, callback], async function* () {
      const failed = r.choose("child exit", 2) === 1
      const error = failed ? r.error("Child exited with code 1", "1") : null
      yield* emit(vm, child, "exit", [failed ? 1 : 0, null], node)
      const sampledOutput = { kind: "text" as const, parts: [{ text: "", argument: true }], open: true }
      if (callback !== undefined) yield* vm.invoke(callback, [error, sampledOutput, sampledOutput], undefined, node)
      yield* emit(vm, child, "close", [failed ? 1 : 0, null], node)
      return undefined
    })
    r.enqueue("Poll", completion, [], node)
  }
  return child
}

export const processMethods = new Set(["exec", "execSync", "execFile", "execFileSync", "spawn", "spawnSync"])
