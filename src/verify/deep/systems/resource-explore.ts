import type { ReceiptFinding } from "../../../receipt"
import { lineOf, unwrapExpr, type TsExpression, type TsNode } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"
import { missingSystemEvidence } from "./evidence"
import { knownGlobal } from "./financial-model"
import { lowerResourceFlow, type Exit, type Graph } from "./resource-flow"
import type { ResourceTypestateFinding, ResourceTypestateFindingCode } from "./resource-types"

const RELEASE_BY_KIND: Readonly<Record<string, string>> = {
  objectURL: "revokeObjectURL",
  observer: "disconnect",
  gpu: "destroy",
  audio: "close",
  socket: "close",
  reader: "releaseLock",
  track: "stop",
}
const CONSTRUCTORS: Readonly<Record<string, string>> = {
  ResizeObserver: "observer",
  MutationObserver: "observer",
  IntersectionObserver: "observer",
  AudioContext: "audio",
  webkitAudioContext: "audio",
  WebSocket: "socket",
  EventSource: "socket",
  ArrayBuffer: "buffer",
  MessagePort: "transferable",
  ImageBitmap: "transferable",
  OffscreenCanvas: "transferable",
}

type Symbol = import("typescript").Symbol
type Fn = import("typescript").FunctionLikeDeclaration

type Value =
  | { readonly kind: "ref" | "view" | "string-input" | "length-input"; readonly id: string }
  | { readonly kind: "tracks"; readonly id: string }
  | { readonly kind: "const"; readonly value: boolean | number | string | null | undefined }
  | { readonly kind: "input"; readonly id: string }
  | { readonly kind: "not"; readonly value: Value }
  | { readonly kind: "function"; readonly fn: Fn }
  | { readonly kind: "list"; readonly values: readonly Value[] }
  | { readonly kind: "record"; readonly fields: ReadonlyMap<string, Value> }
  | { readonly kind: "unknown" }

interface Lease {
  readonly type: string
  readonly name: string
  readonly line: number
  readonly live: boolean
  readonly detachedAt?: number
}
interface State {
  readonly variables: Map<Symbol, Value>
  readonly leases: Map<string, Lease>
  readonly assumptions: Map<string, boolean>
  readonly timed?: ReadonlyMap<string, Fn>
  readonly path: readonly string[]
  readonly opaque: boolean
  readonly returned?: Value
}

const UNKNOWN: Value = { kind: "unknown" }
const constant = (value: boolean | number | string | null | undefined): Value => ({ kind: "const", value })
const clone = (state: State, label?: string): State => ({
  ...state,
  variables: new Map(state.variables),
  leases: new Map(state.leases),
  assumptions: new Map(state.assumptions),
  path: label ? [...state.path, label] : state.path,
  timed: new Map(state.timed),
})
const isOwned = (lease: Lease): boolean => lease.type !== "buffer" && lease.type !== "transferable"
const codeFor = (effect: boolean, mode: Exit): ResourceTypestateFindingCode =>
  effect ? "resource-leak-use-effect" : mode === "throw" ? "resource-leak-throw-path" : mode === "return" ? "resource-leak-early-return" : "resource-leak-missing-cleanup"

export const verifyResourceFlow = (
  program: DataflowProgram,
  fn: Fn,
  graph: Graph,
  effect: boolean,
  fileName: string,
  findings: ResourceTypestateFinding[],
  incomplete: ReceiptFinding[],
  stop: () => string | undefined
): boolean => {
  const { ts } = program
  const sf = fn.getSourceFile()
  const line = (n: TsNode): number => lineOf(sf, n)
  const issue = (code: ResourceTypestateFindingCode, at: number, message: string): void => {
    const f = missingSystemEvidence(fileName, at, code, message)
    if (!incomplete.some((old) => old.location === f.location && old.code === f.code && old.message === f.message)) incomplete.push(f)
  }
  const emit = (finding: Omit<ResourceTypestateFinding, "level" | "severity">, state: State): void => {
    if (state.opaque) {
      issue(finding.code, finding.line, `Cannot establish the reported path to '${finding.resource}' because a guard or operation was opaque.`)
      return
    }
    if (!findings.some((old) => old.line === finding.line && old.code === finding.code && old.resource === finding.resource))
      findings.push({ ...finding, level: "model-checked", severity: "error" })
  }
  const interest = new Set<ResourceTypestateFindingCode>()
  let checked = false
  const checkUse = (value: Value, state: State, at: number): Value => {
    if (value.kind === "ref" || value.kind === "view") {
      const lease = state.leases.get(value.id)
      if (lease?.detachedAt !== undefined) {
        interest.add("transferable-use-after-detach")
        emit(
          {
            code: "transferable-use-after-detach",
            line: at,
            resource: lease.name,
            message: `Transferable '${lease.name}' is used after detachment at line ${lease.detachedAt}.`,
            counterexample: `${state.path.join(" → ")} → use '${lease.name}' at line ${at}, detached at line ${lease.detachedAt}.`,
            path: state.path,
          },
          state
        )
      }
    }
    return value
  }
  const release = (state: State, value: Value, method: string): void => {
    if (value.kind !== "ref" && value.kind !== "tracks") return
    const lease = state.leases.get(value.id)
    if (lease && (RELEASE_BY_KIND[lease.type] === method || (value.kind === "tracks" && lease.type === "media" && method === "stop-all")))
      state.leases.set(value.id, { ...lease, live: false })
  }
  const escape = (state: State, value: Value): void => {
    if (value.kind === "ref") {
      const lease = state.leases.get(value.id)
      if (lease && isOwned(lease)) state.leases.set(value.id, { ...lease, live: false })
    } else if (value.kind === "list") value.values.forEach((v) => escape(state, v))
    else if (value.kind === "record") value.fields.forEach((v) => escape(state, v))
  }
  const set = (state: State, name: import("typescript").BindingName, value: Value): void => {
    if (!ts.isIdentifier(name)) {
      if (value.kind === "record" && ts.isObjectBindingPattern(name)) {
        for (const field of name.elements) {
          const key = field.propertyName ?? field.name
          if (ts.isIdentifier(key) && !field.initializer && !field.dotDotDotToken) set(state, field.name, value.fields.get(key.text) ?? UNKNOWN)
        }
      }
      return
    }
    const symbol = program.symbolOf(name)
    if (symbol) state.variables.set(symbol, value)
    if (value.kind !== "ref") return
    const lease = state.leases.get(value.id)
    if (lease && lease.name === lease.type) state.leases.set(value.id, { ...lease, name: name.text })
  }
  const acquire = (node: TsExpression, type: string, state: State): Value => {
    if (type !== "buffer" && type !== "transferable") {
      checked = true
      interest.add(codeFor(effect, "normal"))
      interest.add(codeFor(effect, "return"))
      interest.add(codeFor(effect, "throw"))
    }
    const id = String(node.getStart(sf))
    const l = line(node)
    const old = state.leases.get(id)
    if (old?.live && isOwned(old)) {
      issue(codeFor(effect, "normal"), l, `Repeated acquisition at line ${l} can leave two live leases from the same allocation site.`)
    }
    // A previous detached buffer can remain reachable through an alias on a later iteration.
    if (old?.detachedAt !== undefined && [...state.variables.values()].some((v) => v.kind === "ref" && v.id === id))
      issue("transferable-use-after-detach", l, "A loop reallocates a transferred handle while an earlier binding can still refer to it.")
    state.leases.set(id, { type, name: type, line: l, live: true })
    return { kind: "ref", id }
  }
  const call = (expr: import("typescript").CallExpression, state: State, depth: number): Value => {
    const callee = unwrapExpr(ts, expr.expression)
    const method = ts.isPropertyAccessExpression(callee) ? callee.name.text : undefined
    const receiver = ts.isPropertyAccessExpression(callee) ? unwrapExpr(ts, callee.expression) : undefined
    const value = receiver ? evaluate(receiver, state, depth + 1) : UNKNOWN
    const args = expr.arguments.map((arg) => evaluate(arg, state, depth + 1))
    const receiverType = receiver ? program.checker.typeToString(program.checker.getTypeAtLocation(receiver)) : ""
    if (method === "createObjectURL" && receiver && ts.isIdentifier(receiver) && knownGlobal(program, receiver, "URL")) return acquire(expr, "objectURL", state)
    if (method === "revokeObjectURL" && receiver && ts.isIdentifier(receiver) && knownGlobal(program, receiver, "URL") && args[0]) release(state, args[0], method)
    if ((method === "createBuffer" || method === "createTexture") && receiverType === "GPUDevice") return acquire(expr, "gpu", state)
    if (
      method === "getReader" &&
      (/^ReadableStream\b/.test(receiverType) ||
        (receiver &&
          ts.isIdentifier(receiver) &&
          /^\s*ReadableStream\b/.test((program.symbolOf(receiver)?.valueDeclaration as import("typescript").ParameterDeclaration | undefined)?.type?.getText() ?? "")))
    )
      return acquire(expr, "reader", state)
    if (
      (method === "getUserMedia" || method === "getDisplayMedia") &&
      receiver &&
      (receiverType === "MediaDevices" ||
        (ts.isPropertyAccessExpression(receiver) &&
          receiver.name.text === "mediaDevices" &&
          ts.isIdentifier(receiver.expression) &&
          knownGlobal(program, receiver.expression, "navigator")))
    )
      return acquire(expr, "media", state)
    if (value.kind === "ref") {
      if (method === "getTracks" && state.leases.get(value.id)?.type === "media") return { kind: "tracks", id: value.id }
      if (method && !expr.questionDotToken && !(ts.isPropertyAccessExpression(callee) && callee.questionDotToken)) release(state, value, method)
    }
    if (value.kind === "tracks" && method === "forEach") {
      const cb = args[0]
      if (cb?.kind === "function" && cb.fn.parameters.length > 0 && cb.fn.body && !ts.isBlock(cb.fn.body) && ts.isCallExpression(cb.fn.body)) {
        const target = cb.fn.body.expression
        if (
          ts.isPropertyAccessExpression(target) &&
          target.name.text === "stop" &&
          ts.isIdentifier(target.expression) &&
          ts.isIdentifier(cb.fn.parameters[0]!.name) &&
          program.symbolOf(target.expression) === program.symbolOf(cb.fn.parameters[0]!.name)
        )
          release(state, value, "stop-all")
      }
    }
    const cloneCall = ts.isIdentifier(callee) && knownGlobal(program, callee, "structuredClone")
    const postCall =
      method === "postMessage" &&
      receiver &&
      (/^(?:Worker|MessagePort|Window|DedicatedWorkerGlobalScope)\b/.test(receiverType) || (ts.isIdentifier(receiver) && knownGlobal(program, receiver, "self")))
    if ((cloneCall || postCall) && args[1]) {
      const transfer = args[1].kind === "record" ? args[1].fields.get("transfer") : args[1]
      if (transfer?.kind === "list") {
        checked = true
        interest.add("transferable-use-after-detach")
        for (const arg of transfer.values) {
          if (arg.kind !== "ref") {
            issue("transferable-use-after-detach", line(expr), "Transfer list contains an unresolved handle.")
            continue
          }
          const lease = state.leases.get(arg.id)
          if (lease && !isOwned(lease)) state.leases.set(arg.id, { ...lease, detachedAt: line(expr) })
        }
      } else if (transfer && transfer.kind !== "const") issue("transferable-use-after-detach", line(expr), "Cannot resolve the transfer list.")
      return cloneCall && args[0]?.kind === "ref" ? acquire(expr, state.leases.get(args[0].id)?.type ?? "buffer", state) : UNKNOWN
    }
    if (method && ["set", "add", "push", "unshift"].includes(method) && receiver && ts.isIdentifier(receiver)) {
      const declared = program.symbolOf(receiver)?.valueDeclaration
      if (declared && ts.isVariableDeclaration(declared) && declared.getStart() < fn.getStart() && /^(?:Map|Set|Array)\b/.test(receiverType))
        args.forEach((arg) => escape(state, arg))
    }
    if (ts.isIdentifier(callee) && knownGlobal(program, callee, "setTimeout") && args[0]?.kind === "function" && state.timed instanceof Map) {
      const id = `timer/${expr.getStart(sf)}`
      state.timed.set(id, args[0].fn)
      return constant(id)
    }
    if (ts.isIdentifier(callee) && knownGlobal(program, callee, "clearTimeout") && args[0]?.kind === "const" && typeof args[0].value === "string" && state.timed instanceof Map)
      state.timed.delete(args[0].value)
    if (ts.isIdentifier(callee)) {
      const resolved = program.resolveCalleeDecl(expr)
      if (resolved?.body && resolved !== fn && args.some((arg) => arg.kind === "ref")) {
        const graph = lowerResourceFlow(program, resolved)
        if (graph) {
          const local = clone(state)
          resolved.parameters.forEach((p, i) => set(local, p.name, args[i] ?? UNKNOWN))
          const finals = explore(graph, local, depth + 1)
          if (finals.length > 0)
            for (const [id, lease] of state.leases) {
              const alwaysReleased = finals.every(({ state: result }) => !result.opaque && result.leases.get(id)?.live === false)
              if (alwaysReleased) state.leases.set(id, { ...lease, live: false })
            }
        }
      }
    }
    return UNKNOWN
  }
  const evaluate = (raw: TsExpression, state: State, depth = 0): Value => {
    if (depth > 24) return UNKNOWN
    const expr = unwrapExpr(ts, raw)
    if (ts.isIdentifier(expr)) {
      const sym = program.symbolOf(expr)
      if (sym) {
        const known = state.variables.get(sym)
        if (known) return checkUse(known, state, line(expr))
        const dec = sym.valueDeclaration
        if (dec && ts.isParameter(dec) && ts.isIdentifier(dec.name)) {
          if (dec.type?.kind === ts.SyntaxKind.StringKeyword) return { kind: "string-input", id: String(dec.pos) }
          if (dec.type?.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "input", id: `${dec.name.text}@${dec.pos}` }
          const type = dec.type?.getText()
          if (type === "ArrayBuffer" || type === "MessagePort" || type === "ImageBitmap" || type === "OffscreenCanvas") {
            const id = `arg${dec.pos}`
            if (!state.leases.has(id)) state.leases.set(id, { type: type === "ArrayBuffer" ? "buffer" : "transferable", name: dec.name.text, line: line(dec), live: true })
            return checkUse({ kind: "ref", id }, state, line(expr))
          }
        }
      }
      return UNKNOWN
    }
    if (ts.isNumericLiteral(expr)) return constant(Number(expr.text))
    if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return constant(expr.text)
    if (expr.kind === ts.SyntaxKind.NullKeyword || expr.kind === ts.SyntaxKind.TrueKeyword || expr.kind === ts.SyntaxKind.FalseKeyword)
      return constant(expr.kind === ts.SyntaxKind.NullKeyword ? null : expr.kind === ts.SyntaxKind.TrueKeyword)
    if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) return { kind: "not", value: evaluate(expr.operand, state, depth + 1) }
    if (ts.isNewExpression(expr)) {
      const ctor = expr.expression
      const args = expr.arguments?.map((arg) => evaluate(arg, state, depth + 1)) ?? []
      if (
        ts.isIdentifier(ctor) &&
        /^(?:U?Int\d+Array|Uint\d+Array|Uint8ClampedArray|Float\d+Array|Big(?:Int|Uint)64Array|DataView)$/.test(ctor.text) &&
        knownGlobal(program, ctor, ctor.text) &&
        args[0]?.kind === "ref"
      )
        return { kind: "view", id: args[0].id }
      if (ts.isIdentifier(ctor) && Object.hasOwn(CONSTRUCTORS, ctor.text) && knownGlobal(program, ctor, ctor.text)) return acquire(expr, CONSTRUCTORS[ctor.text]!, state)
    }
    if (ts.isCallExpression(expr)) return call(expr, state, depth)
    if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
      const container = evaluate(expr.expression, state, depth + 1)
      const key = ts.isPropertyAccessExpression(expr) ? expr.name.text : ts.isStringLiteral(expr.argumentExpression) ? expr.argumentExpression.text : undefined
      if (container.kind === "string-input" && key === "length") return { kind: "length-input", id: container.id }
      if (container.kind === "const" && typeof container.value === "string" && key === "length") return constant(container.value.length)
      if (container.kind === "view" && key === "buffer") return { kind: "ref", id: container.id }
      if (container.kind === "record" && key !== undefined) return container.fields.get(key) ?? UNKNOWN
      return UNKNOWN
    }
    if (ts.isArrayLiteralExpression(expr)) return { kind: "list", values: expr.elements.map((el) => evaluate(el, state, depth + 1)) }
    if (ts.isObjectLiteralExpression(expr)) {
      const fields = new Map<string, Value>()
      for (const p of expr.properties) {
        if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) fields.set(p.name.text, evaluate(p.initializer, state, depth + 1))
        if (ts.isShorthandPropertyAssignment(p)) {
          const sym = program.checker.getShorthandAssignmentValueSymbol(p)
          fields.set(p.name.text, sym ? checkUse(state.variables.get(sym) ?? UNKNOWN, state, line(p)) : UNKNOWN)
        }
      }
      return { kind: "record", fields }
    }
    if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) return { kind: "function", fn: expr }
    if (ts.isBinaryExpression(expr)) {
      const kind = expr.operatorToken.kind
      if (kind === ts.SyntaxKind.EqualsToken) {
        const result = evaluate(expr.right, state, depth + 1)
        if (ts.isIdentifier(expr.left)) set(state, expr.left, result)
        if (ts.isPropertyAccessExpression(expr.left) && expr.left.expression.kind === ts.SyntaxKind.ThisKeyword) escape(state, result)
        return result
      }
      const a = evaluate(expr.left, state, depth + 1)
      if (kind === ts.SyntaxKind.AmpersandAmpersandToken || kind === ts.SyntaxKind.BarBarToken || kind === ts.SyntaxKind.QuestionQuestionToken) {
        const decide = truth(a, state)
        if (decide === undefined || kind === ts.SyntaxKind.QuestionQuestionToken) {
          issue(codeFor(effect, "normal"), line(expr), "Opaque short-circuit expression can change resource ownership.")
          return UNKNOWN
        }
        return decide === (kind === ts.SyntaxKind.AmpersandAmpersandToken) ? evaluate(expr.right, state, depth + 1) : a
      }
      const b = evaluate(expr.right, state, depth + 1)
      if (kind === ts.SyntaxKind.EqualsEqualsEqualsToken || kind === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        const equal = kind === ts.SyntaxKind.EqualsEqualsEqualsToken
        const left = a.kind === "const" ? b : a
        const right = a.kind === "const" ? a : b
        if (right.kind === "const" && ((left.kind === "length-input" && typeof right.value === "number") || (left.kind === "string-input" && typeof right.value === "string"))) {
          if (left.kind === "length-input" && (!Number.isInteger(right.value) || Number(right.value) < 0)) return constant(!equal)
          const atom: Value = { kind: "input", id: `eq/${left.kind}/${left.id}=${JSON.stringify(right.value)}` }
          return equal ? atom : { kind: "not", value: atom }
        }
        if (a.kind === "const" && b.kind === "const") return constant((a.value === b.value) === (kind === ts.SyntaxKind.EqualsEqualsEqualsToken))
        if (b.kind === "const" && typeof b.value === "boolean") return b.value === (kind === ts.SyntaxKind.EqualsEqualsEqualsToken) ? a : { kind: "not", value: a }
      }
    }
    if (ts.isConditionalExpression(expr)) {
      const guard = truth(evaluate(expr.condition, state, depth + 1), state)
      if (guard !== undefined) return evaluate(guard ? expr.whenTrue : expr.whenFalse, state, depth + 1)
      issue(codeFor(effect, "normal"), line(expr), "Opaque conditional expression can change resource ownership.")
    }
    if (ts.isAwaitExpression(expr)) issue(codeFor(effect, "throw"), line(expr), "Nested await requires an expression-level exceptional edge.")
    return UNKNOWN
  }
  const truth = (value: Value, state: State): boolean | undefined => {
    if (value.kind === "const") return Boolean(value.value)
    if (value.kind === "ref" || value.kind === "function" || value.kind === "list" || value.kind === "record" || value.kind === "tracks") return true
    if (value.kind === "input") {
      const known = state.assumptions.get(value.id)
      if (known !== undefined || !value.id.startsWith("eq/")) return known
      const group = value.id.slice(0, value.id.indexOf("=") + 1)
      if ([...state.assumptions].some(([key, val]) => val && key !== value.id && key.startsWith(group))) return false
    }
    if (value.kind === "not") {
      const nested = truth(value.value, state)
      return nested !== undefined ? !nested : undefined
    }
    return undefined
  }
  const assume = (value: Value, expected: boolean, state: State): boolean => {
    if (value.kind === "input") {
      state.assumptions.set(value.id, expected)
      return true
    }
    return value.kind === "not" ? assume(value.value, !expected, state) : false
  }
  const keyValue = (value: Value): unknown => {
    if (value.kind === "function") return [value.kind, value.fn.pos]
    if (value.kind === "record") return [value.kind, [...value.fields].map(([k, field]) => [k, keyValue(field)])]
    if (value.kind === "list") return [value.kind, value.values.map(keyValue)]
    if (value.kind === "not") return [value.kind, keyValue(value.value)]
    return value
  }
  let fuel = 12_000
  const explore = (g: Graph, initial: State, depth = 0): { state: State; exit: Exit }[] => {
    if (depth > 8) return []
    const queue = [{ id: g.entry, state: initial }]
    const seen = new Set<string>()
    const finished: { state: State; exit: Exit }[] = []
    for (let i = 0; i < queue.length; i += 1) {
      if (--fuel <= 0 || stop()) break
      const { id, state } = queue[i]!
      const key = JSON.stringify([
        id,
        [...state.variables].map(([sym, value]) => [sym.valueDeclaration?.pos, keyValue(value)]),
        [...state.leases],
        [...state.assumptions],
        state.opaque,
        state.returned && keyValue(state.returned),
        [...(state.timed ?? [])].map(([key, callback]) => [key, callback.pos]),
      ])
      if (seen.has(key)) continue
      seen.add(key)
      const node = g.nodes[id]!
      if (node.kind === "exit") {
        finished.push({ state, exit: node.mode })
        continue
      }
      const work = clone(state, `L${node.line}${node.kind === "iterate" ? " loop" : ""}`)
      if (node.kind === "opaque") {
        if (interest.size > 0 || state.leases.size > 0)
          for (const code of interest) issue(code, node.line, `Control flow for ${node.syntax} is outside the modeled resource graph.`)
        queue.push({ id: node.next, state: { ...work, opaque: true } })
      } else if (node.kind === "iterate") {
        const type = program.checker.typeToString(program.checker.getTypeAtLocation(node.expr))
        if (type === "string[]" || type === "readonly string[]") {
          queue.push({ id: node.done, state: work })
          const body = clone(work, "next item")
          const item = `loop${node.line}`
          for (const key of body.assumptions.keys()) if (key.startsWith(`eq/string-input/${item}=`)) body.assumptions.delete(key)
          set(body, node.binding, { kind: "string-input", id: item })
          queue.push({ id: node.loop, state: body })
        } else {
          for (const code of interest) issue(code, node.line, `Cannot lower iterator element state for '${type}'.`)
          queue.push({ id: node.done, state: { ...work, opaque: true } })
          queue.push({ id: node.loop, state: { ...work, opaque: true } })
        }
      } else if (node.kind === "branch") {
        const value = evaluate(node.expr, work)
        const test = truth(value, work)
        for (const [expected, to] of [
          [true, node.yes],
          [false, node.no],
        ] as const) {
          if (test !== undefined && test !== expected) continue
          const branch = clone(work, expected ? "true" : "false")
          const opaque = test === undefined && !assume(value, expected, branch)
          queue.push({ id: to, state: { ...branch, opaque: branch.opaque || opaque } })
        }
      } else {
        const value = evaluate(node.expr, work, depth)
        if (node.rejected !== undefined) queue.push({ id: node.rejected, state: clone(state, `L${node.line} await rejected`) })
        if (node.mode === "assign" && node.binding) set(work, node.binding, value)
        if (node.mode === "return" && !effect && depth === 0) escape(work, value)
        queue.push({ id: node.next, state: node.mode === "return" ? { ...work, returned: value } : work })
      }
    }
    return finished
  }
  const initial: State = { variables: new Map(), leases: new Map(), assumptions: new Map(), path: [], opaque: false, timed: new Map() }
  for (const exit of explore(graph, initial)) {
    const cleanup = effect && exit.exit === "return" && exit.state.returned?.kind === "function" ? exit.state.returned.fn : undefined
    const cleanupGraph = cleanup && lowerResourceFlow(program, cleanup)
    let terminals = cleanupGraph ? explore(cleanupGraph, exit.state) : [exit]
    for (const callback of exit.state.timed?.values() ?? []) {
      const callbackGraph = lowerResourceFlow(program, callback)
      if (callbackGraph) terminals = terminals.flatMap((terminal) => explore(callbackGraph, terminal.state).map((final) => ({ ...final, exit: terminal.exit })))
    }
    for (const final of terminals)
      for (const lease of final.state.leases.values()) {
        if (!isOwned(lease) || !lease.live) continue
        const code = codeFor(effect, final.exit)
        const outcome = final.exit === "throw" ? "exceptional exit" : final.exit === "return" ? "early return" : "exit"
        emit(
          {
            code,
            line: lease.line,
            resource: lease.name,
            message: `Resource '${lease.name}' acquired at line ${lease.line} is still live on ${outcome}.`,
            counterexample: `acquire(${lease.name}) → ${final.state.path.join(" → ")} → ${outcome}; ${lease.name}: Live -> Leaked.`,
            path: final.state.path,
          },
          final.state
        )
      }
  }
  const reason = stop() ?? (fuel <= 0 ? "Resource graph exceeded the 12,000-state exploration bound." : undefined)
  if (reason) for (const code of interest) issue(code, line(fn), reason)
  return checked
}
