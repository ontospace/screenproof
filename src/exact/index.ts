// Versioned Exact 0.x .contract parser, compiler to Statechart/LinearSpec/ViewNode, and UiFrameworkAdapter.
import { lAdd, lConst, lScale, lSub, lVar, linearConstraint } from "../check/layout/constraints"
import type { LinearConstraint, LinearExpr, LinearOp, LinearSpec } from "../check/layout/constraints"
import type { ViewNode } from "../check/view/soundness"
import type { StateNode, Statechart, Transition } from "../statechart/types"
import type { UiFrameworkAdapter } from "../surface"
import { createExactDriver } from "./driver"
import type { ExactTransport } from "./driver"

export { createExactDriver } from "./driver"
export type { ExactDriver, ExactTransport } from "./driver"

/** Diagnostic emitted while parsing or compiling an Exact `0.x` `.contract` document. */
export interface ExactDiagnostic {
  readonly code: "unmodeled" | "unsupported-version" | "syntax-error"
  readonly severity: "error" | "warning"
  readonly line: number
  readonly directive: string
  readonly raw: string
  readonly message: string
}

/** Parsed layout box inside an Exact `.contract` document. */
export interface ExactLayoutBox {
  readonly id: string
  readonly x: LinearExpr
  readonly y: LinearExpr
  readonly width: LinearExpr
  readonly height: LinearExpr
}

/** Structured AST produced from an Exact `0.x` `.contract` file. */
export interface ExactContract {
  readonly contractVersion: "0.x"
  readonly parsedVersion: string
  readonly name: string
  readonly initial: string
  readonly nodes: readonly StateNode[]
  readonly transitions: readonly Transition[]
  readonly errorStates: readonly string[]
  readonly expectedActions: readonly string[]
  readonly viewportMin: number
  readonly viewportMax: number
  readonly layoutBoxes: readonly ExactLayoutBox[]
  readonly layoutConstraints: readonly LinearConstraint[]
  readonly views: Readonly<Record<string, ViewNode>>
  readonly hasContractHeader?: boolean
  readonly explicitInitial?: boolean
  readonly responseTransitions?: readonly string[]
  readonly proofIssues?: readonly string[]
}

/** Full result of parsing and compiling an Exact `0.x` `.contract` document. */
export interface ExactCompileResult {
  readonly ok: boolean
  readonly contractVersion: "0.x"
  readonly parsedVersion: string
  readonly contract: ExactContract
  readonly statechart: Statechart
  readonly linearSpec: LinearSpec
  readonly views: Readonly<Record<string, ViewNode>>
  readonly diagnostics: readonly ExactDiagnostic[]
  readonly unmodeled: readonly ExactDiagnostic[]
}

const parseLinearAtom = (raw: string): LinearExpr => {
  const token = raw.trim()
  const num = Number(token)
  if (token.length > 0 && Number.isFinite(num)) return lConst(num)
  const scaled = /^(-?\d+(?:\.\d+)?)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)$/.exec(token)
  if (scaled !== null) return lScale(Number(scaled[1]), lVar(scaled[2] ?? "W"))
  return lVar(token)
}

const parseLinearExpr = (raw: string): LinearExpr => {
  const trimmed = raw.trim()
  const terms: { op: "+" | "-"; text: string }[] = []
  let depth = 0
  let start = 0
  let curOp: "+" | "-" = "+"
  for (let i = 0; i < trimmed.length; i += 1) {
    const ch = trimmed[i]
    if (ch === "(") depth += 1
    else if (ch === ")") depth = Math.max(0, depth - 1)
    else if (depth === 0 && (ch === "+" || (ch === "-" && i > start && /\s/.test(trimmed[i - 1] ?? "") && /\s/.test(trimmed.charAt(i + 1))))) {
      const seg = trimmed.slice(start, i).trim()
      if (seg.length > 0) terms.push({ op: curOp, text: seg })
      curOp = ch
      start = i + 1
    } else if (depth === 0 && ch === "-" && i > start && !/[*(+\s-]/.test(trimmed[i - 1] ?? "")) {
      const seg = trimmed.slice(start, i).trim()
      if (seg.length > 0) terms.push({ op: curOp, text: seg })
      curOp = "-"
      start = i + 1
    }
  }
  const tail = trimmed.slice(start).trim()
  if (tail.length > 0) terms.push({ op: curOp, text: tail })
  if (terms.length === 0) return parseLinearAtom(trimmed)
  let acc = parseLinearAtom(terms[0]!.text)
  for (let i = 1; i < terms.length; i += 1) {
    const t = terms[i]!
    const rhs = parseLinearAtom(t.text)
    acc = t.op === "+" ? lAdd(acc, rhs) : lSub(acc, rhs)
  }
  return acc
}

const parseAttrMap = (raw: string): Record<string, string> => {
  const out: Record<string, string> = {}
  const re = /([A-Za-z_:][A-Za-z0-9_:.-]*)\s*=\s*"([^"]*)"/g
  let match: RegExpExecArray | null = re.exec(raw)
  while (match !== null) {
    const key = match[1]
    const val = match[2]
    if (key !== undefined && val !== undefined) out[key] = val
    match = re.exec(raw)
  }
  return out
}

const OPEN_TAG_RE = /^<([A-Za-z][A-Za-z0-9-]*)\b([^>]*?)(\/?)>/
const DEFAULT_VIEWPORT_MIN = 320
const DEFAULT_VIEWPORT_MAX = 2560

const extractChildElements = (body: string): string[] => {
  const out: string[] = []
  let pos = 0
  while (pos < body.length) {
    const lt = body.indexOf("<", pos)
    if (lt === -1) break
    const openMatch = OPEN_TAG_RE.exec(body.slice(lt))
    const tag = openMatch?.[1]
    if (openMatch === null || tag === undefined) {
      pos = lt + 1
      continue
    }
    const selfClosing = openMatch[3] === "/"
    const afterOpen = lt + openMatch[0].length
    if (selfClosing) {
      out.push(body.slice(lt, afterOpen))
      pos = afterOpen
      continue
    }
    let depth = 1
    let scan = afterOpen
    const tagTokenRe = new RegExp(`<(/?)(${tag})\\b([^>]*?)(/?)>`, "g")
    tagTokenRe.lastIndex = scan
    let endIdx = -1
    let tok: RegExpExecArray | null = tagTokenRe.exec(body)
    while (tok !== null) {
      const isClose = tok[1] === "/"
      const isSelf = tok[4] === "/"
      if (isClose) depth -= 1
      else if (!isSelf) depth += 1
      if (depth === 0) {
        endIdx = tok.index + tok[0].length
        break
      }
      tok = tagTokenRe.exec(body)
    }
    if (endIdx === -1) break
    out.push(body.slice(lt, endIdx))
    pos = endIdx
  }
  return out
}

const parseSimpleViewNode = (markup: string): ViewNode | undefined => {
  const trimmed = markup.trim()
  const openMatch = OPEN_TAG_RE.exec(trimmed)
  if (openMatch === null) return undefined
  const tag = openMatch[1] ?? "div"
  const attrStr = openMatch[2] ?? ""
  const selfClosing = openMatch[3] === "/"
  const attrs = parseAttrMap(attrStr)
  const children: ViewNode[] = []
  let text: string | undefined

  if (!selfClosing) {
    const closeTag = `</${tag}>`
    const bodyStart = openMatch[0].length
    const closeIdx = trimmed.lastIndexOf(closeTag)
    const body = closeIdx >= bodyStart ? trimmed.slice(bodyStart, closeIdx).trim() : ""
    if (body.includes("<")) {
      for (const rawChild of extractChildElements(body)) {
        const parsed = parseSimpleViewNode(rawChild)
        if (parsed !== undefined) children.push(parsed)
      }
    } else if (body.length > 0) {
      text = body
    }
  }

  return {
    tag,
    ...(attrs["id"] !== undefined ? { id: attrs["id"] } : {}),
    ...(attrs["role"] !== undefined ? { role: attrs["role"] } : {}),
    ...(attrs["action"] !== undefined ? { actionId: attrs["action"] } : {}),
    ...(attrs["aria-controls"] !== undefined ? { ariaControls: attrs["aria-controls"] } : {}),
    ...(attrs["aria-labelledby"] !== undefined ? { ariaLabelledBy: attrs["aria-labelledby"] } : {}),
    ...(attrs["aria-describedby"] !== undefined ? { ariaDescribedBy: attrs["aria-describedby"] } : {}),
    ...(text !== undefined ? { text } : {}),
    ...(attrStr.includes("disabled") ? { disabled: true } : {}),
    ...(children.length > 0 ? { children } : {}),
  }
}

const pushSyntaxError = (diagnostics: ExactDiagnostic[], line: number, directive: string, raw: string, message: string): void => {
  diagnostics.push({ code: "syntax-error", severity: "error", line, directive, raw, message })
}

/** Parse a versioned Exact `0.x` `.contract` source string, emitting explicit `unmodeled` diagnostics on unknown directives. */
export const parseExactContract = (source: string): { readonly contract: ExactContract; readonly diagnostics: readonly ExactDiagnostic[] } => {
  const diagnostics: ExactDiagnostic[] = []
  let name = "ExactContract"
  let hasContractHeader = false
  let parsedVersion = "0.1"
  let initial = ""
  const nodes: StateNode[] = []
  const transitions: Transition[] = []
  const responseTransitions: string[] = []
  const errorStates: string[] = []
  const expectedActions: string[] = []
  let viewportMin = DEFAULT_VIEWPORT_MIN
  let viewportMax = DEFAULT_VIEWPORT_MAX
  const layoutBoxes: ExactLayoutBox[] = []
  const layoutConstraints: LinearConstraint[] = []
  const views: Record<string, ViewNode> = {}

  const lines = source.split(/\r?\n/)
  for (let i = 0; i < lines.length; i += 1) {
    const raw = (lines[i] ?? "").trim()
    const lineNo = i + 1
    if (raw.length === 0 || raw.startsWith("#") || raw.startsWith("//")) continue
    const firstSpace = raw.search(/\s/)
    const directive = firstSpace === -1 ? raw : raw.slice(0, firstSpace)
    const rest = firstSpace === -1 ? "" : raw.slice(firstSpace + 1).trim()

    if (directive === "contract") {
      const m = /^([A-Za-z_][A-Za-z0-9_-]*)(?:\s+([0-9][0-9A-Za-z.-]*))?$/.exec(rest)
      if (m === null) {
        pushSyntaxError(diagnostics, lineNo, directive, raw, `Invalid contract header at line ${lineNo}.`)
        continue
      }
      name = m[1] ?? name
      parsedVersion = m[2] ?? "0.1"
      if (!/^0\.\d+(?:\.\d+)?$/.test(parsedVersion)) {
        diagnostics.push({
          code: "unsupported-version",
          severity: "error",
          line: lineNo,
          directive,
          raw,
          message: `Exact contract version "${parsedVersion}" is unsupported; expected "0.x".`,
        })
      } else {
        hasContractHeader = true
      }
      continue
    }

    if (directive === "initial") {
      if (initial.length > 0) pushSyntaxError(diagnostics, lineNo, directive, raw, "An Exact contract can declare only one initial state.")
      initial = rest
      continue
    }

    if (directive === "state") {
      const m = /^([A-Za-z_][A-Za-z0-9_-]*)(?:\s+\[([^\]]+)\])?$/.exec(rest)
      if (m === null) {
        pushSyntaxError(diagnostics, lineNo, directive, raw, `Invalid state declaration at line ${lineNo}.`)
        continue
      }
      const id = m[1] ?? ""
      const flags = (m[2] ?? "")
        .split(",")
        .map((f) => f.trim())
        .filter((f) => f.length > 0)
      const unknownFlags = flags.filter((flag) => !["compound", "parallel", "terminal", "recovery", "error"].includes(flag))
      if (unknownFlags.length > 0) {
        diagnostics.push({ code: "unmodeled", severity: "warning", line: lineNo, directive, raw, message: `Unsupported Exact state flags: ${unknownFlags.join(", ")}.` })
      }
      nodes.push({
        id,
        kind: flags.includes("compound") ? "compound" : flags.includes("parallel") ? "parallel" : "atomic",
        ...(flags.includes("terminal") ? { isTerminal: true } : {}),
        ...(flags.includes("recovery") ? { isRecoveryTarget: true } : {}),
      })
      if (flags.includes("error")) errorStates.push(id)
      continue
    }

    if (directive === "transition") {
      const m = /^(?:([A-Za-z_][A-Za-z0-9_-]*)\s*:\s*)?([A-Za-z_][A-Za-z0-9_-]*)\s*->\s*([A-Za-z_][A-Za-z0-9_-]*)\s+on\s+([A-Za-z_][A-Za-z0-9_-]*)(.*)$/.exec(rest)
      if (m === null) {
        pushSyntaxError(diagnostics, lineNo, directive, raw, `Invalid transition declaration at line ${lineNo}.`)
        continue
      }
      const txId = m[1] ?? `tx_${transitions.length + 1}`
      const from = m[2] ?? ""
      const to = m[3] ?? ""
      const event = m[4] ?? ""
      const tail = m[5] ?? ""
      const actionMatch = /\[\s*action\s*:\s*([A-Za-z0-9_.-]+)\s*\]/.exec(tail)
      const guardMatch = /\[\s*guard\s*:\s*([^\]]+)\s*\]/.exec(tail)
      const responseMatch = /\[\s*response\s*\]/.exec(tail)
      const clauseMatches = tail.match(/\[\s*(?:action\s*:\s*[A-Za-z0-9_.-]+|guard\s*:\s*[^\]]+|recovery|response)\s*\]/g) ?? []
      const unsupportedTail = tail.replace(/\[\s*(?:action\s*:\s*[A-Za-z0-9_.-]+|guard\s*:\s*[^\]]+|recovery|response)\s*\]/g, "").trim()
      const clauseKinds = new Set(clauseMatches.map((clause) => /^\[\s*([a-z]+)/.exec(clause)?.[1]))
      if (unsupportedTail.length > 0 || clauseKinds.size !== clauseMatches.length) {
        diagnostics.push({ code: "unmodeled", severity: "warning", line: lineNo, directive, raw, message: "Unsupported or repeated transition clause." })
      }
      if (responseMatch !== null) responseTransitions.push(txId)
      transitions.push({
        id: txId,
        from,
        to,
        event,
        kind: /\[\s*recovery\s*\]/.test(tail) ? "recovery" : "normal",
        ...(actionMatch?.[1] !== undefined ? { actionKey: actionMatch[1] } : {}),
        ...(guardMatch?.[1] !== undefined ? { guard: guardMatch[1].trim() } : {}),
      })
      continue
    }

    if (directive === "error") {
      if (rest.length > 0 && !errorStates.includes(rest)) errorStates.push(rest)
      continue
    }

    if (directive === "expect") {
      const m = /^action\s+([A-Za-z0-9_.-]+)$/.exec(rest)
      if (m?.[1] !== undefined) expectedActions.push(m[1])
      else pushSyntaxError(diagnostics, lineNo, directive, raw, `Invalid expect directive at line ${lineNo}.`)
      continue
    }

    if (directive === "layout") {
      const vp = /^viewport\s+(\d+)\.\.(\d+)$/.exec(rest)
      if (vp !== null) {
        viewportMin = Number(vp[1])
        viewportMax = Number(vp[2])
        continue
      }
      const box = /^box\s+([A-Za-z0-9_.-]+)\s+x=([^\s]+)\s+y=([^\s]+)\s+w=([^\s]+)\s+h=([^\s]+)$/.exec(rest)
      if (box !== null) {
        layoutBoxes.push({
          id: box[1] ?? "box",
          x: parseLinearExpr(box[2] ?? "0"),
          y: parseLinearExpr(box[3] ?? "0"),
          width: parseLinearExpr(box[4] ?? "0"),
          height: parseLinearExpr(box[5] ?? "0"),
        })
        continue
      }
      const c = /^constraint\s+([A-Za-z0-9_.-]+)\s*:\s*(.+?)\s*(<=|>=|<|>|=)\s*(.+)$/.exec(rest)
      if (c !== null) {
        layoutConstraints.push(linearConstraint(c[1] ?? "c", parseLinearExpr(c[2] ?? "0"), (c[3] ?? "<=") as LinearOp, parseLinearExpr(c[4] ?? "0")))
        continue
      }
      diagnostics.push({
        code: "unmodeled",
        severity: "warning",
        line: lineNo,
        directive: `layout ${rest.split(/\s+/)[0] ?? ""}`.trim(),
        raw,
        message: `Unmodeled Exact 0.x layout directive at line ${lineNo}: "${raw}".`,
      })
      continue
    }

    if (directive === "view") {
      const sp = rest.search(/\s/)
      if (sp === -1) {
        pushSyntaxError(diagnostics, lineNo, directive, raw, `Invalid view directive at line ${lineNo}.`)
        continue
      }
      const stateId = rest.slice(0, sp).trim()
      const node = parseSimpleViewNode(rest.slice(sp + 1).trim())
      if (node === undefined) {
        pushSyntaxError(diagnostics, lineNo, directive, raw, `Could not parse view markup for state "${stateId}" at line ${lineNo}.`)
        continue
      }
      views[stateId] = node
      continue
    }

    diagnostics.push({ code: "unmodeled", severity: "warning", line: lineNo, directive, raw, message: `Unmodeled Exact 0.x directive "${directive}" at line ${lineNo}.` })
  }

  return {
    contract: {
      contractVersion: "0.x",
      parsedVersion,
      name,
      initial: initial.length > 0 ? initial : (nodes[0]?.id ?? "initial"),
      nodes,
      transitions,
      errorStates,
      expectedActions,
      viewportMin,
      viewportMax,
      layoutBoxes,
      layoutConstraints,
      views,
      hasContractHeader,
      explicitInitial: initial.length > 0,
      responseTransitions,
      ...(diagnostics.length === 0 ? {} : { proofIssues: diagnostics.map((item) => `Line ${item.line}: ${item.message}`) }),
    },
    diagnostics,
  }
}

/** Compile an `ExactContract` to a hierarchical `Statechart`. */
export const compileExactToStatechart = (contract: ExactContract): Statechart => ({
  id: contract.name,
  initial: contract.initial,
  nodes: contract.nodes,
  transitions: contract.transitions,
  errorStates: contract.errorStates,
  expectedActions: contract.expectedActions,
})

/** Compile an `ExactContract`'s viewport bounds, boxes, and constraints into a `QF_LRA` `LinearSpec`. */
export const compileExactToLinearSpec = (contract: ExactContract): LinearSpec => {
  const constraints: LinearConstraint[] = [...contract.layoutConstraints]
  for (const box of contract.layoutBoxes) {
    constraints.push(linearConstraint(`${box.id}_nonneg_w`, box.width, ">=", lConst(0)))
    constraints.push(linearConstraint(`${box.id}_nonneg_h`, box.height, ">=", lConst(0)))
    constraints.push(linearConstraint(`${box.id}_no_overflow_r`, lAdd(box.x, box.width), "<=", lVar("W")))
  }
  return {
    name: `${contract.name}_layout`,
    logic: "QF_LRA",
    variables: [{ name: "W", min: contract.viewportMin, max: contract.viewportMax, description: "Viewport width" }],
    constraints,
  }
}

/** Extract the compiled `ViewNode` map from an `ExactContract`. */
export const compileExactToViewNodes = (contract: ExactContract): Readonly<Record<string, ViewNode>> => contract.views

/** Parse and compile an Exact `0.x` `.contract` document in one call. */
export const compileExactContract = (source: string): ExactCompileResult => {
  const { contract, diagnostics } = parseExactContract(source)
  const unmodeled = diagnostics.filter((d) => d.code === "unmodeled")
  return {
    ok: !diagnostics.some((d) => d.severity === "error"),
    contractVersion: "0.x",
    parsedVersion: contract.parsedVersion,
    contract,
    statechart: compileExactToStatechart(contract),
    linearSpec: compileExactToLinearSpec(contract),
    views: compileExactToViewNodes(contract),
    diagnostics,
    unmodeled,
  }
}

/** Create a `UiFrameworkAdapter` from an Exact `0.x` `.contract` source string and optional `ExactTransport`. */
export const createExactAdapter = (source: string, transport?: ExactTransport): UiFrameworkAdapter => {
  const compiled = compileExactContract(source)
  return {
    framework: "exact",
    extractStatechart: async () => compiled.statechart,
    ...(transport !== undefined ? { createDriver: async () => createExactDriver(transport) } : {}),
  }
}
