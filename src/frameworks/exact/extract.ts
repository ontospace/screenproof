// Interpret typed Exact reducer entry points with symbol identity, path conditions,
// returned commands, and explicit gaps for incomplete source models.
import { basename, extname } from "node:path"
import type TS from "typescript"
import { getOrCreateDataflowProgram, type DataflowFile, type DataflowProgram } from "../../verify/ts-dataflow"
import { declarationValue, exported, loadSourceCompiler, resolveFunction, sourceImports } from "../expo/source-bindings"
import { createFlowRuntime } from "../expo/source-flow"
import {
  at,
  empty,
  external,
  field,
  fields,
  freshState,
  keyOf,
  one,
  referencedObjects,
  stringOf,
  type Datum,
  type FlowRuntime,
  type FlowState,
  type FunctionNode,
} from "../expo/source-values"
import { bindShape, shapeOf, taggedShapes, type ExactShape } from "./extract-types"
import type { ExactMachineKernelInput, ExactTransitionInput } from "./model"
import { datumExactTerm, flowExactTerm, termEq, termLiteral, termNot, type ExactParameter, type ExactTerm } from "./terms"

const moduleName = "@ontoapp/exact"

const exactRuntime = (program: DataflowProgram): FlowRuntime =>
  createFlowRuntime(program, {
    call(api, args, state) {
      if (api.module !== moduleName) return undefined
      const name = api.names.join(".")
      if (name === "SendRequest" || name === "LogError" || name === "Cmd.send" || name === "Cmd.of") {
        return one(state, { ...external(moduleName, "command", name), ...(args[0] === undefined ? {} : { recv: args[0] }) })
      }
      if (name === "NoCmd" || name === "Cmd.none") return one(state, external(moduleName, "NoCmd"))
      return undefined
    },
  })

const unpack = (state: FlowState, v: Datum): { model: Datum; cmd: Datum } => {
  const obj = v.kind === "object" ? state.heap.get(v.id) : undefined
  if (obj?.array !== true) return { model: v, cmd: empty }
  return { model: obj.fields.get("0") ?? empty, cmd: obj.fields.get("1") ?? empty }
}

const command = (state: FlowState, v: Datum): string | undefined => {
  if (v.kind === "literal" && v.value == null) return ""
  if (v.kind === "api" && v.module === moduleName) {
    const name = v.names.join(".")
    if (name === "NoCmd" || name === "Cmd.none") return ""
    if (v.names[0] === "command") return v.names[1]
  }
  return stringOf(field(state, v, "type"))
}

const phase = (state: FlowState, model: Datum, key: string | undefined): Datum | undefined => (key === undefined ? model : field(state, model, key))
const invokeInit = (rt: FlowRuntime, init: TS.Expression | FunctionNode) => {
  const fn = resolveFunction(rt.program, init)
  const state = freshState()
  if (fn !== undefined) return fn.parameters.length === 0 ? rt.invoke(state, fn, []) : undefined
  if (rt.program.ts.isFunctionDeclaration(init) || rt.program.ts.isMethodDeclaration(init)) return undefined
  return rt.evaluate(state, init)
}

interface ResponseSpec {
  readonly event: string
  readonly requestProperty: string
  readonly pendingProperty: string
}

const declaredResponses = (ts: typeof TS, update: FunctionNode): readonly ResponseSpec[] => {
  const tags = [...ts.getJSDocTags(update), ...(ts.isVariableDeclaration(update.parent) ? ts.getJSDocTags(update.parent) : [])]
  return tags.flatMap((tag) => {
    if (tag.tagName.text !== "screenproof-response" || typeof tag.comment !== "string") return []
    const [event, requestProperty, pendingProperty, extra] = tag.comment.trim().split(/\s+/)
    return event && requestProperty && pendingProperty && !extra ? [{ event, requestProperty, pendingProperty }] : []
  })
}

const outputFields = (rt: FlowRuntime, state: FlowState, v: Datum, shape: ExactShape, path = ""): NonNullable<ExactTransitionInput["outputFields"]> | undefined => {
  if (shape.kind === "scalar") {
    const result = datumExactTerm(rt, v)
    return result === undefined
      ? undefined
      : [{ name: path || "state", value: result, domain: { key: path, label: path, types: shape.types, ...(shape.literals === undefined ? {} : { literals: shape.literals }) } }]
  }
  const values = fields(state, v)
  const domains = [...shape.fields].map(([key, item]) => outputFields(rt, state, values?.get(key) ?? empty, item, path.length === 0 ? key : `${path}.${key}`))
  return domains.some((item) => item === undefined) ? undefined : domains.flatMap((item) => item!)
}

const flatMachine = (program: DataflowProgram, sf: TS.SourceFile): { readonly init: TS.Expression | FunctionNode; readonly update: FunctionNode } | undefined => {
  const init = declarationValue(program, exported(program, sf, "init"))
  const update = resolveFunction(program, declarationValue(program, exported(program, sf, "update")))
  return init !== undefined && update !== undefined ? { init, update } : undefined
}

export const hasExactProgramCue = (program: DataflowProgram, sf: TS.SourceFile): boolean =>
  sourceImports(program.ts, sf).has(moduleName) || (flatMachine(program, sf) !== undefined && /\b(?:NoCmd|SendRequest|LogError|Cmd)\b/.test(sf.text))

export const extractProgramExactMachines = (program: DataflowProgram, filePath: string, exactOnly = true): readonly ExactMachineKernelInput[] => {
  const sf = program.getSourceFile(filePath)
  if (sf === undefined || (exactOnly && !hasExactProgramCue(program, sf))) return []
  const name = basename(filePath, extname(filePath))
  const transitions: ExactTransitionInput[] = []
  const extractionIssues: string[] = []
  const machine = flatMachine(program, sf)
  const base = { name, file: filePath, semantics: "reducer" as const, transitions }
  const unavailable = (reason: string): readonly ExactMachineKernelInput[] => [{ ...base, initial: "", states: [], extractionIssues: [reason] }]
  if (machine === undefined) {
    // Exact imports alone may only be used by a view.
    return []
  }
  const { init, update } = machine
  const stateParam = update.parameters[0],
    eventParam = update.parameters[1],
    envParam = update.parameters[2]
  if (stateParam === undefined || eventParam === undefined || update.parameters.length > 3)
    return unavailable("Exact source needs a state, an event, and at most one environment parameter.")
  const stateShape = taggedShapes(program, stateParam),
    eventShape = taggedShapes(program, eventParam)
  if (stateShape === undefined || eventShape === undefined)
    return unavailable("Exact state and event types need a finite, unambiguous string discriminant and modeled payload fields.")
  const envShape = envParam === undefined ? undefined : shapeOf(program, program.checker.getTypeAtLocation(envParam), envParam)
  if (envParam !== undefined && envShape === undefined) return unavailable("Exact environment has an unsupported field type.")
  if (stateShape.cases.length * eventShape.cases.length > 100) return unavailable("Exact state and message product exceeds the source lowering budget.")
  const rt = exactRuntime(program)
  const states = stateShape.cases.map((shape) => shape.name)
  const initialized = invokeInit(rt, init)
  if (initialized === undefined || initialized.length !== 1) return unavailable("Exact init must produce one concrete initial state.")
  const initResult = initialized[0]!
  const initializedVal = unpack(initResult.state, initResult.value)
  if (initResult.state.issues.length > 0) return unavailable(`${at(initResult.state.issues[0]!.node)}: ${initResult.state.issues[0]!.reason}`)
  if (command(initResult.state, initializedVal.cmd) !== "") return unavailable("Exact init emits a command without a declared initialization effect policy.")
  const initialValue = phase(initResult.state, initializedVal.model, stateShape.tag)
  const initial = stringOf(initialValue)
  if (initial === undefined) return unavailable("Exact init does not return a concrete state discriminant.")
  const initialShape = stateShape.cases.find((item) => item.name === initial)
  if (initialShape !== undefined) {
    const initialFields = outputFields(rt, initResult.state, initializedVal.model, initialShape.shape)
    if (initialFields === undefined) return unavailable("Exact init includes an unmodeled state payload.")
    transitions.push({ id: "init", from: initial, event: "@init", to: initial, changed: false, outputFields: initialFields, parameters: [], location: at(init) })
  }
  const responses = declaredResponses(program.ts, update)
  for (const { name: from, shape } of stateShape.cases) {
    for (const { name: event, shape: message } of eventShape.cases) {
      const state = freshState()
      const parameters = new Map<string, ExactParameter>()
      const model = bindShape(rt, state, stateParam, shape, "state", parameters)
      const msg = bindShape(rt, state, eventParam, message, "event", parameters)
      const env = envShape === undefined || envParam === undefined ? undefined : bindShape(rt, state, envParam, envShape, "environment", parameters)
      const authorized =
        env === undefined
          ? field(state, model, "authorized")
          : envShape?.kind === "scalar" && envShape.types.every((type) => type === "boolean")
            ? env
            : field(state, env, "authorized")
      const authorization = authorized === undefined ? undefined : datumExactTerm(rt, authorized)
      const responseSpec = responses.find((item) => item.event === event)
      const standardResponse = field(state, msg, "responseTo") !== undefined && field(state, model, "pendingReq") !== undefined
      const eventReq = responseSpec === undefined ? (standardResponse ? field(state, msg, "responseTo") : undefined) : field(state, msg, responseSpec.requestProperty)
      const pendingReq = responseSpec === undefined ? (standardResponse ? field(state, model, "pendingReq") : undefined) : field(state, model, responseSpec.pendingProperty)
      const request = eventReq === undefined ? undefined : datumExactTerm(rt, eventReq)
      const pending = pendingReq === undefined ? undefined : datumExactTerm(rt, pendingReq)
      if (responseSpec !== undefined && (request === undefined || pending === undefined))
        extractionIssues.push(`Exact response "${event}" refers to missing or unsupported request fields.`)
      const requestSlots = [...new Set(responses.map((item) => item.pendingProperty))]
      const requiredPending = requestSlots.length === 1 ? requestSlots[0] : field(state, model, "pendingReq") !== undefined ? "pendingReq" : undefined
      const previousPending = requiredPending === undefined ? undefined : field(state, model, requiredPending)
      for (const outcome of rt.invoke(state, update, env === undefined ? [model, msg] : [model, msg, env])) {
        const issue = outcome.state.issues[0]
        if (issue !== undefined) {
          extractionIssues.push(`${at(issue.node)}: ${issue.reason}`)
          continue
        }
        const guard = flowExactTerm(rt, outcome.state.guard)
        const values = unpack(outcome.state, outcome.value)
        const cmd = command(outcome.state, values.cmd)
        if (guard === undefined || cmd === undefined || (cmd !== "" && authorization === undefined)) {
          extractionIssues.push(`${at(update)}: Exact transition "${from}/${event}" has an unmodeled guard, command, or authorization input.`)
          continue
        }
        const requested = values.cmd.kind === "api" && values.cmd.names.join(".") === "command.SendRequest" ? values.cmd.recv : undefined
        const nextPending = requiredPending === undefined ? undefined : field(outcome.state, values.model, requiredPending)
        const requestInput = requested === undefined ? undefined : datumExactTerm(rt, requested)
        const before = previousPending === undefined ? undefined : datumExactTerm(rt, previousPending)
        const after = nextPending === undefined ? undefined : datumExactTerm(rt, nextPending)
        if (requested !== undefined && (requestInput === undefined || before === undefined || after === undefined)) {
          extractionIssues.push(`${at(update)}: SendRequest needs a modeled pending-request slot and scalar request identifier.`)
          continue
        }
        const possible = phase(outcome.state, values.model, stateShape.tag)
        const selected = stringOf(possible)
        const phaseTerm = possible === undefined ? undefined : datumExactTerm(rt, possible)
        const writes = outcome.state.events.filter((effect) => effect.kind === "object-write")
        const modelObjects = referencedObjects(outcome.state, model)
        const peerObjects = new Set([...outcome.state.globalObjects, ...referencedObjects(outcome.state, msg), ...(env === undefined ? [] : referencedObjects(outcome.state, env))])
        const writeModel = writes.some((effect) => effect.values[0]?.kind === "object" && modelObjects.has(effect.values[0].id))
        const mutatesPeer = writes.some((effect) => effect.values[0]?.kind === "object" && peerObjects.has(effect.values[0].id))
        const changed = keyOf(model) !== keyOf(values.model) || writeModel
        const append = (target: string, conditions: ExactTerm, validShape?: ExactShape) => {
          const emitted = validShape === undefined ? [] : outputFields(rt, outcome.state, values.model, validShape)
          if (emitted === undefined) {
            extractionIssues.push(`Exact transition "${from}/${event}" returns an unmodeled field in "${target}".`)
            return
          }
          transitions.push({
            id: `case_${transitions.length}`,
            from,
            to: target,
            event,
            action: cmd,
            emitsCmd: cmd !== "",
            conditions,
            parameters: [...parameters.values()],
            outputFields: emitted,
            changed,
            mutatesPeer,
            location: at(update),
            ...(authorization === undefined ? {} : { authorization }),
            ...(request === undefined || pending === undefined ? {} : { response: { request, pending } }),
            ...(requestInput === undefined || before === undefined || after === undefined ? {} : { request: { requested: requestInput, previous: before, next: after } }),
          })
        }
        const missingState = states.includes("<missing return>") ? "<missing return value>" : "<missing return>"
        if (selected !== undefined || phaseTerm === undefined || phaseTerm.kind === "scalar") {
          const target = selected ?? missingState
          append(target, guard, stateShape.cases.find((candidate) => candidate.name === target)?.shape)
          continue
        }
        const isKnown: ExactTerm[] = []
        for (const candidate of stateShape.cases) {
          const match = termEq(phaseTerm, termLiteral(candidate.name))
          isKnown.push(match)
          append(candidate.name, { kind: "logic", op: "and", operands: [guard, match] }, candidate.shape)
        }
        append(missingState, { kind: "logic", op: "and", operands: [guard, termNot({ kind: "logic", op: "or", operands: isKnown })] })
      }
    }
  }
  return [{ ...base, initial, states, ...(extractionIssues.length === 0 ? {} : { extractionIssues: [...new Set(extractionIssues)] }) }]
}

export const extractExactMachinesFromSource = async (filePath: string, code: string, files?: readonly DataflowFile[]): Promise<readonly ExactMachineKernelInput[]> => {
  const compiler = loadSourceCompiler()
  return compiler === undefined ? [] : extractProgramExactMachines(getOrCreateDataflowProgram(compiler, files ?? [{ path: filePath, code }]), filePath, false)
}
