import { filterAsync, mapAsync, someAsync } from "../../../lang/ts/async"
import { performance } from "node:perf_hooks"
import type { FunctionLikeDeclaration, SourceFile, Type } from "../../../lang/ts"
import type { CssSource } from "../../../extract/css/syntax"
import type { DomRule, Incomplete, Projection } from "./model"
import type { SourceBatch } from "../../../standard/define"
import { FIXED, FOCUS, LIVE, SHADOW, WAIT, DomNode, Unsupported, eventParents } from "./model"
import { DomEvent, JsError, RecordValue, UnknownValue, type Value } from "./values"
import { DomVm } from "./vm"
import { DomStyles } from "./styles"
import { inspectFocus } from "./focus"
import { inspectFixed } from "./layout"
import { inspectRetargeting } from "./events"
import { mount } from "./jsx"
import { bodyFunctions, candidateRules, type DomPlan, type ProjectModel } from "./source"
import type { WaitResult } from "./schedule"

interface Scenario {
  readonly id: string
  readonly bounded: boolean
  readonly mount?: FunctionLikeDeclaration
  readonly run?: FunctionLikeDeclaration
  readonly count?: number
  readonly booleanCase?: boolean
  readonly props?: readonly (readonly [string, Value])[]
  readonly propsExceeded?: boolean
  readonly alias?: boolean
}

const scenarios = async (model: ProjectModel, plan: DomPlan, enabled: ReadonlySet<string>): Promise<Scenario[]> => {
  const { ts } = model.program
  const result: Scenario[] = [{ id: "script entry", bounded: false }]
  const seen = new Set<FunctionLikeDeclaration>()
  for (const path of plan.scripts) {
    const sf = model.program.getSourceFile(path)
    if (sf === undefined) continue
    for (const node of bodyFunctions(model.program, sf)) {
      if (seen.has(node)) continue
      const owner = exportOwner(model, node)
      if (owner === undefined) continue
      seen.add(node)
      const nodeRules = candidateRules(node, model.program)
      const name =
        node.name !== undefined && ts.isIdentifier(node.name)
          ? node.name.text
          : ts.isVariableStatement(owner)
            ? (owner.declarationList.declarations[0]?.name.getText(sf) ?? "component")
            : "default"
      if (plan.jsx && nodeRules.has(FIXED)) {
        const choices = await propsVariants(model, node)
        for (const [index, props] of choices.rows.entries())
          result.push({ id: `mount ${name}:${index}`, mount: node, bounded: node.parameters.length > 0, props, propsExceeded: choices.exceeded })
      }
      if (enabled.has(LIVE) && nodeRules.has(LIVE) && (await someAsync(node.parameters, async (param) => await isDomParameter(model, param.type)))) {
        for (const count of [0, 1, 2, 3, 4, 5, 6]) {
          result.push({ id: `call ${name} with ${count} children`, run: node, count, bounded: true, booleanCase: false })
          if (node.parameters.length > 1) result.push({ id: `call ${name} with ${count} children and true`, run: node, count, bounded: true, booleanCase: true })
          if ((await filterAsync(node.parameters, async (param) => await isDomParameter(model, param.type))).length > 1)
            result.push({ id: `call ${name} with ${count} children and aliased receivers`, run: node, count, bounded: true, alias: true })
        }
      }
    }
  }
  return result
}

const exportOwner = (model: ProjectModel, fn: FunctionLikeDeclaration): SourceFile["statements"][number] | undefined => {
  const { ts } = model.program
  let node: import("../../../lang/ts").Node = fn
  while (node.parent !== undefined && !ts.isSourceFile(node.parent)) {
    if (ts.isBlock(node.parent) || ts.isArrowFunction(node.parent) || ts.isFunctionExpression(node.parent)) return undefined
    node = node.parent
  }
  if (node.parent === undefined || !ts.isStatement(node)) return undefined
  if (ts.isExportAssignment(node)) return node
  return ts.canHaveModifiers(node) && ts.getModifiers(node)?.some((item) => item.kind === ts.SyntaxKind.ExportKeyword) ? node : undefined
}

const isDomParameter = async (model: ProjectModel, value: import("../../../lang/ts").TypeNode | undefined): Promise<boolean> => {
  const { ts } = model.program
  if (value === undefined || !ts.isTypeReferenceNode(value) || !ts.isIdentifier(value.typeName)) return false
  const name = value.typeName.text
  return (name === "Element" || /^HTML[A-Z][a-zA-Z]*Element$/.test(name) || name === "HTMLElement") && (await model.program.symbolOf(value.typeName))?.declarations === undefined
}

const literalDomain = async (model: ProjectModel, t: Type): Promise<Value[] | undefined> => {
  const flags = model.program.ts.TypeFlags
  if (t.isUnion()) {
    const alternatives = await mapAsync(t.types, async (item) => await literalDomain(model, item))
    return alternatives.every((item) => item !== undefined) ? alternatives.flatMap((item) => item!) : undefined
  }
  if (t.isStringLiteral() || t.isNumberLiteral()) return [t.value]
  if (t.flags & flags.Boolean) return [false, true]
  if (t.flags & flags.BooleanLiteral) return [(await model.program.checker.typeToString(t)) === "true"]
  if (t.flags & flags.Null) return [null]
  if (t.flags & (flags.Undefined | flags.Void)) return [undefined]
  return undefined
}

const propsVariants = async (model: ProjectModel, fn: FunctionLikeDeclaration): Promise<{ rows: (readonly (readonly [string, Value])[])[]; exceeded: boolean }> => {
  const parameter = fn.parameters[0]
  if (parameter === undefined) return { rows: [[]], exceeded: false }
  let rows: (readonly (readonly [string, Value])[])[] = [[]]
  let exceeded = false
  for (const property of await (await model.program.checker.getTypeAtLocation(parameter)).getProperties()) {
    const type = await model.program.checker.getTypeOfSymbolAtLocation(property, parameter)
    const finite = await literalDomain(model, type)
    const domain = finite ?? [new UnknownValue(`React input '${property.name}' does not have a finite modeled value domain.`)]
    if (rows.length * domain.length > 32) exceeded = true
    rows = rows.flatMap((values) => domain.map((value) => [...values, [property.name, value] as const])).slice(0, 32)
  }
  return { rows, exceeded }
}

const elementTags: Readonly<Record<string, string>> = {
  HTMLAnchorElement: "a",
  HTMLButtonElement: "button",
  HTMLDialogElement: "dialog",
  HTMLDivElement: "div",
  HTMLFormElement: "form",
  HTMLInputElement: "input",
  HTMLLIElement: "li",
  HTMLOListElement: "ol",
  HTMLParagraphElement: "p",
  HTMLSelectElement: "select",
  HTMLSpanElement: "span",
  HTMLTableElement: "table",
  HTMLUListElement: "ul",
}

const applyScenario = async (vm: DomVm, scenario: Scenario): Promise<void> => {
  for (const path of vm.plan.scripts) await vm.load(path, true)
  if (scenario.mount !== undefined) {
    const fn = scenario.mount
    const value = await vm.invoke(await vm.closure(fn), fn.parameters.length === 0 ? [] : [new RecordValue(new Map(scenario.props))], vm.site(fn))
    mount(vm, vm.tree.body, value, vm.site(fn))
  }
  if (scenario.run !== undefined) {
    const fn = scenario.run
    const site = vm.site(fn)
    let shared: DomNode | undefined
    const args = await mapAsync(fn.parameters, async (parameter): Promise<Value> => {
      if (await isDomParameter(vm.model, parameter.type)) {
        const tag = elementTags[parameter.type!.getText()] ?? "div"
        if (scenario.alias && shared !== undefined && shared.tag === tag) return shared
        const owner = vm.tree.make(tag, site)
        shared ??= owner
        vm.tree.insert(vm.tree.body, owner)
        for (let n = 0; n < (scenario.count ?? 0); n += 1) {
          const child = vm.tree.make("span", site)
          vm.tree.attr(child, "id", "modeled-child-" + n)
          vm.tree.insert(owner, child)
        }
        return owner
      }
      const type = await vm.model.program.checker.getTypeAtLocation(parameter)
      if ((type.flags & (vm.ts.TypeFlags.Boolean | vm.ts.TypeFlags.BooleanLiteral)) !== 0) return scenario.booleanCase ?? false
      return parameter.initializer !== undefined ? undefined : new UnknownValue("An entry parameter lacks a supported finite value domain.")
    })
    await vm.invoke(await vm.closure(fn), args, site)
  }
}

const execute = async (vm: DomVm, scenario: Scenario, click?: DomNode["id"]): Promise<string | undefined> => {
  try {
    await applyScenario(vm, scenario)
    await vm.events.dispatch(new DomEvent("DOMContentLoaded", vm.tree.document, true, false, false))
    await vm.schedule.run()
    const failedEntry = vm.entryPromises.find((entry) => entry.status === "rejected")
    if (failedEntry !== undefined) throw new JsError(failedEntry.value)
    const clicked = click === undefined ? undefined : vm.tree.nodes.get(click)
    if (clicked !== undefined) {
      await vm.events.dispatch(new DomEvent("click", clicked, true, true, true))
      await vm.schedule.run()
    }
    return undefined
  } catch (error) {
    if (error instanceof Unsupported) return error.message
    if (error instanceof JsError) return `A prior JavaScript exception stops the projected interaction: ${String(error.value)}`
    throw error
  }
}

export interface Exploration {
  readonly rows: Projection[]
  readonly issues: Incomplete[]
  readonly timed: WaitResult[]
}

const choiceKey = (items: readonly number[]): string => items.join(":")
const variants = (replay: readonly number[], decisions: readonly number[]): number[][] =>
  decisions.flatMap((count, index) => {
    const prefix = decisions.slice(0, index).map((_, at) => replay[at] ?? 0)
    return Array.from({ length: count }, (_, next) => [...prefix, next]).filter((next) => next.at(-1) !== (replay[index] ?? 0))
  })

export const exploreDom = async (ctx: SourceBatch, model: ProjectModel, plan: DomPlan, rules: ReadonlySet<DomRule>, allCss: readonly CssSource[]): Promise<Exploration> => {
  const rows: Projection[] = []
  const issues: Incomplete[] = []
  const timed: WaitResult[] = []
  const cap = Math.min(2048, Math.max(1, ctx.opts.maxStates ?? 256))
  const note = (reason: string, selected = rules): void => {
    for (const rule of selected) issues.push({ file: plan.path, line: 1, rule, reason })
  }
  const styles = new DomStyles(plan, allCss, cap)
  if (plan.issues.length > 0 || styles.sheet.issues.length > 0) {
    for (const reason of plan.issues) note(reason)
    for (const problem of styles.sheet.issues) {
      for (const rule of rules) if (rule === FIXED || rule === FOCUS || rule === WAIT) issues.push({ ...problem, rule, reason: problem.message })
    }
    // HTML errors can change the tree or script order. CSS errors only affect
    // rules whose model consumes rendered state.
    if (plan.issues.length > 0) return { rows, issues, timed }
  }
  if (styles.media.exceeded) {
    note("The stylesheet media partition exceeded the configured state bound.")
    return { rows, issues, timed }
  }
  const media = styles.media.environments.filter((environment) => environment.width.hi > 0 && environment.height.hi > 0)
  const scenariosToRun = await scenarios(model, plan, rules)
  if (scenariosToRun.some((scenario) => scenario.propsExceeded)) note("Finite component prop combinations exceeded the configured projection bound.")
  if (scenariosToRun.length * media.length > cap) {
    note("The interaction scenarios exceed the configured state bound.")
    return { rows, issues, timed }
  }
  const deadline = ctx.opts.timeoutMs === undefined ? undefined : performance.now() + ctx.opts.timeoutMs
  let budget = cap
  for (const scenario of scenariosToRun)
    for (const env of media) {
      if (budget <= 0 || ctx.opts.signal?.aborted) {
        note(ctx.opts.signal?.aborted ? "DOM exploration was cancelled." : "DOM schedule exploration exceeded the configured state bound.")
        return { rows, issues, timed }
      }
      const choices: number[][] = [[]]
      const seen = new Set<string>()
      const omittedEnvironment = { ...env, reducedMotion: undefined }
      const variant = JSON.stringify(omittedEnvironment)
      const motion = rules.has(WAIT) && scenario.run === undefined
      const data = { cap, motion, signal: ctx.opts.signal, deadline }
      for (let i = 0; i < choices.length; i += 1) {
        const decisions = choices[i]!
        const choice = choiceKey(decisions)
        if (seen.has(choice)) continue
        seen.add(choice)
        budget -= 1
        if (budget < 0 || seen.size > (ctx.opts.maxZones ?? cap)) {
          note("The DBM timer ordering search exceeded the configured zone bound.")
          break
        }
        const vm = new DomVm(model, plan, styles, env, { ...data, choices: decisions, referenceRetarget: false })
        const failure = await execute(vm, scenario)
        if (failure !== undefined) note(failure)
        if (motion) timed.push(...vm.schedule.results(`${plan.path}:${scenario.id}:${variant}`, failure))
        choices.push(...variants(decisions, vm.schedule.encounteredChoices))
        const countBefore = rows.length
        const inspect = (execution: DomVm): void => {
          const states = execution.schedule.snapshots
          if (rules.has(LIVE)) rows.push(...execution.live.rows)
          if (rules.has(FOCUS) && scenario.run === undefined) inspectFocus(styles, states, execution.host.focusRequests, rows, issues)
          if (rules.has(FIXED) && scenario.run === undefined) {
            const count = states.at(-1)?.connected.length ?? 0
            const hoverNodes = styles.hoverRelevant ? (states.at(-1)?.connected.slice(0, cap) ?? []) : []
            if (styles.hoverRelevant && count > cap) note("The hover target partition exceeded the configured state bound.", new Set([FIXED]))
            inspectFixed(
              styles,
              states,
              hoverNodes.map((node) => execution.tree.snapshot(styles.markers, node)),
              rows,
              issues
            )
          }
        }
        inspect(vm)
        if (scenario.run === undefined) {
          const compareReplay = async (actual: DomVm, click?: number): Promise<void> => {
            if (!rules.has(SHADOW) || actual.events.documentDeliveries.length === 0) return
            const reference = new DomVm(model, plan, styles, env, { ...data, choices: decisions, referenceRetarget: true })
            const reason = await execute(reference, scenario, click)
            if (reason !== undefined) note(reason, new Set([SHADOW]))
            else inspectRetargeting(actual.events.documentDeliveries, reference.events.documentDeliveries, rows, issues)
          }
          await compareReplay(vm)
          const clickListeners = vm.events.listeners.filter((item) => !item.removed && item.event === "click")
          if (clickListeners.length > 0) {
            const nonInteractive = new Set(["style", "script", "head", "meta", "link", "title"])
            const clicks = vm.tree
              .descendants(vm.tree.document, true)
              .filter((node) => !nonInteractive.has(node.tag) && !node.attrs.has("disabled") && clickListeners.some((item) => eventParents(node, true).includes(item.target)))
            for (const node of clicks) {
              if (--budget < 0) {
                note("Click replay exceeded the configured state bound.")
                break
              }
              const actual = new DomVm(model, plan, styles, env, { ...data, choices: decisions, referenceRetarget: false })
              const reason = await execute(actual, scenario, node.id)
              if (reason !== undefined) note(reason)
              if (motion) timed.push(...actual.schedule.results(`${plan.path}:${scenario.id}:${variant}:click-${node.id}`, reason))
              choices.push(...variants(decisions, actual.schedule.encounteredChoices))
              inspect(actual)
              if (reason === undefined) await compareReplay(actual, node.id)
            }
          }
        }
        for (let at = countBefore; at < rows.length; at += 1) {
          const row = rows[at]!
          rows[at] = {
            ...row,
            ...(scenario.bounded ? ({ level: "bounded-model-checked" } as const) : {}),
            witness: { ...row.witness, assumptions: plan.assumptions, scenario: scenario.id },
          }
        }
      }
    }
  return { rows, issues, timed }
}
