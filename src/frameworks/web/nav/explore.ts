import type { Node, Type } from "typescript"
import type { AnalysisInput } from "../../../kernel/analysis"
import { BrowserHost } from "./browser"
import { BLOB, Boundary, Branch, Decisions, FORM, HISTORY, NAVIGATION, location, type Issue, type Observation, type Rule } from "./model"
import { routeSamples, type RouteOptions } from "./policy"
import type { Plan, Project, Root } from "./source"
import { BlobValue } from "./blob"
import { BrowserPromise, JavaScriptThrow, ProjectedInput, RecordValue, type Value } from "./values"

interface Inputs {
  readonly sample: string | undefined
  readonly recorded: Map<string, unknown>
  readonly bindings: Readonly<Record<string, string>>
}

const argument = (host: BrowserHost, type: Type, name: string, node: Node, inputs: Inputs, depth = 0): Value => {
  const ts = host.program.ts
  if (type.isUnion()) {
    const supported = type.types.filter((part) => (part.flags & ts.TypeFlags.Never) === 0)
    if (supported.length === 0 || supported.length > 16) throw new Boundary("This entry input has an empty or oversized union domain.", node)
    return argument(host, supported[host.decisions.select(supported.length, `input union ${name}`)]!, name, node, inputs, depth)
  }
  if (type.isStringLiteral() || type.isNumberLiteral()) {
    inputs.recorded.set(name, type.value)
    return type.value
  }
  const flags = type.flags
  if ((flags & ts.TypeFlags.BooleanLiteral) !== 0) {
    const value = host.program.checker.typeToString(type) === "true"
    inputs.recorded.set(name, value)
    return value
  }
  if ((flags & ts.TypeFlags.Null) !== 0) return null
  if ((flags & ts.TypeFlags.Undefined) !== 0) return undefined
  if ((flags & ts.TypeFlags.String) !== 0) {
    const id = `${host.site(node).offset}:${name}`
    const value = inputs.bindings[id] ?? inputs.sample ?? new ProjectedInput(id, name)
    inputs.recorded.set(name, typeof value === "string" ? value : { domain: "all JavaScript strings" })
    return value
  }
  if ((flags & ts.TypeFlags.Boolean) !== 0) {
    const value = host.decisions.select(2, `boolean input ${name}`) === 0
    inputs.recorded.set(name, value)
    return value
  }
  if (ts.isParameter(node) && node.type && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName) && host.program.symbolOf(node.type.typeName) === undefined) {
    const role = node.type.typeName.text
    if (role === "Blob") {
      inputs.recorded.set(name, { contract: "browser Blob" })
      return new BlobValue()
    }
    if (role === "HTMLFormElement" || role === "HTMLImageElement" || role === "HTMLAnchorElement") {
      const element = host.dom.element(role === "HTMLFormElement" ? "form" : role === "HTMLImageElement" ? "img" : "a", host.site(node), node)
      host.dom.body.append(element)
      inputs.recorded.set(name, { contract: `connected native ${element.tag} element` })
      return element
    }
  }
  if ((flags & ts.TypeFlags.Object) !== 0 && depth < 3 && type.getCallSignatures().length === 0 && !host.program.checker.isArrayType(type)) {
    const fields = host.program.checker.getPropertiesOfType(type)
    if (fields.length > 12 || host.program.checker.getIndexInfosOfType(type).length !== 0) throw new Boundary("The entry record has an unbounded property set.", node)
    const value = new RecordValue()
    for (const field of fields) {
      const owner = field.valueDeclaration ?? field.declarations?.[0]
      if (owner === undefined) throw new Boundary("The entry record has an unresolved property declaration.", node)
      if ((field.flags & ts.SymbolFlags.Optional) !== 0 && host.decisions.select(2, `optional property ${name}.${field.name}`) === 0) continue
      value.fields.set(field.name, argument(host, host.program.checker.getTypeOfSymbolAtLocation(field, owner), `${name}.${field.name}`, node, inputs, depth + 1))
    }
    return value
  }
  throw new Boundary(`Entry input '${name}' has no finite or symbolic browser projection.`, node)
}

const enter = (host: BrowserHost, root: Root, inputs: Inputs): void => {
  const { ts, checker } = host.program
  const args = root.node.parameters.map((param) => {
    const name = param.name.getText()
    if (param.dotDotDotToken) throw new Boundary("An unrestricted rest parameter is outside the entry input domain.", param)
    if (param.initializer !== undefined && host.decisions.select(2, `default parameter ${name}`) === 0) return undefined
    if (param.type === undefined && param.initializer !== undefined) return argument(host, checker.getTypeAtLocation(param.name), name, param, inputs)
    if (param.type === undefined) {
      if (root.component && ts.isIdentifier(param.name)) return new RecordValue()
      throw new Boundary(`Entry input '${name}' needs a declared runtime domain.`, param)
    }
    return argument(host, checker.getTypeAtLocation(param.name), name, param, inputs)
  })
  const callable = root.binding === undefined ? host.vm.callable(root.node) : host.vm.lookup(root.binding, host.vm.frame(root.file))
  if (root.component) host.render.mount(callable, args, root.node)
  else {
    const result = host.vm.invoke(callable, args, root.node)
    const publish = (value: Value): void => {
      host.blob.transfer(value)
      host.dom.mount(value)
    }
    if (result instanceof BrowserPromise)
      host.queue.wait(result, "published entry result", () => {
        if (result.state === "fulfilled") publish(result.value)
      })
    else publish(result)
  }
}

interface Exploration {
  readonly rows: Observation[]
  readonly issues: Issue[]
}

const issueFor = (issues: Issue[], rule: Rule, site: Issue["site"], reason: string): void => {
  if (issues.some((issue) => issue.rule === rule && issue.site.file === site.file && issue.reason === reason)) return
  issues.push({ rule, site, reason })
}

const planIssue = (plan: Plan, project: Project, issues: Issue[], reason: string, at?: Node): void => {
  for (const rule of plan.rules) {
    const first = plan.candidates.find((item) => item.rule === rule)
    const site = at === undefined ? (first?.site ?? project.site(plan.context)) : project.site(at)
    issueFor(issues, rule, site, reason)
  }
}

const scopedRows = (host: BrowserHost, plan: Plan, root: Root | undefined, inputs: Inputs, partial: boolean): Observation[] => {
  const decisions = [...host.decisions.trace]
  const jobs = [...host.queue.trace]
  return host.rows.map((row) => ({
    ...row,
    model: {
      ...row.model,
      sourceEntry: root === undefined ? plan.path : location(host.site(root.node)),
      inputs: Object.fromEntries(inputs.recorded),
      documentQuery: host.queryEvidence(),
      inputBindings: host.navigation.inputBindings(),
      jobs,
      choices: decisions,
      ...(partial ? { partial: true } : {}),
    },
  }))
}

const pathsFor = (
  project: Project,
  plan: Plan,
  opts: AnalysisInput,
  route: RouteOptions,
  root: Root | undefined,
  predecessor: boolean,
  sample?: string,
  bindings: Readonly<Record<string, string>> = {}
): Exploration => {
  const rows: Observation[] = []
  const issues: Issue[] = []
  const work: number[][] = [[]]
  const max = Math.min(opts.maxStates ?? 180, 180)
  const declared = plan.rules
  const rules = sample === undefined ? declared : new Set<Rule>([NAVIGATION])
  let explored = 0
  while (work.length !== 0 && explored < max) {
    if (opts.signal?.aborted) {
      if (sample === undefined) planIssue(plan, project, issues, "Browser schedule verification was cancelled.")
      break
    }
    const decisions = new Decisions(work.pop()!)
    const host = new BrowserHost(project.program, project.site, plan.context, opts, rules, decisions, route, predecessor, sample, bindings)
    const inputs: Inputs = { sample, recorded: new Map(), bindings }
    explored += 1
    try {
      if (plan.document?.html) host.dom.loadMarkup(plan.document.html, plan.context, (element) => project.markupSite(plan.document!, element))
      for (const source of plan.files) {
        const installed = host.vm.module(source)
        if (installed.state === "pending") host.queue.drain()
        if (installed.state === "pending") throw new Boundary("A top-level module is waiting for an unmodeled completion.", source)
        if (installed.state === "rejected") throw new Boundary("Top-level source evaluation threw before the browser entry became active.", source)
      }
      try {
        if (root) enter(host, root, inputs)
      } catch (error) {
        if (!(error instanceof JavaScriptThrow)) throw error
      }
      host.userTasks()
      host.queue.onIdle("collect asynchronously registered user handlers", () => host.userTasks())
      host.backTasks()
      host.queue.drain()
      host.cleanup()
      host.finish()
      rows.push(...scopedRows(host, plan, root, inputs, false))
      if (sample === undefined) issues.push(...host.issues)
    } catch (error) {
      if (error instanceof Branch) {
        for (let index = error.count - 1; index >= 0; index -= 1) work.push([...decisions.path, index])
        continue
      }
      if (!(error instanceof Boundary)) throw error
      // Effects before an opaque operation remain concrete. Lifetime
      // obligations need a complete suffix, so they are not created here.
      host.history.finish()
      rows.push(...scopedRows(host, plan, root, inputs, true))
      if (sample === undefined) {
        issues.push(...host.issues)
        planIssue(plan, project, issues, error.message, error.node)
      }
    }
  }
  if (work.length !== 0 && !opts.signal?.aborted && sample === undefined)
    planIssue(plan, project, issues, `The source and browser schedule exploration reached ${max} replay states.`)
  return { rows, issues }
}

export const explorePlan = (project: Project, plan: Plan, opts: AnalysisInput, route: RouteOptions): Exploration => {
  const rows: Observation[] = []
  const issues: Issue[] = []
  if (opts.skipSmt || opts.skipProve) {
    planIssue(plan, project, issues, "Bayleaf verification of browser navigation, forms and object URL obligations was disabled.")
    return { rows, issues }
  }
  if (plan.unavailable.length !== 0) {
    for (const reason of plan.unavailable) planIssue(plan, project, issues, reason)
    return { rows, issues }
  }
  if (plan.document !== undefined) {
    const documentIssue = plan.document.issues.find((item) => !item.includes("style") && !item.includes("CSS"))
    if (plan.document.html === undefined || documentIssue !== undefined) {
      planIssue(plan, project, issues, documentIssue ?? "The document is outside the supported local HTML model.")
      return { rows, issues }
    }
  }
  const roots = [undefined, ...plan.roots.slice(0, 24)]
  if (plan.roots.length > 24) planIssue(plan, project, issues, "The document has more than 24 independently callable roots.")
  const seeds = plan.rules.has(HISTORY) ? [false, true] : [false]
  for (const root of roots) {
    for (const predecessor of seeds) {
      const result = pathsFor(project, plan, opts, route, root, predecessor)
      rows.push(...result.rows)
      issues.push(...result.issues)
    }
  }
  return { rows, issues }
}

export const replayPlan = (
  project: Project,
  plan: Plan,
  opts: AnalysisInput,
  route: RouteOptions,
  assignments: readonly Readonly<Record<string, string>>[],
  entries: ReadonlySet<string>
): readonly Observation[] => {
  if (route.policy === undefined || !plan.rules.has(NAVIGATION)) return []
  const rows: Observation[] = []
  for (const root of [undefined, ...plan.roots.slice(0, 24)]) {
    if (!entries.has(root === undefined ? plan.path : location(project.site(root.node)))) continue
    for (const sample of routeSamples(route)) {
      if (opts.signal?.aborted) return rows
      for (const bindings of assignments) {
        rows.push(...pathsFor(project, plan, opts, route, root, false, sample, bindings).rows.filter((observation) => observation.rule === NAVIGATION && !observation.symbolic))
      }
    }
  }
  return rows
}

export const boundedRules = new Set<Rule>([HISTORY, BLOB, FORM])
