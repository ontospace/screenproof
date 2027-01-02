import type { LifecycleOperation, ReactiveFunction, ReactiveProgram, ReactiveStatement, Term } from "./symbolic-reactive-program"

export interface ReactiveFootprint {
  readonly reads: ReadonlySet<string>
  readonly writes: ReadonlySet<string>
  readonly incomplete: readonly string[]
  readonly hasAwait: boolean
  readonly heapMutation: boolean
  readonly operations: ReadonlySet<LifecycleOperation>
}

/** Collect a conservative union of effects over the lowered instructions. This never decides a branch from its syntax. */
export const reactiveFootprint = (
  program: Pick<ReactiveProgram, "derived">,
  fn: ReactiveFunction,
  active = new Set<string>(),
  expandDerived = true,
  knownCallable?: string
): ReactiveFootprint => {
  const reads = new Set<string>()
  const writes = new Set<string>()
  const incomplete: string[] = []
  let hasAwait = false
  let heapMutation = false
  const operations = new Set<LifecycleOperation>()
  const merge = (child: ReactiveFootprint, tracked: boolean) => {
    if (tracked) child.reads.forEach((id) => reads.add(id))
    child.writes.forEach((id) => writes.add(id))
    incomplete.push(...child.incomplete)
    child.operations.forEach((op) => operations.add(op))
    if (child.heapMutation) heapMutation = true
    if (child.hasAwait) hasAwait = true
  }
  const visit = (n: Term, tracked: boolean): void => {
    switch (n.kind) {
      case "literal":
      case "slot":
        break
      case "shared":
        break
      case "signal":
        if (tracked) reads.add(n.id)
        break
      case "derive": {
        if (!expandDerived) {
          if (tracked) reads.add(n.id)
          break
        }
        const target = program.derived.get(n.id)
        if (target === undefined || active.has(n.id)) incomplete.push("Circular or unresolved derived dependency")
        else {
          active.add(n.id)
          merge(reactiveFootprint(program, target, active), tracked)
          active.delete(n.id)
        }
        break
      }
      case "unary":
        visit(n.value, tracked)
        break
      case "binary":
        visit(n.left, tracked)
        visit(n.right, tracked)
        break
      case "choose":
        visit(n.test, tracked)
        visit(n.yes, tracked)
        visit(n.no, tracked)
        break
      case "assign":
        if (!n.signal && n.id === knownCallable) incomplete.push("A framework callback parameter was reassigned")
        if (n.signal) writes.add(n.id)
        visit(n.value, tracked)
        break
      case "increment":
        if (n.signal) {
          if (tracked) reads.add(n.id)
          writes.add(n.id)
        }
        break
      case "closure":
        break
      case "invoke":
        if (n.target.kind !== "slot" || n.target.id !== knownCallable) incomplete.push("Indirect callable may access reactive state")
        visit(n.target, tracked)
        n.args.forEach((arg) => visit(arg, tracked))
        break
      case "operation": {
        operations.add(n.operation)
        if (n.operation === "external-await") incomplete.push(`Imported call ${n.name} has external effects`)
        n.args.forEach((arg) => visit(arg, tracked))
        if (n.operation === "defer" || n.operation === "batch") {
          const fn = n.args[0]
          if (fn?.kind === "closure") block(fn.fn.body, tracked)
        }
        if (n.operation === "array-map" || n.operation === "array-reduce") {
          const fn = n.args[1]
          if (fn?.kind === "closure") block(fn.fn.body, tracked)
        }
        break
      }
      case "mutate":
        heapMutation = true
        visit(n.receiver, tracked)
        n.args.forEach((arg) => visit(arg, tracked))
        break
      case "record":
        n.fields.forEach((field) => visit(field.value, tracked))
        break
      case "property":
        visit(n.object, tracked)
        visit(n.key, tracked)
        break
      case "await":
        hasAwait = true
        visit(n.value, tracked)
        break
      case "untrack":
        visit(n.value, false)
        break
      case "call":
        n.args.forEach((arg) => visit(arg, tracked))
        block(n.fn.body, tracked)
        break
      case "intrinsic":
        n.args.forEach((arg) => visit(arg, tracked))
        break
      case "opaque":
        incomplete.push(n.reason)
        ;(n.args ?? []).forEach((arg) => visit(arg, tracked))
        break
    }
  }
  const block = (stmts: readonly ReactiveStatement[], tracked: boolean): void => {
    for (const s of stmts) {
      if (s.kind === "break") continue
      if (s.kind === "if") {
        visit(s.test, tracked)
        block(s.yes, tracked)
        block(s.no, tracked)
      } else if (s.kind === "loop") {
        visit(s.test, tracked)
        block(s.body, tracked)
        block(s.after, tracked)
      } else if (s.kind === "try") {
        block(s.body, tracked)
        if (s.catchBody !== undefined) block(s.catchBody, tracked)
        if (s.finallyBody !== undefined) block(s.finallyBody, tracked)
      } else visit(s.value, tracked)
      if (s.kind === "return" || s.kind === "throw") break
    }
  }
  block(fn.body, true)
  return { reads, writes, incomplete, hasAwait, heapMutation, operations }
}
