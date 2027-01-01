import { childrenOf } from "./ir-children"
import { binary, integer, type ReferenceShape, type Snapshot } from "./reference-shapes"
import type { IrExpr, IrStmt } from "./types"

type Domain =
  | { readonly kind: "bottom" | "unknown" }
  | { readonly kind: "id"; readonly input: boolean; readonly dynamic?: boolean; readonly negative: readonly number[] }
  | { readonly kind: "tuple"; readonly items: readonly Domain[] }
  | { readonly kind: "collection"; readonly element: Domain }

const bottom = { kind: "bottom" } as const
const unknown = { kind: "unknown" } as const
const entryId = { kind: "id", input: true, negative: [-1, -2] } as const
const collection = (element: Domain): Domain => ({ kind: "collection", element })
const tuple = (items: readonly Domain[]): Domain => ({ kind: "tuple", items })

const join = (prior: Domain, other: Domain): Domain => {
  if (prior === other || other.kind === "bottom" || prior.kind === "unknown") return prior
  if (prior.kind === "bottom" || other.kind === "unknown") return other
  if (prior.kind === "tuple" && other.kind === "tuple" && prior.items.length === other.items.length) {
    const items = prior.items.map((item, i) => join(item, other.items[i]!))
    return items.some((item, i) => item !== prior.items[i]) ? tuple(items) : prior
  }
  if (prior.kind === "collection" && other.kind === "collection") {
    const elem = join(prior.element, other.element)
    return elem !== prior.element ? collection(elem) : prior
  }
  if (prior.kind === "id" && other.kind === "id") {
    const input = prior.input || other.input
    const dynamic = prior.dynamic || other.dynamic
    const added = other.negative.filter((id) => !prior.negative.includes(id))
    if (!added.length && input === prior.input && dynamic === prior.dynamic) return prior
    return prior.negative.length + added.length > 16 ? unknown : { kind: "id", input, dynamic, negative: [...prior.negative, ...added] }
  }
  return unknown
}

const entryDomain = (shape: ReferenceShape): Domain => {
  const form = shape.form
  if ((form.kind === "array" || form.kind === "map") && form.edge) return tuple([entryId, collection(entryDomain(form.edge.shape))])
  if ((form.kind === "record" || form.kind === "tuple" || form.kind === "discriminated") && form.edges.length)
    return tuple([entryId, ...form.edges.map((edge) => entryDomain(edge.shape))])
  return entryId
}

interface Equation {
  readonly name: string
  readonly value: IrExpr | undefined
}

const collect = (list: readonly IrStmt[]): readonly Equation[] =>
  list.flatMap((statement): readonly Equation[] => {
    switch (statement.kind) {
      case "varDecl":
        return [{ name: statement.name, value: statement.init }]
      case "assign":
        return [{ name: statement.target, value: statement.index ? undefined : statement.value }]
      case "havoc":
        return [{ name: statement.target, value: undefined }]
      case "ghost":
        return [{ name: statement.name, value: statement.expr }]
      case "if":
        return [...collect(statement.thenBranch), ...collect(statement.elseBranch ?? [])]
      case "while":
        return [...collect(statement.body), ...collect(statement.step ?? [])]
      case "block":
        return collect(statement.stmts)
      default:
        return []
    }
  })

const copyingOperations = new Set(["SeqCopy", "SeqSlice", "SeqTake", "SeqDrop", "SeqReverse"])
const joiningOperations = new Set(["SeqAppendJs", "SeqConcat"])

/** Join every reaching definition of each compiler shadow, including loop
 * back edges, edits in either branch, and the initial value. Keep the ID
 * domain at each tuple slot and a union over each collection's elements. The
 * flow-insensitive join loses precision but does not assume any exits or
 * conditional assignments run. Each retained property becomes a loop VC. */
export const referenceTagProvenance = (
  stmts: readonly IrStmt[],
  entry: readonly Snapshot[],
  tags: readonly IrExpr[],
  dynamicTags: ReadonlySet<string>
): ((tag: IrExpr) => IrExpr | undefined) => {
  const values = new Map<string, Domain>()
  for (const ref of entry) if (ref.metadata.kind === "var") values.set(ref.metadata.name, entryDomain(ref.shape))
  const definitions = Map.groupBy(collect(stmts), (equation) => equation.name)
  const needed = new Set<string>()
  const search = (expr: IrExpr): void => {
    if (expr.kind === "var" && !needed.has(expr.name)) {
      needed.add(expr.name)
      for (const equation of definitions.get(expr.name) ?? []) if (equation.value) search(equation.value)
    }
    for (const child of childrenOf(expr)) search(child)
  }
  for (const tag of tags) search(tag)
  const equations = [...needed].flatMap((name) => definitions.get(name) ?? [])
  for (const eq of equations) if (!values.has(eq.name)) values.set(eq.name, bottom)

  const evaluate = (expr: IrExpr, locals: ReadonlyMap<string, Domain>): Domain => {
    const get = (arg: IrExpr) => evaluate(arg, locals)
    const sequenceJoin = (parts: readonly IrExpr[]) => collection(parts.map(get).reduce(join, bottom as Domain))
    switch (expr.kind) {
      case "int":
        if (expr.raw !== undefined || !Number.isSafeInteger(expr.value)) return unknown
        return { kind: "id", input: expr.value >= 0, negative: expr.value < 0 ? [expr.value] : [] }
      case "var":
        return locals.get(expr.name) ?? values.get(expr.name) ?? unknown
      case "let":
        return evaluate(expr.body, new Map(locals).set(expr.name, get(expr.value)))
      case "ternary":
        return join(get(expr.thenExpr), get(expr.elseExpr))
      case "tuple":
        return tuple(expr.elems.map(get))
      case "tupleItem": {
        const target = get(expr.target)
        return target.kind === "tuple" ? (target.items[expr.position] ?? unknown) : target.kind === "bottom" ? bottom : unknown
      }
      case "seq":
        return sequenceJoin(expr.elems)
      case "map":
        return sequenceJoin(expr.entries.map((item) => item.value))
      case "mapInit":
      case "seqInit":
        return collection(evaluate(expr.body, new Map(locals).set(expr.name, unknown)))
      case "index": {
        const target = get(expr.target)
        return target.kind === "collection" ? target.element : target.kind === "bottom" ? bottom : unknown
      }
      case "indexUpdate": {
        const target = get(expr.target)
        return target.kind === "collection" ? collection(join(target.element, get(expr.value))) : target.kind === "bottom" ? bottom : unknown
      }
      case "binop":
        if (expr.op === "+") return joinCollections(get(expr.left), get(expr.right))
        if (expr.op === "-") {
          const left = get(expr.left)
          return left.kind === "collection" || left.kind === "bottom" ? left : unknown
        }
        return unknown
      case "call":
        if (expr.args[0] && copyingOperations.has(expr.name)) return get(expr.args[0])
        if (expr.args[0] && expr.args[1] && joiningOperations.has(expr.name)) return joinCollections(get(expr.args[0]), get(expr.args[1]))
        return unknown
      default:
        return unknown
    }
  }

  const locals = new Map<string, Domain>()
  let changed = true
  for (let step = 0; changed && step < 32; step += 1) {
    changed = false
    for (const { name, value } of equations) {
      const prev = values.get(name)!
      const next = join(prev, dynamicTags.has(name) ? { kind: "id", input: false, dynamic: true, negative: [] } : value ? evaluate(value, locals) : unknown)
      if (next !== prev) {
        values.set(name, next)
        changed = true
      }
    }
  }
  if (changed) return () => undefined
  return (tag) => {
    const domain = evaluate(tag, locals)
    if (domain.kind !== "id") return undefined
    // Entry references and allocations in a loop can both reach an
    // element in a fresh container. Keep the union so a loop can prove
    // that no element aliases a static allocation. Each candidate is
    // checked on entry and on all back edges, under its presence guard.
    const cases = domain.negative.filter((value) => value < -2).map((value) => binary("==", tag, integer(value)))
    if (domain.input) cases.push(binary(">=", tag, integer(0)))
    if (domain.dynamic) cases.push(binary("&&", binary("<", tag, integer(-2)), binary("!=", binary("%", tag, integer(2)), integer(0))))
    return cases.length ? cases.reduce((left, right) => binary("||", left, right)) : undefined
  }
}

const joinCollections = (left: Domain, right: Domain): Domain =>
  left.kind === "bottom" || right.kind === "bottom" ? bottom : left.kind === "collection" && right.kind === "collection" ? join(left, right) : unknown
