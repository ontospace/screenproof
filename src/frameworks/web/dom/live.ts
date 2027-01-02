import type { Node } from "../../../lang/ts"
import { LIVE, DomNode, label, relation, seq, type Projection } from "./model"
import type { DomTree } from "./tree"
import type { Context, Collection } from "./values"

interface Iteration {
  readonly guard: { collection: Collection; index: number; length: number; passed: boolean }
}

interface Run {
  readonly site: ReturnType<Context["site"]>
  readonly startedAt: number
  readonly initial: Map<Collection, readonly DomNode[]>
  readonly read: Map<Collection, { index: number; value: DomNode | undefined }[]>
  readonly members: Map<Collection, readonly DomNode[]>
  readonly edits: Map<Collection, { before: readonly DomNode[]; after: readonly DomNode[] }[]>
  readonly iterations: Iteration[]
  phase: "guard" | "body" | "increment"
}

export class LiveScan {
  readonly rows: Projection[] = []
  readonly open: Run[] = []
  readonly origins = new WeakMap<Node, Collection>()
  readonly lengths = new WeakMap<Node, { readonly collection: Collection; readonly offset: number }>()
  readonly arrays = new WeakMap<unknown[], Collection>()
  readonly seen = new Set<string>()
  constructor(
    readonly tree: DomTree,
    readonly context: Context
  ) {}

  enter(node: Node): Run {
    const task: Run = {
      site: this.context.site(node),
      startedAt: this.tree.mutations.length,
      initial: new Map(),
      read: new Map(),
      members: new Map(),
      edits: new Map(),
      iterations: [],
      phase: "guard",
    }
    this.open.push(task)
    return task
  }

  collectionLength(collection: Collection, node: Node): number {
    this.lengths.set(node, { collection, offset: 0 })
    return this.observe(collection).length
  }

  private observe(collection: Collection): readonly DomNode[] {
    const current = collection.values()
    for (const loop of this.open) {
      const prior = loop.members.get(collection)
      if (prior === undefined) {
        loop.initial.set(collection, [...current])
        loop.members.set(collection, [...current])
      } else if (prior.length !== current.length || prior.some((child, index) => child !== current[index])) {
        const after = [...current]
        loop.members.set(collection, after)
        if (collection.live) {
          const edits = loop.edits.get(collection) ?? []
          edits.push({ before: prior, after })
          loop.edits.set(collection, edits)
        }
      }
    }
    return current
  }

  index(collection: Collection, index: number): DomNode | undefined {
    const value = this.observe(collection)[index]
    for (const loop of this.open) {
      if (loop.phase !== "body") continue
      const prior = loop.read.get(collection) ?? []
      loop.read.set(collection, prior)
      prior.push({ index, value })
    }
    return value
  }

  offset(node: Node, base: Node, amount: number): void {
    const origin = this.lengths.get(base)
    if (origin !== undefined && Number.isSafeInteger(amount) && Number.isSafeInteger(origin.offset + amount))
      this.lengths.set(node, { collection: origin.collection, offset: origin.offset + amount })
  }

  compare(node: Node, order: "<" | "<=", value: number, bound: number, passed: boolean): void {
    const loop = this.open.at(-1)
    const term = this.lengths.get(node)
    if (loop?.phase !== "guard" || term === undefined || !Number.isSafeInteger(value) || value < 0) return
    if ((order === "<" && term.offset !== 0) || (order === "<=" && term.offset !== -1)) return
    loop.iterations.push({ guard: { collection: term.collection, index: value, length: bound - term.offset, passed } })
  }

  exit(run: Run, exhausted: boolean): void {
    this.open.pop()
    if (!exhausted) return
    const first = run.iterations[0]
    const last = run.iterations.at(-1)
    if (
      first !== undefined &&
      last !== undefined &&
      !last.guard.passed &&
      run.iterations.every((step, index) => step.guard.collection === first.guard.collection && step.guard.index === first.guard.index + index)
    ) {
      const collection = first.guard.collection
      const reads = run.read.get(collection) ?? []
      if (reads.length > 0 && run.iterations.slice(0, -1).every((step) => reads.some((read) => read.index === step.guard.index))) {
        this.finish(run, collection, first.guard.index, reads)
        return
      }
    }
    // A reverse scan or repeated index zero may still visit every original
    // identity. Certify that occurrence only after exhausting the actual loop.
    for (const [collection, reads] of run.read) {
      const initial = run.initial.get(collection) ?? []
      if (initial.length > 0 && initial.every((child) => reads.some((read) => read.value === child))) {
        this.finish(run, collection, 0, reads)
      }
    }
  }

  private finish(run: Run, collection: Collection, start: number, reads: readonly { index: number; value: DomNode | undefined }[]): void {
    const initial = run.initial.get(collection) ?? []
    const edits = run.edits.get(collection) ?? []
    const nodeMutations = this.tree.mutations.slice(run.startedAt).filter((item) => item.owner === collection.owner)
    const finalChildren = collection.live ? collection.values() : collection.owner.children
    const selected = [...new Set(reads.flatMap((read) => (read.value === undefined ? [] : [read.value])))]
    const shifted = new Set<DomNode>()
    if (collection.live) {
      for (const edit of edits) {
        for (const [after, child] of edit.after.entries()) {
          const before = edit.before.indexOf(child)
          if (before > after) shifted.add(child)
        }
      }
    }
    const ids = (nodes: Iterable<DomNode>) => seq([...nodes].map((item) => item.id))
    const projectedEdits = collection.live ? edits.map((edit) => relation("ChildEdit", ids(edit.before), ids(edit.after))) : []
    const proposition = relation("CompleteLiveScan", ids(initial), ids(finalChildren), ids(selected), start, seq(projectedEdits))
    const key = JSON.stringify([run.site, proposition])
    if (this.seen.has(key)) return
    this.seen.add(key)
    this.rows.push({
      ...run.site,
      rule: LIVE,
      proposition,
      property: "A complete ascending child scan does not skip a surviving child displaced by mutation.",
      violation: "A DOM mutation shifts an unread child behind the ascending live collection index.",
      witness: {
        owner: label(collection.owner),
        collection: collection.live ? "live" : "snapshot",
        initial: initial.map(label),
        final: finalChildren.map(label),
        visited: selected.map(label),
        shifted: [...shifted].map(label),
        guards: run.iterations.map(({ guard: { index, length, passed } }) => ({ index, length, passed })),
        edits: edits.map((item) => ({ before: item.before.map(label), after: item.after.map(label) })),
        nodeMutations: nodeMutations.map((item) => item.operation),
      },
    })
  }
}
