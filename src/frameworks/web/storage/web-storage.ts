import type { Node } from "../../../lang/ts"
import { STORAGE, Opaque, seq, siteOf, type Projection } from "./model"
import type { Scheduler } from "./scheduler"
import { Builtin, RecordValue, ScriptThrow, isScalar, readsOf, scalar, string, undef, type Realm, type Run, type Value } from "./values"
import { unhandled, type Frame, type Unhandled } from "./vm"

type StorageKind = "localStorage" | "sessionStorage"

interface Snapshot {
  readonly event: number
  readonly cell: number
  readonly key: string
  readonly context: number
  readonly agent: number
  readonly revision: number
  readonly value: string | null
  readonly site: ReturnType<typeof siteOf>
}

interface Mutation extends Snapshot {
  readonly previous: string | null
}

interface Cell {
  readonly id: number
  revision: number
  value: string | null
  readonly history: Mutation[]
}

class StorageArea extends RecordValue {
  constructor(
    readonly kind: StorageKind,
    readonly session: number,
    readonly cells: Map<string, Cell>
  ) {
    super("Storage")
  }
}

const methods = new Set(["getItem", "setItem", "removeItem", "clear", "key"])

export class WebStorage {
  private readonly wrappers = new Map<string, StorageArea>()
  private readonly backing = new Map<string, Map<string, Cell>>()
  readonly reads = new Map<number, Snapshot>()
  readonly rows: Projection[] = []
  private valueIds = new Map<string | null, number>([[null, 0]])
  private id = 1

  constructor(
    readonly schedule: Scheduler,
    readonly changed: (realm: Realm, area: RecordValue, key: string | null, previous: string | null, next: string | null) => void
  ) {}

  area(kind: StorageKind, realm: Realm): Value {
    if (realm.type !== "window") return undef
    const session = kind === "localStorage" ? 0 : realm.session
    const existing = this.existing(kind, realm)
    if (existing !== undefined) return existing
    const group = kind + ":" + session
    const cells = this.backing.get(group) ?? new Map<string, Cell>()
    this.backing.set(group, cells)
    const area = new StorageArea(kind, session, cells)
    this.wrappers.set(kind + ":" + realm.id, area)
    return area
  }

  existing(kind: StorageKind, realm: Realm): StorageArea | undefined {
    return this.wrappers.get(kind + ":" + realm.id)
  }

  copySession(source: Realm, destination: Realm): void {
    const initial = this.backing.get("sessionStorage:" + source.session)
    if (initial === undefined) return
    const copied = new Map<string, Cell>()
    for (const [key, cell] of initial) {
      if (cell.value !== null) copied.set(key, { id: this.id++, value: cell.value, revision: 0, history: [] })
    }
    this.backing.set("sessionStorage:" + destination.session, copied)
  }

  private cell(area: StorageArea, key: string): Cell {
    const old = area.cells.get(key)
    if (old !== undefined) return old
    const cell: Cell = { id: this.id++, revision: 0, value: null, history: [] }
    area.cells.set(key, cell)
    return cell
  }

  private valueId(value: string | null): number {
    const old = this.valueIds.get(value)
    if (old !== undefined) return old
    const id = this.valueIds.size
    this.valueIds.set(value, id)
    return id
  }

  async *get(area: Value, key: string, node: Node, frame: Frame): Run<Value | Unhandled> {
    if (!(area instanceof StorageArea)) return unhandled
    if (methods.has(key)) return new Builtin("storage." + key, area)
    if (key === "length") return scalar([...area.cells.values()].filter((cell) => cell.value !== null).length)
    if (["__proto__", "constructor", "toString", "valueOf"].includes(key)) throw new Opaque(node, "A Web Storage named property collides with an inherited property.", STORAGE)
    const value = yield* this.read(area, key, node, frame.realm)
    return isScalar(value) && value.raw === null ? scalar(undefined, value.reads) : value
  }

  async *set(area: Value, key: string, value: Value, node: Node, frame: Frame): Run<boolean> {
    if (!(area instanceof StorageArea)) return false
    if (key === "__proto__") throw new Opaque(node, "A Web Storage named property collides with an inherited property.", STORAGE)
    yield* this.write(area, key, string(value, node), [...readsOf(value), ...frame.reads], node, frame.realm)
    return true
  }

  async *call(method: Builtin, receiver: Value, args: readonly Value[], node: Node, frame: Frame): Run<Value | Unhandled> {
    if (!method.name.startsWith("storage.")) return unhandled
    const area = method.receiver
    if (!(area instanceof StorageArea) || receiver !== area) throw new ScriptThrow(undefined, "TypeError", "Illegal Storage method invocation")
    const operation = method.name.slice("storage.".length)
    if (operation === "clear") {
      yield { kind: "pause" }
      let removed = false
      for (const [key, cell] of area.cells) {
        if (cell.value === null) continue
        this.mutate(area, key, null, frame.reads, node, frame.realm)
        removed = true
      }
      if (removed) this.changed(frame.realm, area, null, null, null)
      return undef
    }
    if (args.length === 0 || (operation === "setItem" && args.length < 2)) throw new ScriptThrow(undefined, "TypeError", "Storage method needs its key and value arguments")
    if (operation === "key") {
      const index = Number(string(args[0]!, node)) >>> 0
      const occupied = [...area.cells].filter(([, cell]) => cell.value !== null)
      if (occupied.length > 1) throw new Opaque(node, "Storage key enumeration order is implementation-defined.", STORAGE)
      return scalar(occupied[index]?.[0] ?? null)
    }
    const key = string(args[0]!, node)
    if (operation === "getItem") return yield* this.read(area, key, node, frame.realm)
    const value = operation === "removeItem" ? null : string(args[1]!, node)
    const uses = [...readsOf(args[0]!), ...readsOf(args[1] ?? undef), ...frame.reads]
    yield* this.write(area, key, value, uses, node, frame.realm)
    return undef
  }

  private async *read(area: StorageArea, key: string, node: Node, realm: Realm): Run {
    yield { kind: "pause" }
    const cell = this.cell(area, key)
    const event: Snapshot = {
      event: this.id++,
      cell: cell.id,
      key,
      context: realm.id,
      agent: realm.agent,
      revision: cell.revision,
      value: cell.value,
      site: siteOf(node),
    }
    this.reads.set(event.event, event)
    this.schedule.note("Read storage snapshot", node, { storage: area.kind, key, snapshot: event.event, revision: event.revision, value: cell.value })
    return scalar(cell.value, [event.event])
  }

  private async *write(area: StorageArea, key: string, value: string | null, uses: readonly number[], node: Node, realm: Realm): Run<void> {
    yield { kind: "pause" }
    const change = this.mutate(area, key, value, uses, node, realm)
    if (change) this.changed(realm, area, key, change.previous, change.value)
  }

  private mutate(area: StorageArea, key: string, value: string | null, uses: readonly number[], node: Node, realm: Realm): Mutation | undefined {
    const cell = this.cell(area, key)
    const event: Mutation = {
      event: this.id++,
      cell: cell.id,
      key,
      context: realm.id,
      agent: realm.agent,
      revision: cell.revision + 1,
      value,
      previous: cell.value,
      site: siteOf(node),
    }
    const snapshots = [...new Set(uses)].flatMap((id) => {
      const read = this.reads.get(id)
      return read?.cell === cell.id && read.context === realm.id ? [read] : []
    })
    const recent = snapshots.sort((a, b) => a.event - b.event).at(-1)
    if (recent !== undefined) {
      const epoch = (current: Snapshot): string => `StorageVersion(${current.cell}, ${current.context}, ${current.revision}, ${this.valueId(current.value)})`
      const changes = cell.history.filter((item) => item.revision > recent.revision)
      this.rows.push({
        rule: STORAGE,
        site: event.site,
        property: "A storage write does not overwrite another context's update after its most recent same-key input snapshot.",
        violation: "This read-modify-write can overwrite a change from another context that was not present in its snapshot.",
        formula: `SnapshotFresh(${epoch(recent)}, ${epoch(event)}, ${this.valueId(cell.value)}, ${seq(changes.map(epoch))})`,
        witness: { storage: area.kind, session: area.session, snapshot: recent, write: event, intervening: changes },
      })
    }
    if (cell.value === value) return undefined
    cell.history.push(event)
    cell.revision = event.revision
    cell.value = value
    this.schedule.note("Write storage value", node, { storage: area.kind, key, context: realm.id, revision: event.revision, value })
    return event
  }
}

export const storageScope = (area: RecordValue): { readonly kind: StorageKind; readonly session: number } | undefined =>
  area instanceof StorageArea ? { kind: area.kind, session: area.session } : undefined
