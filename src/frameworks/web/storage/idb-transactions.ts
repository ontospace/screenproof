import type { Node } from "../../../lang/ts"
import { dispatch } from "./events"
import { Database, Connection, ObjectStore, RequestValue, Transaction, finished, type StoreData, type TxMode } from "./idb-types"
import { IDB, Opaque, ints, seq, siteOf, type Projection } from "./model"
import type { Scheduler } from "./scheduler"
import type { Transfers } from "./transfer"
import { ListValue, RecordValue, ScriptThrow, isScalar, prop, raw, scalar, undef, type Run, type Value } from "./values"
import type { Frame, Vm } from "./vm"

const writes = new Set(["put", "add", "delete", "clear"])
export const requests = new Set([...writes, "get", "getKey", "getAll", "getAllKeys", "count", "index", "openCursor", "openKeyCursor"])
type TxOp = "StoreHandle" | "RequestOp" | "CommitOp"

interface RequestWork {
  readonly tx: Transaction
  readonly data: StoreData
  readonly request: RequestValue
  readonly method: string
  readonly key: string | undefined
  readonly recordKey: Value
  readonly generated: boolean
  readonly write: boolean
  readonly value: Value
  readonly node: Node
  readonly frame: Frame
}

export class Transactions {
  readonly all: Transaction[] = []
  readonly rows: Projection[] = []
  private readonly stores = new Map<string, number>()

  constructor(
    readonly schedule: Scheduler,
    readonly clone: Transfers,
    readonly nextId: () => number
  ) {}

  storeId(name: string): number {
    const old = this.stores.get(name)
    if (old !== undefined) return old
    const id = this.stores.size + 1
    this.stores.set(name, id)
    return id
  }

  create(connection: Connection, scope: readonly string[], mode: TxMode, node: Node, frame: Frame, finishUpgrade?: (success: boolean) => void): Transaction {
    const tx = new Transaction(this.nextId(), connection, [...new Set(scope)], mode, node, frame, this.schedule.turn, finishUpgrade)
    this.all.push(tx)
    connection.database.transactions.push(tx)
    this.schedule.note("Create IndexedDB transaction", node, { transaction: tx.id, database: connection.database.name, scope: tx.scopes, mode })
    return tx
  }

  checkpoint(vm: Vm, agent: number, turn: number): void {
    for (const tx of this.all) {
      if (tx.frame.realm.agent === agent && tx.activeTurn === turn) {
        tx.activeTurn = 0
        this.mayCommit(tx, vm)
      }
    }
  }

  private blockers(tx: Transaction): Transaction[] {
    if (tx.mode === "UpgradeMode") return []
    return tx.connection.database.transactions.filter(
      (prior) =>
        prior.id < tx.id &&
        !finished(prior) &&
        (prior.mode === "UpgradeMode" || ((tx.mode !== "ReadonlyMode" || prior.mode !== "ReadonlyMode") && prior.scopes.some((name) => tx.scopes.includes(name))))
    )
  }

  private start(tx: Transaction, node: Node): void {
    if (tx.started) return
    const older = tx.connection.database.transactions.filter((prior) => prior.id < tx.id)
    const term = (item: Transaction): string =>
      `TxSchedule(${item.id}, ${item.connection.database.id}, ${item.mode}, ${item.phase}, ${ints(item.scopes.map((name) => this.storeId(name)))})`
    this.rows.push({
      rule: IDB,
      site: siteOf(tx.node),
      property: "This IndexedDB transaction starts only after earlier conflicting transaction scopes finish.",
      violation: "An IndexedDB transaction starts before an older overlapping transaction completes.",
      formula: `MayStart(${term(tx)}, ${seq(older.map(term))})`,
      witness: {
        database: tx.connection.database.name,
        transaction: tx.id,
        scope: tx.scopes,
        mode: tx.mode,
        older: older.map((item) => ({ transaction: item.id, scope: item.scopes, mode: item.mode, phase: item.phase })),
      },
    })
    tx.started = true
    this.schedule.note("Start IndexedDB transaction", node, { transaction: tx.id })
  }

  private check(tx: Transaction, operation: TxOp, method: string, node: Node): void {
    const turn = this.schedule.turn
    const phase = tx.phase
    const active = tx.activeTurn !== 0 && tx.activeTurn === turn
    const formula = `TransactionAllows(${operation}, ${phase}, ${tx.frame.realm.agent}, ${tx.activeTurn}, ${this.schedule.agent}, ${turn})`
    this.rows.push({
      rule: IDB,
      site: siteOf(node),
      property: "This IndexedDB operation runs during an allowed transaction lifetime.",
      violation: "This operation reaches a transaction after its active job has ended or the transaction has finished.",
      formula,
      witness: {
        database: tx.connection.database.name,
        transaction: tx.id,
        scope: tx.scopes,
        mode: tx.mode,
        operation: method,
        phase,
        createdAt: siteOf(tx.node),
        activeTurn: tx.activeTurn,
        useTurn: turn,
        pendingRequests: tx.pending,
      },
    })
    if (operation === "StoreHandle") {
      if (finished(tx)) throw new ScriptThrow(undefined, "InvalidStateError", "Transaction is finished")
    } else if (phase !== "OpenTx" || !active) {
      throw new ScriptThrow(undefined, operation === "CommitOp" ? "InvalidStateError" : "TransactionInactiveError", "Transaction is not active")
    }
  }

  schemaOperation(tx: Transaction, method: string, node: Node): void {
    this.check(tx, "RequestOp", method.slice("idb-db.".length), node)
  }

  objectStore(tx: Transaction, name: string, node: Node): ObjectStore {
    this.check(tx, "StoreHandle", "objectStore", node)
    const data = tx.connection.database.stores.get(name)
    if (data === undefined || (tx.mode !== "UpgradeMode" && !tx.scopes.includes(name))) throw new ScriptThrow(undefined, "NotFoundError", "Store is outside the transaction scope")
    const existing = tx.handles.get(name)
    if (existing !== undefined) return existing
    const handle = new ObjectStore(data, tx)
    tx.handles.set(name, handle)
    return handle
  }

  commit(tx: Transaction, node: Node, vm: Vm): void {
    this.check(tx, "CommitOp", "commit", node)
    tx.phase = "CommittingTx"
    tx.activeTurn = 0
    this.mayCommit(tx, vm)
  }

  finishConnection(connection: Connection): void {
    if (!connection.closing) return
    if (connection.database.transactions.every((tx) => tx.connection !== connection || finished(tx))) {
      connection.closed = true
      this.schedule.note("Close IndexedDB connection", undefined, { database: connection.database.name, connection: connection.id })
    }
  }

  abort(tx: Transaction, vm: Vm, node: Node, reason = new ScriptThrow(undefined, "AbortError", "Transaction aborted")): void {
    if (finished(tx)) throw new ScriptThrow(undefined, "InvalidStateError", "Transaction cannot be aborted")
    tx.phase = "AbortedTx"
    tx.activeTurn = 0
    tx.updates.clear()
    tx.keyCounters.clear()
    tx.properties.set("error", reason.value)
    this.finishConnection(tx.connection)
    const schedule = this.schedule
    schedule.task(tx.frame.realm, "Dispatch IndexedDB abort", "tx-result:" + tx.id, async function* () {
      yield* dispatch(vm, tx, "abort", tx.frame, node)
      schedule.settle(tx.completion, { ok: false, error: reason })
      tx.finishUpgrade?.(false)
    })
  }

  private mayCommit(tx: Transaction, vm: Vm): void {
    if (tx.queuedCommit || finished(tx) || tx.pending > 0 || tx.activeTurn !== 0) return
    tx.queuedCommit = true
    this.schedule.task(tx.frame.realm, "Commit IndexedDB transaction", "tx-work:" + tx.id, () => this.commitJob(tx, vm), {
      ready: () => finished(tx) || this.blockers(tx).length === 0,
    })
  }

  private async *commitJob(tx: Transaction, vm: Vm): Run<void> {
    if (finished(tx)) return
    this.start(tx, tx.node)
    tx.phase = "FinishedTx"
    for (const [data, records] of tx.updates) data.records = records
    for (const [data, counter] of tx.keyCounters) data.nextKey = counter
    this.finishConnection(tx.connection)
    this.schedule.note("Finish IndexedDB commit", tx.node, { transaction: tx.id })
    yield* dispatch(vm, tx, "complete", tx.frame, tx.node)
    this.schedule.resolve(tx.completion, undef)
    tx.finishUpgrade?.(true)
  }

  private key(value: Value, node: Node): string {
    const input = raw(value, node)
    if (typeof input === "string") return "s:" + input
    if (typeof input === "number" && !Number.isNaN(input)) return "n:" + input
    if (input === undefined) throw new ScriptThrow(undefined, "DataError", "The record key is missing")
    throw new Opaque(node, "Compound IndexedDB key comparison requires the full key-domain order.", IDB)
  }

  request(handle: ObjectStore, method: string, args: readonly Value[], node: Node, frame: Frame, vm: Vm): Value {
    const tx = handle.transaction
    this.check(tx, "RequestOp", method, node)
    const data = handle.data
    const database: Database = tx.connection.database
    if (database.stores.get(data.name) !== data) throw new ScriptThrow(undefined, "InvalidStateError", "Object store was deleted")
    if (writes.has(method) && tx.mode === "ReadonlyMode") throw new ScriptThrow(undefined, "ReadOnlyError", "Transaction is read-only")
    if (method === "index" || method === "openCursor" || method === "openKeyCursor")
      throw new Opaque(node, "IndexedDB index or cursor traversal needs an ordered key/range model.", IDB)
    const write = method === "put" || method === "add"
    const first = args[0] ?? undef
    const second = args[1] ?? undef
    const isMissing = (value: Value): boolean => isScalar(value) && value.raw === undefined
    const value = write ? this.clone.clone(first, undef, node, false, tx.frame.realm.agent) : undef
    let recordKey: Value = write ? second : first
    if (write && data.keyPath !== undefined) {
      if (!isMissing(second)) throw new ScriptThrow(undefined, "DataError", "Inline key store does not take an explicit key")
      recordKey = prop(value, data.keyPath)
    }
    const generated = write && data.autoIncrement && isMissing(recordKey)
    const needsKey = write || method === "get" || method === "getKey" || method === "delete"
    const optionalKey = method === "getAll" || method === "getAllKeys" || method === "count"
    const key = generated || !(needsKey || (optionalKey && !isMissing(recordKey))) ? undefined : this.key(recordKey, node)
    if ((method === "getAll" || method === "getAllKeys") && args[1] !== undefined)
      throw new Opaque(node, "IndexedDB record-count limits and key ranges are outside the current request projection.", IDB)
    const request = new RequestValue(handle)
    request.transaction = tx
    tx.pending += 1
    this.schedule.note("Enqueue IndexedDB request", node, { method, transaction: tx.id, store: data.name, key })
    const work = { tx, data, request, method, key, recordKey, generated, write, value, node, frame }
    this.schedule.task(frame.realm, "Deliver IndexedDB " + method + " result", "tx-work:" + tx.id, () => this.deliver(work, vm), {
      ready: () => finished(tx) || this.blockers(tx).length === 0,
    })
    return tx.connection.wrapper ? request.promise : request
  }

  private async *deliver(work: RequestWork, vm: Vm): Run<void> {
    const { tx, data, request, method, key, recordKey, generated, write, value, node, frame } = work
    tx.pending -= 1
    if (finished(tx)) return
    this.start(tx, node)
    const active = tx.phase === "OpenTx"
    if (active) tx.activeTurn = this.schedule.turn
    let records = tx.updates.get(data)
    if (records === undefined) {
      records = new Map(data.records)
      if (writes.has(method)) tx.updates.set(data, records)
    }
    let actualKey = key
    let keyValue = recordKey
    if (generated) {
      const id = tx.keyCounters.get(data) ?? data.nextKey
      tx.keyCounters.set(data, id + 1)
      keyValue = scalar(id)
      actualKey = this.key(keyValue, node)
      if (data.keyPath !== undefined) {
        if (!(value instanceof RecordValue)) throw new ScriptThrow(undefined, "DataError", "Cannot inject a generated key into a scalar")
        value.properties.set(data.keyPath, keyValue)
      }
    } else if (write && data.autoIncrement && isScalar(recordKey) && typeof recordKey.raw === "number" && recordKey.raw >= 1) {
      const old = tx.keyCounters.get(data) ?? data.nextKey
      tx.keyCounters.set(data, Math.max(old, Math.floor(recordKey.raw) + 1))
    }
    request.done = true
    if (method === "add" && records.has(actualKey!)) {
      const error = new ScriptThrow(undefined, "ConstraintError", "The record key already exists")
      request.error = error.value
      const result = yield* dispatch(vm, request, "error", frame, node, {}, true)
      this.schedule.settle(request.promise, { ok: false, error })
      if (!result.prevented || result.errors.length > 0) this.abort(tx, vm, node, error)
    } else {
      if (write) {
        records.set(actualKey!, value)
        request.result = keyValue
      } else if (method === "delete") records.delete(actualKey!)
      else if (method === "clear") records.clear()
      else if (method === "get") request.result = this.clone.clone(records.get(actualKey!) ?? undef, undef, node, false, tx.frame.realm.agent)
      else if (method === "getKey") request.result = records.has(actualKey!) ? keyValue : undef
      else {
        const ordered = actualKey === undefined ? [...records] : [...records].filter(([candidate]) => candidate === actualKey)
        if (method === "count") request.result = scalar(ordered.length)
        else if (ordered.length > 1) throw new Opaque(node, "Bulk IndexedDB results need exact key order.", IDB)
        else if (method === "getAll") request.result = new ListValue(ordered.map(([, item]) => this.clone.clone(item, undef, node, false, tx.frame.realm.agent)))
        else request.result = new ListValue(ordered.map(([item]) => (item.startsWith("n:") ? scalar(Number(item.slice(2))) : scalar(item.slice(2)))))
      }
      const result = yield* dispatch(vm, request, "success", frame, node)
      this.schedule.resolve(request.promise, request.result)
      if (result.errors.length > 0) this.abort(tx, vm, node, result.errors[0])
    }
    if (tx.activeTurn === 0) this.mayCommit(tx, vm)
  }
}
