import type { Node } from "../../../lang/ts"
import { dispatch } from "./events"
import { requests, Transactions } from "./idb-transactions"
import { Connection, Database, ObjectStore, RequestValue, Transaction, type OpenOperation, type StoreData, type TxMode } from "./idb-types"
import { IDB, Opaque, seq, siteOf, type Projection } from "./model"
import type { Scheduler } from "./scheduler"
import type { Transfers } from "./transfer"
import { Builtin, ListValue, RecordValue, ScriptThrow, isScalar, prop, raw, scalar, string, truth, undef, type Run, type Value } from "./values"
import { unhandled, type Frame, type Unhandled, type Vm } from "./vm"

export class IndexedDb {
  readonly factory = new RecordValue("IDBFactory")
  readonly databases = new Map<string, Database>()
  readonly transactions: Transactions
  private id = 1

  constructor(
    readonly schedule: Scheduler,
    transfers: Transfers
  ) {
    this.transactions = new Transactions(schedule, transfers, () => this.id++)
  }

  attach(vm: Vm): void {
    this.schedule.onCheckpoint((agent, turn) => this.transactions.checkpoint(vm, agent, turn))
  }

  get(target: Value, key: string, node: Node): Value | Unhandled {
    if (target === this.factory && ["open", "deleteDatabase"].includes(key)) return new Builtin("idb-factory." + key, target)
    if (target instanceof Connection) {
      if (key === "name") return scalar(target.database.name)
      if (key === "version") return scalar(target.database.version)
      if (["close", "transaction", "createObjectStore", "deleteObjectStore"].includes(key)) return new Builtin("idb-db." + key, target)
    } else if (target instanceof Transaction) {
      if (key === "db") return target.connection
      if (key === "mode") return scalar(target.mode === "UpgradeMode" ? "versionchange" : target.mode === "ReadonlyMode" ? "readonly" : "readwrite")
      if (target.connection.wrapper && key === "done") return target.completion
      if (target.connection.wrapper && key === "store") return target.scopes.length === 1 ? this.transactions.objectStore(target, target.scopes[0]!, node) : undef
      if (["objectStore", "abort", "commit"].includes(key)) return new Builtin("idb-tx." + key, target)
    } else if (target instanceof ObjectStore) {
      if (key === "transaction") return target.transaction
      if (key === "name") return scalar(target.data.name)
      if (requests.has(key)) return new Builtin("idb-store." + key, target)
    } else if (target instanceof RequestValue) {
      if (key === "transaction") return target.transaction ?? scalar(null)
      if (key === "readyState") return scalar(target.done ? "done" : "pending")
      if (key === "source") return target.source ?? scalar(null)
      if (key === "result" || key === "error") {
        if (!target.done) throw new ScriptThrow(undefined, "InvalidStateError", "Request is pending")
        return key === "result" ? target.result : isScalar(target.error) && target.error.raw === undefined ? scalar(null) : target.error
      }
    }
    return unhandled
  }

  call(method: Builtin, receiver: Value, args: readonly Value[], node: Node, frame: Frame, vm: Vm): Value | Unhandled {
    const name = method.name
    if (!(name.startsWith("idb-") || name.startsWith("idb."))) return unhandled
    const first = args[0] ?? undef
    const second = args[1] ?? undef
    if (name.startsWith("idb.") && !["idb.openDB", "idb.deleteDB"].includes(name)) throw new Opaque(node, `Unsupported idb helper '${name}'.`, IDB)
    if (name.startsWith("idb.") || method.receiver === this.factory) {
      if (!name.startsWith("idb.") && receiver !== this.factory) throw new ScriptThrow(undefined, "TypeError", "Illegal IndexedDB factory invocation")
      if (args.length === 0) throw new ScriptThrow(undefined, "TypeError", "Database name is required")
      const deleting = name === "idb-factory.deleteDatabase" || name === "idb.deleteDB"
      const versionValue = deleting ? undefined : raw(second, node)
      const version = versionValue === undefined ? undefined : Number(versionValue)
      if (version !== undefined && (!Number.isSafeInteger(version) || version <= 0))
        throw new Opaque(node, "IndexedDB version is outside the supported safe positive integer range.", IDB)
      return this.open(string(first, node), version, deleting, name.startsWith("idb."), node, frame, deleting ? second : (args[2] ?? undef), vm)
    }
    const target = method.receiver
    if (target !== receiver) throw new ScriptThrow(undefined, "TypeError", "Illegal IndexedDB method invocation")
    if (target instanceof Connection) {
      if (name === "idb-db.close") {
        target.closing = true
        this.transactions.finishConnection(target)
        return undef
      }
      if (name === "idb-db.transaction") {
        if (target.closed || target.closing || target.upgrade !== undefined) throw new ScriptThrow(undefined, "InvalidStateError", "Database connection cannot open a transaction")
        if (args.length === 0) throw new ScriptThrow(undefined, "TypeError", "Transaction scope is required")
        const scopes = first instanceof ListValue ? first.elements.map((item) => string(item, node)) : [string(first, node)]
        const modeValue = isScalar(second) && second.raw === undefined ? "readonly" : string(second, node)
        if (modeValue !== "readonly" && modeValue !== "readwrite") throw new ScriptThrow(undefined, "TypeError", "Invalid transaction mode")
        if (scopes.length === 0) throw new ScriptThrow(undefined, "InvalidAccessError", "Empty transaction scope")
        if (scopes.some((scope) => !target.database.stores.has(scope))) throw new ScriptThrow(undefined, "NotFoundError", "Object store is unavailable")
        const mode: TxMode = modeValue === "readonly" ? "ReadonlyMode" : "ReadwriteMode"
        return this.transactions.create(target, scopes, mode, node, frame)
      }
      const tx = target.upgrade ?? target.lastUpgrade
      if (tx === undefined) throw new ScriptThrow(undefined, "InvalidStateError", "Schema changes need an upgrade transaction")
      this.transactions.schemaOperation(tx, name, node)
      const label = string(first, node)
      const stores = target.database.stores
      if (name === "idb-db.deleteObjectStore") {
        if (!stores.delete(label)) throw new ScriptThrow(undefined, "NotFoundError", "Object store is unavailable")
        return undef
      }
      if (stores.has(label)) throw new ScriptThrow(undefined, "ConstraintError", "Object store already exists")
      const source = prop(second, "keyPath")
      const keyPath = isScalar(source) && source.raw == null ? undefined : string(source, node)
      if (keyPath !== undefined && (keyPath.includes(".") || keyPath === ""))
        throw new Opaque(node, "IndexedDB nested or empty inline key paths need key extraction semantics.", IDB)
      const data: StoreData = { id: this.id++, name: label, keyPath, autoIncrement: truth(prop(second, "autoIncrement"), node), records: new Map(), nextKey: 1 }
      stores.set(label, data)
      return this.transactions.objectStore(tx, label, node)
    }
    if (target instanceof Transaction) {
      if (name === "idb-tx.objectStore") return this.transactions.objectStore(target, string(first, node), node)
      if (name === "idb-tx.commit") this.transactions.commit(target, node, vm)
      else this.transactions.abort(target, vm, node)
      return undef
    }
    if (target instanceof ObjectStore) return this.transactions.request(target, name.slice("idb-store.".length), args, node, frame, vm)
    return unhandled
  }

  private open(name: string, version: number | undefined, deleting: boolean, wrapper: boolean, node: Node, frame: Frame, options: Value, vm: Vm): Value {
    const database = this.databases.get(name) ?? new Database(this.id++, name)
    this.databases.set(name, database)
    const request = new RequestValue()
    const entry: OpenOperation = {
      id: this.id++,
      database,
      request,
      version,
      deleting,
      wrapper,
      node,
      frame,
      options,
      notified: 0,
      previousVersion: 0,
      desiredVersion: 0,
      stage: "QueuedOpen",
    }
    database.opens.push(entry)
    this.schedule.note(deleting ? "Queue IndexedDB delete" : "Queue IndexedDB open", node, { database: name, version })
    this.schedule.task(frame.realm, "Process IndexedDB connection queue", "db-open:" + entry.id, () => this.begin(entry, vm), {
      ready: () => database.opens.find((item) => item.stage !== "FinishedOpen" && item.stage !== "FailedOpen") === entry,
    })
    return wrapper ? request.promise : request
  }

  private async *begin(entry: OpenOperation, vm: Vm): Run<void> {
    const { database, frame, deleting } = entry
    entry.previousVersion = database.version
    entry.desiredVersion = deleting ? 0 : (entry.version ?? Math.max(1, database.version))
    if (!deleting && entry.desiredVersion < database.version) {
      yield* this.fail(entry, vm, new ScriptThrow(undefined, "VersionError", "Requested version precedes the database version"))
      return
    }
    if (!deleting && entry.desiredVersion === database.version) {
      const connection = new Connection(this.id++, database, frame.realm, entry.wrapper)
      database.connections.push(connection)
      yield* this.complete(entry, connection, vm)
      return
    }
    entry.stage = "WaitingOpen"
    const previous = database.connections.filter((connection) => !connection.closed)
    entry.notified = previous.length
    for (const socket of previous) {
      this.schedule.task(socket.realm, "Dispatch IndexedDB versionchange", "db-versionchange", () => this.notify(entry, socket, vm))
    }
    this.schedule.task(frame.realm, "Check IndexedDB upgrade blockers", "db-open:" + entry.id, () => this.afterNotify(entry, vm), {
      ready: () => entry.notified === 0,
    })
  }

  private async *notify(entry: OpenOperation, connection: Connection, vm: Vm): Run<void> {
    const { frame, node, database, deleting } = entry
    if (!connection.closed && !connection.closing) {
      const dispatcher = vm.frame(connection.realm, frame.scope)
      const fields = { oldVersion: scalar(entry.previousVersion), newVersion: deleting ? scalar(null) : scalar(entry.desiredVersion) }
      this.schedule.note("Versionchange reaches open connection", node, { database: database.name, connection: connection.id, requestedVersion: entry.desiredVersion })
      yield* dispatch(vm, connection, "versionchange", dispatcher, node, fields)
    }
    entry.notified -= 1
  }

  private async *afterNotify(entry: OpenOperation, vm: Vm): Run<void> {
    const { database, frame, deleting, node, request } = entry
    if (database.connections.some((connection) => !connection.closed)) {
      const fields = { oldVersion: scalar(entry.previousVersion), newVersion: deleting ? scalar(null) : scalar(entry.desiredVersion) }
      if (entry.wrapper) {
        const callback = prop(entry.options, "blocked")
        if (vm.callable(callback)) {
          const event = new RecordValue("Event")
          for (const [key, field] of Object.entries(fields)) event.properties.set(key, field)
          yield* vm.invoke(callback, [fields.oldVersion, fields.newVersion, event], undef, node, frame)
        }
      } else yield* dispatch(vm, request, "blocked", frame, node, fields)
    }
    this.schedule.task(frame.realm, "Continue IndexedDB upgrade", "db-open:" + entry.id, () => this.upgrade(entry, vm), {
      ready: () => database.connections.every((connection) => connection.closed),
    })
  }

  private async *upgrade(entry: OpenOperation, vm: Vm): Run<void> {
    const { database, deleting, frame, node, request } = entry
    if (deleting) {
      database.stores.clear()
      database.version = 0
      yield* this.complete(entry, undef, vm)
      return
    }
    entry.stage = "UpgradingOpen"
    const connection = new Connection(this.id++, database, frame.realm, entry.wrapper)
    database.connections.push(connection)
    const earlier = [...database.stores]
    database.version = entry.desiredVersion
    const tx = this.transactions.create(connection, [...database.stores.keys()], "UpgradeMode", node, frame, (success) => {
      delete request.transaction
      delete connection.upgrade
      this.schedule.task(frame.realm, "Deliver IndexedDB open result", "db-open:" + entry.id, () => this.finishUpgrade(entry, connection, earlier, success, vm))
    })
    request.transaction = tx
    request.result = connection
    request.done = true
    connection.upgrade = tx
    connection.lastUpgrade = tx
    const fields = { oldVersion: scalar(entry.previousVersion), newVersion: scalar(entry.desiredVersion) }
    if (entry.wrapper) {
      const callback = prop(entry.options, "upgrade")
      if (vm.callable(callback)) {
        const event = new RecordValue("Event")
        for (const [key, field] of Object.entries(fields)) event.properties.set(key, field)
        try {
          yield* vm.invoke(callback, [connection, fields.oldVersion, fields.newVersion, tx, event], undef, node, frame)
        } catch (error) {
          if (!(error instanceof ScriptThrow)) throw error
          this.transactions.abort(tx, vm, node, error)
        }
      }
    } else {
      const result = yield* dispatch(vm, request, "upgradeneeded", frame, node, fields)
      if (result.errors.length > 0) this.transactions.abort(tx, vm, node, result.errors[0])
    }
  }

  private async *finishUpgrade(entry: OpenOperation, connection: Connection, previousStores: readonly [string, StoreData][], success: boolean, vm: Vm): Run<void> {
    if (success) {
      yield* this.complete(entry, connection, vm)
      return
    }
    const { database } = entry
    database.version = entry.previousVersion
    database.stores.clear()
    for (const [name, value] of previousStores) database.stores.set(name, value)
    connection.closed = true
    yield* this.fail(entry, vm, new ScriptThrow(undefined, "AbortError", "Upgrade transaction aborted"))
  }

  private async *complete(entry: OpenOperation, result: Value, vm: Vm): Run<void> {
    const { request, frame, node } = entry
    entry.stage = "FinishedOpen"
    request.done = true
    request.result = result
    if (!entry.wrapper) yield* dispatch(vm, request, "success", frame, node)
    else if (result instanceof Connection) {
      const blocking = prop(entry.options, "blocking")
      if (vm.callable(blocking)) {
        const forwarding = new Builtin("idb.blocking", result)
        result.setProperty("onversionchange", forwarding)
        this.blockingHandlers.set(forwarding, { blocking, frame })
      }
    }
    this.schedule.resolve(request.promise, result)
  }

  private async *fail(entry: OpenOperation, vm: Vm, error: ScriptThrow): Run<void> {
    entry.stage = "FailedOpen"
    entry.request.done = true
    entry.request.error = error.value
    if (!entry.wrapper) yield* dispatch(vm, entry.request, "error", entry.frame, entry.node)
    this.schedule.settle(entry.request.promise, { ok: false, error })
  }

  readonly blockingHandlers = new WeakMap<Builtin, { readonly blocking: Value; readonly frame: Frame }>()

  projections(): Projection[] {
    const upgrades = [...this.databases.values()].flatMap((database) => {
      return database.opens.flatMap((open) => {
        if (open.stage === "QueuedOpen" || open.stage === "FailedOpen" || (!open.deleting && open.desiredVersion <= open.previousVersion)) return []
        const blockers = open.stage === "WaitingOpen" ? database.connections.filter((socket) => !socket.closed) : []
        const facts = seq(blockers.map((socket) => `UpgradeConnection(${socket.id}, ${database.id}, ${socket.closing}, ${socket.closed})`))
        return [
          {
            rule: IDB,
            site: siteOf(open.node),
            property: "This requested database upgrade or deletion can pass the existing-connection close barrier.",
            violation:
              open.notified === 0
                ? "An existing IndexedDB connection remains open after versionchange delivery and prevents this upgrade or deletion from starting."
                : "An existing IndexedDB connection cannot receive its queued versionchange event and prevents this upgrade or deletion from starting.",
            formula: `UpgradeCanProceed(${database.id}, ${open.previousVersion}, ${open.desiredVersion}, ${open.deleting}, ${open.notified}, ${facts})`,
            witness: {
              database: database.name,
              oldVersion: open.previousVersion,
              version: open.desiredVersion,
              deleting: open.deleting,
              outstandingVersionchangeDelivery: open.notified,
              stage: open.stage,
              connections: blockers.map((socket) => ({ connection: socket.id, realm: socket.realm.id, path: socket.realm.path, closePending: socket.closing })),
            },
          } satisfies Projection,
        ]
      })
    })
    return [...this.transactions.rows, ...upgrades]
  }
}
