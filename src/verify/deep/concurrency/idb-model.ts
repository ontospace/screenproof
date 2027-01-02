import { filterAsync, mapAsync, someAsync } from "../../../lang/ts/async"
import type { CallExpression, FunctionLikeDeclaration, Node, Statement } from "../../../lang/ts"
import { ModelLimit, type Actor, type Observation } from "./model-check"
import { network, parameter } from "./network"
import { runtime } from "./runtime"
import { ApiValue, FunctionValue, JsThrow, ObjectValue, PromiseValue, runtimeHeap, UNMODELED, type Eval, type Value } from "./runtime-values"
import { isBody, ownNodes, type SourceModel } from "./source"

const OPERATIONS = new Set(["put", "get", "getAll", "getKey", "getAllKeys", "add", "delete", "clear", "count", "openCursor", "openKeyCursor", "index", "commit", "objectStore"])
export const TRANSACTION_CODE = "idb-tx-auto-commit"
export const UPGRADE_CODE = "idb-missing-versionchange"

class Connection extends ObjectValue {
  closed = false
  readonly listeners = new Map<string, Value[]>()
  constructor() {
    super("IDBDatabase")
  }
}
class Transaction extends ObjectValue {
  active = true
  constructor() {
    super("IDBTransaction")
  }
}
class Store extends ObjectValue {
  constructor(readonly tx: Transaction) {
    super("IDBObjectStore")
  }
}
class OpenRequest extends ObjectValue {
  readonly listeners = new Map<string, Value[]>()
  constructor(db: Connection) {
    super("IDBOpenDBRequest", { result: db })
  }
}

const diagnostic = function (out: Observation[], code: string, source: SourceModel, node: Node, active: boolean, operation: string): void {
  out.push({
    code,
    line: source.line(node),
    actual: Number(!active),
    limit: 0,
    message: "An IndexedDB operation reaches an inactive transaction.",
    detail: `.${operation}() reaches a transaction that is ${active ? "active" : "already committed"}.`,
  })
}

export const idbTransactionScenario = async function (model: SourceModel, root: FunctionLikeDeclaration, candidates: readonly CallExpression[]) {
  const observations: Observation[] = []
  const transactions = new Set<Transaction>()
  let outsideTask = false
  const net = network({ allowRejection: true })
  let sawTransaction = false
  const ctx = runtime(
    model,
    runtimeHeap(),
    {
      ...net,
      ambient(name) {
        if (name === "db") return database
        return UNMODELED
      },
      await(value) {
        outsideTask = value instanceof PromiseValue && value.wait.kind === "task"
      },
      read(receiver, name, node, rt) {
        if (receiver instanceof Connection && name === "transaction") return new ApiValue("IDBDatabase.transaction", receiver)
        if (receiver instanceof Transaction && name === "done") {
          return new PromiseValue({
            label: "IDB transaction completes",
            kind: "task",
            resume: () => [
              {
                label: "transaction completes",
                get value() {
                  receiver.active = false
                  return undefined
                },
              },
            ],
          })
        }
        if (receiver instanceof Transaction || receiver instanceof Store) return new ApiValue(`IDB.${name}`, receiver)
        return net.read?.(receiver, name, node, rt) ?? UNMODELED
      },
      call(api, args, node, rt) {
        if (api.name === "crypto.subtle.digest" || api.name === "window.crypto.subtle.digest") {
          return new PromiseValue({
            label: "digest pending",
            kind: "task",
            resume: () => [{ label: "digest completes", value: new ObjectValue("ArrayBuffer") }],
          })
        }
        if (api.name === "IDBDatabase.transaction") {
          if (!(typeof args[0] === "string" || Array.isArray(args[0]))) throw new ModelLimit("Cannot resolve the IndexedDB transaction's object stores.")
          const tx = new Transaction()
          transactions.add(tx)
          sawTransaction = true
          return tx
        }
        if (api.name.startsWith("IDB.")) {
          const method = api.name.slice(4)
          const target = api.receiver
          const tx = target instanceof Store ? target.tx : target
          if (!(tx instanceof Transaction) || !OPERATIONS.has(method)) throw new ModelLimit(`Cannot lower IndexedDB .${method}().`)
          diagnostic(observations, TRANSACTION_CODE, model, node, tx.active, method)
          if (!tx.active) throw new JsThrow(new ObjectValue("DOMException", { name: "TransactionInactiveError" }))
          if (method === "objectStore") return new Store(tx)
          if (method === "commit") {
            tx.active = false
            return undefined
          }
          if (method === "index") return new Store(tx)
          // A native IDBRequest, unlike an idb wrapper promise, is not an IDB completion await.
          return new ObjectValue("IDBRequest", { result: undefined })
        }
        return net.call(api, args, node, rt)
      },
    },
    0
  )
  const database = new Connection()
  const args = await mapAsync(root.parameters, async (arg, index) => {
    const name = arg.name.getText()
    const used = await someAsync(
      candidates,
      async (call) => model.ts.isPropertyAccessExpression(call.expression) && (await model.expression(call.expression.expression)).getText() === name
    )
    return used || arg.type?.getText() === "IDBDatabase" ? database : parameter(arg, index, 0)
  })
  const actors: Actor[] = [
    {
      name: "Run the transaction callback",
      channel: "tab",
      async *run() {
        try {
          yield* ctx.invoke(new FunctionValue(root, ctx.ambientScope(root)), args, root)
        } catch (error) {
          if (!(error instanceof JsThrow)) throw error
        } finally {
          outsideTask = false
        }
        if (!sawTransaction) return
      },
    },
    {
      name: "IndexedDB commits during an external wait",
      channel: "tab",
      initiallyEnabled: () => outsideTask && [...transactions].some((tx) => tx.active),
      run() {
        for (const tx of transactions) tx.active = false
      },
    },
  ]
  return { actors, observations }
}

const enclosingBlock = function (model: SourceModel, node: Node): Statement[] {
  const { ts } = model
  for (let parent = node.parent; parent; parent = parent.parent) {
    if (ts.isSourceFile(parent) || (ts.isBlock(parent) && isBody(ts, parent.parent))) return [...parent.statements]
  }
  return []
}

const registrationStatements = async function (model: SourceModel, open: CallExpression): Promise<Statement[]> {
  const { ts } = model
  return await filterAsync(enclosingBlock(model, open), async (stmt) =>
    (await ownNodes(model, stmt)).some((node) => {
      if (ts.isBinaryExpression(node) && ts.isPropertyAccessExpression(node.left)) {
        return ["onsuccess", "onversionchange"].includes(node.left.name.text)
      }
      if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && node.expression.name.text === "addEventListener") {
        const kind = node.arguments[0]
        return kind !== undefined && ts.isStringLiteralLike(kind) && ["success", "versionchange"].includes(kind.text)
      }
      return false
    })
  )
}

export const idbVersionScenario = function (model: SourceModel, open: CallExpression) {
  const db = new Connection()
  const req = new OpenRequest(db)
  const observations: Observation[] = []
  const net = network()
  let issued = false
  let openOptions: Value
  const ctx = runtime(
    model,
    runtimeHeap(),
    {
      ...net,
      read(receiver, name, node, context) {
        if ((receiver instanceof OpenRequest || receiver instanceof Connection) && name === "addEventListener") return new ApiValue("idb.addEventListener", receiver)
        if (receiver instanceof Connection && name === "close") return new ApiValue("idb.close", receiver)
        return net.read?.(receiver, name, node, context) ?? UNMODELED
      },
      call(api, args, node, context) {
        if (api.name === "indexedDB.open" || api.name === "idb.openDB") {
          const result = node === open ? req : new OpenRequest(new Connection())
          if (node === open) openOptions = args[2]
          if (api.name === "idb.openDB")
            return new PromiseValue({
              label: "openDB succeeds",
              kind: "task",
              resume: () => [{ label: "openDB resolves", value: result.properties.get("result") }],
            })
          return result
        }
        if (api.name === "idb.close" && api.receiver instanceof Connection) {
          api.receiver.closed = true
          return undefined
        }
        if (api.name === "idb.addEventListener" && (api.receiver instanceof Connection || api.receiver instanceof OpenRequest) && typeof args[0] === "string") {
          const current = api.receiver.listeners.get(args[0]) ?? []
          current.push(args[1])
          api.receiver.listeners.set(args[0], current)
          return undefined
        }
        return net.call(api, args, node, context)
      },
    },
    0
  )
  const scope = ctx.ambientScope(open)
  const dispatch = async function* (target: OpenRequest | Connection, event: string, args: readonly Value[]): Eval<void> {
    const handler = target.properties.get(`on${event}`)
    const callbacks = [...(handler === undefined || handler === null ? [] : [handler]), ...(target.listeners.get(event) ?? [])]
    for (const callback of callbacks) {
      const callable = callback instanceof FunctionValue ? new FunctionValue(callback.fn, callback.scope, target) : callback
      yield* ctx.invoke(callable, args, open)
    }
  }
  const actors: Actor[] = [
    {
      name: "Tab 1 opens IndexedDB and installs its handlers",
      channel: "tab",
      async *run() {
        // Evaluate the actual listener-registration branches and resolve aliases to their request.
        for (const stmt of await registrationStatements(model, open)) yield* ctx.execute(stmt, scope)
        if ((await model.api(open.expression)) === "idb.openDB" && openOptions === undefined) yield* ctx.evaluate(open, scope)
        yield* dispatch(req, "success", [new ObjectValue("IDBEvent", { target: req, currentTarget: req })])
        issued = true
      },
    },
    {
      name: "Tab 2 requests a newer version",
      channel: "tab",
      initiallyEnabled: () => issued,
      async *run() {
        if (!db.closed) {
          const event = new ObjectValue("IDBVersionChangeEvent", { target: db, currentTarget: db, oldVersion: 1, newVersion: 2 })
          try {
            yield* dispatch(db, "versionchange", [event])
            if (openOptions instanceof ObjectValue) {
              const blocking = openOptions.properties.get("blocking")
              if (blocking !== undefined) yield* ctx.invoke(blocking, [1, 2, event], open)
            }
          } catch (error) {
            if (!(error instanceof JsThrow)) throw error
          }
        }
        observations.push({
          code: UPGRADE_CODE,
          line: model.line(open),
          actual: Number(!db.closed),
          limit: 0,
          message: "The older IndexedDB connection remains open after its versionchange handler.",
          detail: db.closed ? "The connection closes and permits the upgrade." : "The open connection blocks the upgrade requested by tab 2.",
        })
      },
    },
  ]
  return { actors, observations }
}
