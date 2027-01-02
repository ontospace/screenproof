import type { Node } from "../../../lang/ts"
import { EventTargetValue } from "./events"
import { Future, RecordValue, undef, type Realm, type Value } from "./values"
import type { Frame } from "./vm"

export type TxMode = "ReadonlyMode" | "ReadwriteMode" | "UpgradeMode"
export type TxPhase = "OpenTx" | "CommittingTx" | "FinishedTx" | "AbortedTx"

export interface StoreData {
  readonly id: number
  readonly name: string
  readonly keyPath?: string
  readonly autoIncrement: boolean
  nextKey: number
  records: Map<string, Value>
}

export class Database {
  version = 0
  readonly stores = new Map<string, StoreData>()
  readonly connections: Connection[] = []
  readonly opens: OpenOperation[] = []
  readonly transactions: Transaction[] = []

  constructor(
    readonly id: number,
    readonly name: string
  ) {}
}

export class Connection extends EventTargetValue {
  closing = false
  closed = false
  upgrade?: Transaction
  lastUpgrade?: Transaction

  constructor(
    readonly id: number,
    readonly database: Database,
    readonly realm: Realm,
    readonly wrapper: boolean
  ) {
    super("IDBDatabase")
  }
}

export class Transaction extends EventTargetValue {
  phase: TxPhase = "OpenTx"
  activeTurn: number
  started = false
  queuedCommit = false
  pending = 0
  readonly updates = new Map<StoreData, Map<string, Value>>()
  readonly keyCounters = new Map<StoreData, number>()
  readonly completion = new Future()
  readonly handles = new Map<string, ObjectStore>()

  constructor(
    readonly id: number,
    readonly connection: Connection,
    readonly scopes: readonly string[],
    readonly mode: TxMode,
    readonly node: Node,
    readonly frame: Frame,
    turn: number,
    readonly finishUpgrade?: (success: boolean) => void
  ) {
    super("IDBTransaction")
    this.activeTurn = turn
  }
}

export class ObjectStore extends RecordValue {
  constructor(
    readonly data: StoreData,
    readonly transaction: Transaction
  ) {
    super("IDBObjectStore")
  }
}

export class RequestValue extends EventTargetValue {
  readonly promise = new Future()
  done = false
  result: Value = undef
  error: Value = undef
  transaction?: Transaction

  constructor(readonly source?: ObjectStore) {
    super("IDBRequest")
  }
}

export interface OpenOperation {
  readonly id: number
  readonly database: Database
  readonly request: RequestValue
  readonly version: number | undefined
  readonly deleting: boolean
  readonly wrapper: boolean
  readonly node: Node
  readonly frame: Frame
  readonly options: Value
  notified: number
  previousVersion: number
  desiredVersion: number
  stage: "QueuedOpen" | "WaitingOpen" | "UpgradingOpen" | "FinishedOpen" | "FailedOpen"
}

export const finished = (tx: Transaction): boolean => tx.phase === "FinishedTx" || tx.phase === "AbortedTx"
