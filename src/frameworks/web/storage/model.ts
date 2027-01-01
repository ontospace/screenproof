import type { Node, SourceFile } from "../../../lang/ts"

export const RACE = "web/sab-data-race-tear"
export const WAIT = "web/atomics-wait-wakeup-hazard"
export const TRANSFER = "web/transferable-use-after-transfer"
export const IDB = "web/idb-tx-autocommit-deadlock"
export const LOCK = "web/weblocks-cycle-deadlock"
export const STORAGE = "web/storage-cross-tab-toctou"

export type StorageRule = typeof RACE | typeof WAIT | typeof TRANSFER | typeof IDB | typeof LOCK | typeof STORAGE

export interface Site {
  readonly file: string
  readonly line: number
  readonly column: number
}

const sourceDocuments = new WeakMap<SourceFile, string>()
export const inDocument = (source: SourceFile, path: string): void => {
  sourceDocuments.set(source, path)
}

export const siteOf = (node: Node): Site => {
  const source = node.getSourceFile()
  const start = source.getLineAndCharacterOfPosition(node.getStart(source))
  return { file: sourceDocuments.get(source) ?? (source.fileName.startsWith("/") ? source.fileName.slice(1) : source.fileName), line: start.line + 1, column: start.character + 1 }
}

export const locationOf = ({ file, line, column }: Site): string => `${file}:${line}:${column}`

export interface Projection {
  readonly rule: StorageRule
  readonly site: Site
  readonly property: string
  readonly violation: string
  readonly formula: string
  readonly witness: Readonly<Record<string, unknown>>
}

export interface Incomplete {
  readonly rule: StorageRule
  readonly site: Site
  readonly reason: string
}

export class Opaque extends Error {
  constructor(
    readonly node: Node,
    message: string,
    readonly rule?: StorageRule
  ) {
    super(message)
  }
}

export const seq = (values: readonly string[]): string => "[" + values.join(", ") + "]"
export const ints = (values: readonly number[]): string => seq(values.map(String))
export const set = (values: readonly number[]): string => "{" + values.join(", ") + "}"
