import type { Node } from "../../../lang/ts"

export const HISTORY = "web/history-pushstate-trap"
export const NAVIGATION = "web/navigation-open-redirect-scheme"
export const BLOB = "web/blob-url-lifecycle-race"
export const FORM = "web/form-double-submit-bypass"
export type Rule = typeof HISTORY | typeof NAVIGATION | typeof BLOB | typeof FORM

export interface Site {
  readonly file: string
  readonly line: number
  readonly column: number
  readonly offset: number
}

export const location = ({ file, line, column }: Site): string => `${file}:${line}:${column}`

export interface Observation {
  readonly rule: Rule
  readonly site: Site
  readonly obligation: string
  readonly proposition: string
  readonly property: string
  readonly violation: string
  readonly model: Readonly<Record<string, unknown>>
  /** A symbolic complement needs a witness with concrete inputs at the same source site. */
  readonly symbolic?: boolean
}

export interface Issue {
  readonly rule: Rule
  readonly site: Site
  readonly reason: string
}

export class Boundary extends Error {
  constructor(
    message: string,
    readonly node?: Node
  ) {
    super(message)
  }
}

export class Branch extends Error {
  constructor(
    readonly count: number,
    readonly label: string
  ) {
    super(label)
  }
}

/** Re-execute the program with each feasible host decision and each input branch. */
export class Decisions {
  readonly trace: { label: string; choice: number }[] = []
  constructor(readonly path: readonly number[]) {}

  select(count: number, label: string): number {
    if (count === 1) return 0
    const option = this.path[this.trace.length]
    if (option === undefined) throw new Branch(count, label)
    this.trace.push({ label, choice: option })
    return option
  }
}

export const seq = (terms: readonly (string | number)[]): string => `[${terms.join(", ")}]`
export const set = (terms: readonly (string | number)[]): string => `{${terms.join(", ")}}`
export const term = (name: string, ...args: readonly (boolean | string | number)[]): string => `${name}(${args.join(", ")})`
