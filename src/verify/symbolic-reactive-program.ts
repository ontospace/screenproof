import type { TsExpression, TsNode } from "./ast-utils"
import type { ReactiveBindings } from "./symbolic-reactive-bindings"

export type Atom = number | boolean | string | null | undefined
export interface ReactiveObject {
  readonly identity: number
  readonly fields: ReadonlyMap<string, ReactiveValue>
  readonly array: boolean
}
export type ReactiveValue = Atom | ReactiveObject
export type Unary = "!" | "-" | "+" | "~" | "void" | "typeof"
export type Binary = "+" | "-" | "*" | "/" | "%" | "**" | "<" | "<=" | ">" | ">=" | "===" | "!==" | "==" | "!=" | "&&" | "||" | "??" | "&" | "|" | "^" | "<<" | ">>" | ">>>" | ","
export type LifecycleOperation =
  | "batch"
  | "rxjs"
  | "target"
  | "listen"
  | "unlisten"
  | "hook"
  | "register"
  | "token"
  | "defer"
  | "acquire"
  | "release"
  | "controller"
  | "abort"
  | "promise"
  | "fetch"
  | "response-text"
  | "external-await"
  | "either"
  | "array-map"
  | "array-reduce"
  | "prototype"
export type Term =
  | { readonly kind: "literal"; readonly value: Atom }
  | { readonly kind: "slot" | "signal" | "derive" | "shared"; readonly id: string }
  | { readonly kind: "unary"; readonly op: Unary; readonly value: Term }
  | { readonly kind: "binary"; readonly op: Binary; readonly left: Term; readonly right: Term }
  | { readonly kind: "choose"; readonly test: Term; readonly yes: Term; readonly no: Term }
  | { readonly kind: "assign"; readonly id: string; readonly signal: boolean; readonly shared?: boolean; readonly value: Term }
  | { readonly kind: "increment"; readonly id: string; readonly signal: boolean; readonly shared?: boolean; readonly delta: 1 | -1; readonly prefix: boolean }
  | { readonly kind: "invoke"; readonly target: Term; readonly args: readonly Term[] }
  | { readonly kind: "closure"; readonly fn: ReactiveFunction }
  | { readonly kind: "operation"; readonly operation: LifecycleOperation; readonly name: string; readonly args: readonly Term[] }
  | { readonly kind: "mutate"; readonly receiver: Term; readonly op: string; readonly args: readonly Term[] }
  | {
      readonly kind: "record"
      readonly fields: readonly { readonly key: string; readonly value: Term; readonly spread?: boolean; readonly hole?: boolean }[]
      readonly array: boolean
    }
  | { readonly kind: "property"; readonly optional?: boolean; readonly object: Term; readonly key: Term }
  | { readonly kind: "await" | "untrack"; readonly value: Term }
  | { readonly kind: "call"; readonly fn: ReactiveFunction; readonly args: readonly Term[] }
  | {
      readonly kind: "intrinsic"
      readonly name:
        | "Object.is"
        | "Object.getPrototypeOf"
        | "Array.isArray"
        | "Number.isNaN"
        | "Number.isFinite"
        | "Math.abs"
        | "Math.round"
        | "Math.min"
        | "Math.max"
        | "Boolean"
        | "Number"
        | "String"
        | "encodeURIComponent"
      readonly args: readonly Term[]
    }
  | { readonly kind: "opaque"; readonly reason: string; readonly args?: readonly Term[]; readonly isCall?: boolean }

export type ReactiveStatement =
  | { readonly kind: "break" }
  | { readonly kind: "expr"; readonly value: Term }
  | { readonly kind: "return" | "throw"; readonly value: Term }
  | { readonly kind: "local"; readonly id: string; readonly value: Term }
  | { readonly kind: "loop"; readonly test: Term; readonly body: readonly ReactiveStatement[]; readonly after: readonly ReactiveStatement[] }
  | {
      readonly kind: "try"
      readonly body: readonly ReactiveStatement[]
      readonly catchId?: string
      readonly catchBody?: readonly ReactiveStatement[]
      readonly finallyBody?: readonly ReactiveStatement[]
    }
  | { readonly kind: "if"; readonly test: Term; readonly yes: readonly ReactiveStatement[]; readonly no: readonly ReactiveStatement[] }

export interface ReactiveFunction {
  readonly params: readonly string[]
  readonly paramTypes?: readonly ("number" | "boolean" | "observable" | "destroy-ref" | "event-target" | "unknown")[]
  readonly async?: boolean
  readonly body: readonly ReactiveStatement[]
}

export interface ReactiveCell {
  readonly id: string
  readonly subject: string
  readonly initial: Term
  readonly mode: "object-is" | "strict" | "always"
  readonly stringInputs?: boolean
  readonly referenceRule?: "svelte-raw" | "angular-input" | "angular-signal"
}

export interface ReactiveCallback {
  readonly node: import("../lang/ts").CallExpression
  readonly fn: ReactiveFunction
  readonly kind: "watch" | "effect" | "derived"
  readonly nodeName: string
  readonly scope: TsNode
  readonly source?: ReactiveFunction
  readonly immediate?: boolean
  readonly arraySource?: boolean
  readonly selfTriggers: boolean
}

export interface ReactiveProgram {
  readonly bindings: ReactiveBindings
  readonly cells: ReadonlyMap<string, ReactiveCell>
  readonly derivedNames: ReadonlyMap<string, string>
  readonly derived: ReadonlyMap<string, ReactiveFunction>
  readonly callbacks: readonly ReactiveCallback[]
  readonly setters: ReadonlyMap<string, string>
  readonly outsideWrites: ReadonlySet<string>
  readonly shared: ReadonlyMap<string, Term>
  readonly external: ReadonlyMap<string, "boolean" | "number" | "string" | "unknown">
  readId(expr: TsExpression): Promise<string | undefined>
  writeId(expr: TsExpression): Promise<string | undefined>
  lower: ReturnType<typeof import("./symbolic-reactive-lower").makeReactiveLowerer>
}

export const atom = (value: Atom): Term => ({ kind: "literal", value })
export const opaque = (reason: string, args?: readonly Term[]): Term => ({ kind: "opaque", reason, ...(args !== undefined ? { args } : {}) })
