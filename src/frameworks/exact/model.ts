import type { ExactParameter, ExactTerm } from "./terms"

export type ExactCmdKind = "none" | "SendRequest" | "LogError" | "custom"

export interface ExactTransitionInput {
  readonly id: string
  readonly from: string
  readonly to: string
  readonly event: string
  readonly emitsCmd?: boolean
  readonly cmdKind?: ExactCmdKind
  readonly guard?: string
  readonly guardMatchesPending?: boolean
  readonly authorized?: boolean
  readonly hasAuthGuard?: boolean
  readonly mutatesPeer?: boolean
  readonly fromExtracted?: boolean
  readonly unextractable?: string
  /** An explicit request-response protocol edge and its compared fields. */
  readonly response?: { readonly request: ExactTerm; readonly pending: ExactTerm }
  /** Exact action name from an Exact contract or known command constructor. */
  readonly action?: string
  /** Source-lowered path condition, including prior exits and binding writes. */
  readonly conditions?: ExactTerm
  readonly parameters?: readonly ExactParameter[]
  readonly authorization?: ExactTerm
  /** Request constructor argument and original/returned pending slot, from the same reducer exit. */
  readonly request?: { readonly requested: ExactTerm; readonly previous: ExactTerm; readonly next: ExactTerm }
  readonly outputFields?: readonly { readonly value: ExactTerm; readonly domain: ExactParameter; readonly name: string }[]
  readonly changed?: boolean
  readonly location?: string
}

export interface ExactMachineKernelInput {
  readonly name: string
  readonly states: readonly string[]
  readonly initial: string
  readonly errorStates?: readonly string[]
  readonly terminalStates?: readonly string[]
  readonly transitions: readonly ExactTransitionInput[]
  readonly bypassesStaleGuard?: boolean
  readonly emitsUnauthorizedCmd?: boolean
  readonly mutatesPeerState?: boolean
  readonly extractionIssues?: readonly string[]
  readonly file?: string
  /** TS reducers are already single-dispatch. Contract transitions are a relation. */
  readonly semantics?: "reducer" | "contract"
}
