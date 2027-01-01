// Shared public types for the Next.js source obligations.
import type { DataflowFile } from "../../verify/ts-dataflow"
import type { AuthFlowEvidence } from "../server-flow/auth-flow"
import type { SourceCacheModel } from "./cache-flow"
import type { SignalFlow } from "./signal-flow"

export type NextjsRuleId = "nextjs/server-action-auth" | "nextjs/cache-tenant-isolation" | "nextjs/redirect-swallowed" | "nextjs/route-handler-auth"

export const NEXTJS_RULE_IDS: readonly NextjsRuleId[] = ["nextjs/server-action-auth", "nextjs/cache-tenant-isolation", "nextjs/redirect-swallowed", "nextjs/route-handler-auth"]

export type NextjsSignalKind = "RedirectSignal" | "NotFoundSignal" | "ForbiddenSignal" | "UnauthorizedSignal"
export type AuthVerdict = "safe" | "error" | "inconclusive"

export interface NextjsAuthOptions {
  readonly authFunctions?: readonly string[]
  readonly projectFiles?: readonly DataflowFile[]
}

export interface NextjsObligation {
  readonly ruleId: NextjsRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly authVerdict?: AuthVerdict
  readonly unknownAuthSources?: readonly string[]
  readonly authFlow?: AuthFlowEvidence
  readonly message: string
  readonly counterexample?: string
  readonly signalKind?: NextjsSignalKind
  readonly targetLine?: number
  readonly signalFlow?: SignalFlow
  readonly incompleteReason?: string
  readonly cacheModel?: SourceCacheModel
}
