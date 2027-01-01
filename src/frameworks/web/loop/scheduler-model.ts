import type { Realm, Run } from "../storage/values"
import type { Site, TaskSource } from "./model"

export type Start = () => Run<void> | void

export interface CauseNode {
  readonly registrar: number
  readonly settler: number
  readonly label: string
  readonly site?: Site
  readonly task?: string
}

export type ChoiceKind = "schedule" | "input" | "clock"
export interface Selection {
  readonly index: number
  readonly kind: ChoiceKind
  readonly key: string
}

export class LoopChoice extends Error {
  constructor(
    readonly kind: ChoiceKind,
    readonly key: string,
    readonly count: number
  ) {
    super("A legal browser transition remains unexplored.")
  }
}

export interface TimerJob {
  readonly id: number
  readonly start: number
  readonly nesting: number
  readonly requested: number
  readonly minimum: number
}

export interface Job {
  readonly key: string
  readonly realm: Realm
  readonly label: string
  readonly source: TaskSource
  readonly queue: string
  readonly parents: readonly [number, number]
  readonly site?: Site
  readonly run: Start
  readonly timer?: TimerJob
  readonly parallel?: boolean
  readonly enabled?: () => boolean
  readonly signature?: () => readonly unknown[]
}

export interface JobOptions {
  readonly site?: Site
  readonly queue?: string
  readonly parallel?: boolean
  readonly enabled?: () => boolean
  readonly signature?: () => readonly unknown[]
  readonly timer?: TimerJob
  readonly parents?: readonly [number, number]
}

export interface PromiseRecord {
  readonly id: number
  readonly site?: Site
  settleCause: number
  handled: number
  rejected: number
  checkpoint: number
  dispatched: number
  notificationQueued: boolean
}

export interface Transition {
  readonly step: number
  readonly operation: string
  readonly task?: string
  readonly source?: TaskSource
  readonly cause?: number
  readonly time?: number
  readonly site?: Site
  readonly detail?: Readonly<Record<string, unknown>>
}

export interface Checkpoint {
  readonly sites: readonly Site[]
  readonly jobs: readonly TaskSource[]
  readonly queued: number
  readonly cycle?: { readonly before: string; readonly after: string; readonly first: number; readonly last: number }
}
