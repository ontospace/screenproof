import { Effect, Option, Schedule, Schema, Stream } from "effect"
import { Query } from "effect/ui"

let serial = 0

// An omitted filter and null select the same cache slot. The same item also
// receives a different key each time a page is loaded.
export class ActivityFeed extends Query.InfiniteService<ActivityFeed>()("activity-feed", {
  args: { filter: Schema.Struct({ page: Schema.optional(Schema.NullOr(Schema.Number)) }) },
  page: Schema.Array(Schema.String),
  items: (rows) => rows,
  key: () => String(++serial),
  cursor: Schema.Number,
  next: (rows) => (rows.length === 0 ? Option.none() : Option.some(rows.length)),
  staleTime: 0,
}) {}

class Disconnected extends Schema.TaggedError<Disconnected>()("Disconnected", {}) {}
class Revoked extends Schema.TaggedError<Revoked>()("Revoked", {}) {}
declare const browserTransport: () => ReadableStream<string>

// A disconnect never marks the query as reconnecting. Even a revoked
// subscription retries, although revocation must be terminal.
export class NotificationStream extends Query.StreamService<NotificationStream>()("notifications", {
  success: Schema.String,
  error: Schema.Union([Disconnected, Revoked]),
}) {
  static layer = this.toLayer(() =>
    Stream.fromReadableStream({ evaluate: browserTransport, onError: (err) => (err instanceof Revoked ? err : new Disconnected()) }).pipe(
      Stream.tapErrorTag("Disconnected", () => Effect.void),
      Stream.retry(Schedule.spaced("1 seconds"))
    )
  )
}

// The finalizer removes a different callback, so the listener stays active.
const onMessage = () => {}
const other = () => {}
export const liveEvents = (target: EventTarget) =>
  Stream.callback(() =>
    Effect.acquireRelease(
      Effect.sync(() => target.addEventListener("message", onMessage)),
      () => Effect.sync(() => target.removeEventListener("message", other))
    )
  ).pipe(Stream.runDrain)
