import { Stream } from "effect"

interface QueryNamespace {
  readonly InfiniteService: (config: { readonly id: string; readonly fetchPage: (cursor: string) => Promise<readonly string[]> }) => unknown
  readonly StreamService: (config: { readonly id: string; readonly url: string }) => unknown
}

declare const Query: QueryNamespace

/**
 * Effect UI feed bugs:
 * 1. InfiniteService does not reset pages on key change or deduplicate overlapping pages,
 *    so a stale page from filter "a" can mix into filter "b".
 * 2. StreamService omits disconnect pause, reconnect, and terminal revocation transitions.
 * 3. Stream.async emits events without an AbortSignal, ensuring, or acquireRelease finalizer.
 */
export const activityFeed = Query.InfiniteService({
  id: "activity-feed",
  fetchPage: async (cursor) => [`item:${cursor}`],
})

export const notificationStream = Query.StreamService({
  id: "notifications",
  url: "/api/events",
})

export const liveEvents = Stream.async<string>((emit) => {
  emit.single("connected")
})
