import React, { useState } from "react"

interface QueryClientLike {
  readonly cancelQueries: (opts: { readonly queryKey: readonly unknown[] }) => Promise<void>
  readonly getQueryData: (key: readonly unknown[]) => readonly string[] | undefined
  readonly setQueryData: (key: readonly unknown[], updater: unknown) => void
}

declare const useMutation: (opts: Record<string, unknown>) => unknown
declare const queryClient: QueryClientLike
declare const saveCartItem: (item: string) => Promise<void>

/**
 * Expo / React Native optimistic cache linearizability bug:
 * Two concurrent cart edits share a wholesale `ctx.prev` snapshot rollback.
 * If edit #1 fails after edit #2 commits, rolling back to `ctx.prev` silently erases edit #2.
 */
export const OfflineCartSync = () => {
  const [status] = useState("idle")
  useMutation({
    mutationFn: saveCartItem,
    onMutate: async (item: string) => {
      await queryClient.cancelQueries({ queryKey: ["cart"] })
      const prev = queryClient.getQueryData(["cart"])
      queryClient.setQueryData(["cart"], (old: readonly string[] = []) => [...old, item])
      return { prev }
    },
    onError: (_err: unknown, _item: string, ctx: { readonly prev?: readonly string[] } | undefined) => {
      if (ctx?.prev) queryClient.setQueryData(["cart"], ctx.prev)
    },
  })
  return <div>{status}</div>
}
