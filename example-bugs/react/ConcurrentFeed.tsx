import React, { useOptimistic } from "react"

export interface FeedItem {
  readonly id: string
  readonly title: string
}

interface OptimisticEdit {
  readonly index: number
  readonly next: FeedItem
}

/**
 * React 19 concurrent `useOptimistic` rollback clobber:
 * Patching by array index does not commute when two optimistic updates overlap
 * or a concurrent insert/delete shifts positions before the server settles.
 */
export const ConcurrentFeed = ({ items }: { readonly items: readonly FeedItem[] }) => {
  const [optimisticItems, applyEdit] = useOptimistic(items, (state: readonly FeedItem[], action: OptimisticEdit) =>
    state.map((item, idx) => (idx === action.index ? action.next : item))
  )
  return (
    <ul>
      {optimisticItems.map((item) => (
        <li key={item.id}>
          <button type="button" onClick={() => applyEdit({ index: 0, next: { ...item, title: `${item.title} *` } })}>
            {item.title}
          </button>
        </li>
      ))}
    </ul>
  )
}
