import { useSyncExternalStore } from "react"

interface UserRecord {
  readonly id: string
  readonly name: string
}

let users: readonly UserRecord[] = [{ id: "1", name: "Ada" }]
const listeners = new Set<() => void>()

const subscribe = (listener: () => void): (() => void) => {
  listeners.add(listener)
  return () => {
    listeners.delete(listener)
  }
}

export const renameFirstUser = (name: string): void => {
  users = [{ id: "1", name }]
  for (const listener of listeners) listener()
}

/**
 * React 19 `useSyncExternalStore` snapshot loop:
 * Returning a fresh array/object from `getSnapshot` breaks `Object.is` equality
 * on every call and forces React into an infinite re-render loop.
 */
export const UserNamesList = () => {
  const names = useSyncExternalStore(
    subscribe,
    () => users.map((u) => u.name),
    () => users.map((u) => u.name)
  )
  return <div>{names.join(", ")}</div>
}
