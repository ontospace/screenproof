import { createSignal } from "solid-js"

interface BadgeProps {
  label: string
  count: number
}

// BUG: Destructuring `props` evaluates getters once at mount and stops tracking parent updates.
export const BrokenBadge = ({ label, count }: BadgeProps) => {
  return (
    <div>
      <span>{label}</span>
      <strong>{count}</strong>
    </div>
  )
}

// BUG: Calling the signal getter `total()` at the top level snapshots the initial value once.
export const BrokenCounter = () => {
  const [total, setTotal] = createSignal(0)
  const snapshot = total()
  return <button onClick={() => setTotal((n) => n + 1)}>{snapshot}</button>
}
