import { useState } from "react"

/**
 * Batched lost update: both calls close over the same rendered snapshot of `count`,
 * so clicking "Add 2" increments by only 1 in React 18+ automatic batching.
 */
export const LostUpdate = () => {
  const [count, setCount] = useState(0)

  const addTwo = (): void => {
    setCount(count + 1)
    setCount(count + 1)
  }

  return (
    <button type="button" onClick={addTwo}>
      Items: {count}
    </button>
  )
}
