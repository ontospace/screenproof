import { useState } from "react"

/** Demonstrates a batched React state lost update caught by `react/lost-updates`. */
export const CartButton = () => {
  const [count, setCount] = useState(0)

  const addTwo = (): void => {
    setCount(count + 1)
    setCount(count + 1)
  }

  return (
    <button type="button" onClick={addTwo}>
      Cart items: {count}
    </button>
  )
}
