import { useEffect, useState } from "react"

/**
 * Non-terminating effect cycle: updating a state value that sits in the same
 * dependency array passes typechecking and eslint-plugin-react-hooks, then loops at runtime.
 */
export const EffectLoop = ({ initial = 0 }: { readonly initial?: number }) => {
  const [count, setCount] = useState(initial)

  useEffect(() => {
    setCount(count + 1)
  }, [count])

  return <output>Rendered {count} times</output>
}
