import { useReducer } from "react"

interface TodoState {
  readonly items: string[]
}

type TodoAction = { readonly type: "add"; readonly title: string }

/**
 * React `useReducer` Object.is bailout bug:
 * Mutating `state.items` in place and returning the same `state` reference
 * makes `Object.is(prevState, nextState) === true`, so React silently skips re-rendering.
 */
const todoReducer = (state: TodoState, action: TodoAction): TodoState => {
  if (action.type === "add") {
    state.items.push(action.title)
    return state
  }
  return state
}

export const TodoBoard = () => {
  const [state, dispatch] = useReducer(todoReducer, { items: [] })
  return (
    <button type="button" onClick={() => dispatch({ type: "add", title: "Ship" })}>
      {state.items.length}
    </button>
  )
}
