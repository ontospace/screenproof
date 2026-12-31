import { createEffect, createMemo, createSignal, onCleanup } from "solid-js"

export const AsyncSearchPanel = () => {
  const [query, setQuery] = createSignal("")
  const [results, setResults] = createSignal<string[]>([])
  const [evalCount, setEvalCount] = createSignal(0)

  // BUG 1: Calling a signal setter inside createMemo violates glitch-free memo purity.
  const resultSummary = createMemo(() => {
    setEvalCount((n) => n + 1)
    return `${results().length} results`
  })

  // BUG 2: Reading signals and registering onCleanup after await runs with a null SolidJS Owner.
  createEffect(async () => {
    const res = await fetch("/api/search?mode=live")
    const data: string[] = await res.json()
    const current = query()
    console.log("stale search for", current, data.length)
    onCleanup(() => console.log("cleanup registered after await never runs"))
  })

  // BUG 3: Starting an interval inside createEffect without onCleanup leaks timers on re-run/unmount.
  createEffect(() => {
    const timer = setInterval(() => {
      setResults((prev) => [...prev])
    }, 5000)
    console.log("started polling timer", timer)
  })

  return (
    <section>
      <input value={query()} onInput={(e) => setQuery(e.currentTarget.value)} />
      <p>
        {resultSummary()} (evals: {evalCount()})
      </p>
    </section>
  )
}
