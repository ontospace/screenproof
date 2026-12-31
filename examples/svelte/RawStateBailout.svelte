<script lang="ts">
  interface CartItem {
    id: string
    label: string
  }

  let items = $state.raw<CartItem[]>([{ id: "1", label: "Notebook" }])
  let syncCount = $state(0)
  let activeFilter = $state("all")

  // BUG 1: In-place mutation of $state.raw without reassigning a fresh array reference silently bails out.
  function addItem(label: string) {
    items.push({ id: String(items.length + 1), label })
  }

  // BUG 2: $derived.by mutates $state during evaluation (throws state_unsafe_mutation at runtime).
  const summary = $derived.by(() => {
    syncCount += 1
    return `${items.length} item(s) — sync #${syncCount}`
  })

  // BUG 3: Reading reactive state after await inside $effect loses Svelte 5 dependency tracking.
  $effect(() => {
    const query = activeFilter
    ;(async () => {
      const res = await fetch(`/api/catalog?filter=${encodeURIComponent(query)}`)
      const data = await res.json()
      if (data.ok) {
        console.log("loaded after await:", items.length)
      }
    })()
  })
</script>

<section>
  <p>{summary}</p>
  <button onclick={() => addItem("Pen")}>Add item</button>
  <button onclick={() => (activeFilter = "featured")}>Featured</button>
</section>
