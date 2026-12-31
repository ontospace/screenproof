<script lang="ts">
  let count = $state(0)
  const doubled = $derived(count * 2)

  $effect(() => {
    console.log("doubled changed:", doubled)
    count += 1
  })
</script>

<button onclick={() => (count += 1)}>Count: {count} ({doubled})</button>
