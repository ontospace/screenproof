# Svelte 5 Runes Reference

Screenproof checks `.svelte`, `.svelte.ts`, and `.svelte.js` modules (and files using Svelte 5 runes) against `specs/frameworks/svelte/RunesKernel.dfy`.

## Rules (`svelte/*`)

| Rule ID                             | Default   | What it catches                                                            |
| ----------------------------------- | --------- | -------------------------------------------------------------------------- |
| `svelte/effect-state-cycle`         | `error`   | `$effect` reads and writes `$state` (directly or via `$derived`) in a loop |
| `svelte/derived-impure-write`       | `error`   | `$derived.by` mutates `$state` during evaluation                           |
| `svelte/effect-async-tracking-loss` | `error`   | `$effect` reads reactive state or registers teardown after `await`         |
| `svelte/state-raw-inplace-mutation` | `error`   | `$state.raw` value is mutated in place without assigning a new reference   |
| `svelte/effect-missing-cleanup`     | `warning` | `$effect` acquires a timer, listener, or subscription without a teardown   |

## Common fixes

- Break `$effect` loops by deriving with `$derived`, reading non-tracking snapshots inside `untrack(() => ...)`, or adding a converging guard.
- Keep `$derived.by` pure; move mutations into event handlers or `$effect`.
- Read reactive dependencies and return the cleanup function synchronously before the first `await` inside `$effect`.
- Reassign `$state.raw` with a fresh array or object reference instead of calling `.push()`, `.pop()`, or mutating fields in place.
- Always return a synchronous teardown function when creating intervals, timeouts, listeners, or subscriptions inside `$effect`.

## Agent checklist

1. Run `screenproof check src/ --rule 'svelte/*'` when editing `.svelte` or `.svelte.ts` files.
2. Verify `$state.raw` collections emit new references on every update.
3. Keep `specs/frameworks/svelte/RunesKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework svelte`.
4. Note any external store adapters or imperative DOM bridges in `trustBoundary`.
