# Vue 3 and Pinia Reference

Screenproof checks `.vue` single-file components and `.ts`/`.tsx` modules that import `vue`, `pinia`, or `@vue/*` against `specs/frameworks/vue/ReactivityKernel.dfy`.

## Rules (`vue/*`)

| Rule ID                                | Default | What it catches                                                                           |
| -------------------------------------- | ------- | ----------------------------------------------------------------------------------------- |
| `vue/reactive-destructure-loss`        | `error` | Destructuring `reactive()` or a Pinia store drops proxy tracking                          |
| `vue/watch-effect-async-tracking-loss` | `error` | Post-`await` reactive reads in `watchEffect`, or lifecycle hooks registered after `await` |
| `vue/watch-async-stale-race`           | `error` | Async `watch` or `watchEffect` writes reactive state after `await` without cancellation   |
| `vue/watch-cycle-divergence`           | `error` | Coupled watcher dependency cycle mutates tracked state without a converging guard         |
| `vue/computed-impure-write`            | `error` | `computed()` getter mutates reactive state during evaluation                              |

## Common fixes

- Wrap `reactive()` objects with `toRefs()` and Pinia stores with `storeToRefs()` before destructuring.
- Read every tracked dependency and register `onMounted` / `onCleanup` / `onWatcherCleanup` synchronously before the first `await`.
- Cancel superseded async watcher runs with `onCleanup()`, `onWatcherCleanup()`, or an `AbortSignal` guard before writing state.
- Replace cyclic `watch()` chains with `computed()` derivations, or guard cycle-closing writes with a converging condition.
- Move mutations out of `computed()` getters into event handlers or `watch()`.

## Agent checklist

1. Run `screenproof check src/ --rule 'vue/*'` when editing SFCs or Pinia stores.
2. Confirm `<script setup lang="ts">` line mappings point back to the `.vue` file.
3. Keep `specs/frameworks/vue/ReactivityKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework vue`.
4. Note any unmodeled dynamic template bindings or custom Pinia plugins in `trustBoundary`.
