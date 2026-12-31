# Angular Signals and RxJS Reference

Screenproof checks files importing `@angular/core` against `specs/frameworks/angular/SignalsRxKernel.dfy`.

## Rules (`angular/*`)

| Rule ID                                   | Default   | What it catches                                                                     |
| ----------------------------------------- | --------- | ----------------------------------------------------------------------------------- |
| `angular/subscription-lifecycle-leak`     | `error`   | RxJS `subscribe()` without `takeUntilDestroyed`, `DestroyRef`, or `ngOnDestroy`     |
| `angular/computed-impure-write`           | `error`   | Signal mutated inside `computed()` (`NG0600`)                                       |
| `angular/effect-signal-cycle`             | `error`   | `effect()` forms an unguarded signal read/write cycle                               |
| `angular/onpush-inplace-mutation-bailout` | `warning` | In-place mutation of inputs or signal values under `ChangeDetectionStrategy.OnPush` |
| `angular/unbounded-mergemap-state-race`   | `warning` | `mergeMap` writes shared component state with stale-overwrite race                  |

## Common fixes

- Pipe subscriptions through `takeUntilDestroyed()` or `takeUntil(destroy$)`, register teardown via `DestroyRef.onDestroy`, or unsubscribe in `ngOnDestroy()`.
- Keep `computed()` pure; move writes to event handlers or guarded `effect()` blocks.
- Break `effect()` cycles with `untracked()` or a converging guard condition.
- Replace in-place mutations (`arr.push(...)`, property assignment) under `OnPush` with fresh references (`signal.update((xs) => [...xs, item])`).
- Use `switchMap` (cancel prior request) or `exhaustMap` (ignore overlapping triggers) instead of `mergeMap` when writing shared state.

## Agent checklist

1. Run `screenproof check src/ --rule 'angular/*'` when editing components, services, or RxJS pipelines.
2. Confirm every manual `.subscribe()` has explicit destroy teardown.
3. Keep `specs/frameworks/angular/SignalsRxKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework angular`.
4. Note any custom RxJS teardown operators or zone-less schedulers in `trustBoundary`.
