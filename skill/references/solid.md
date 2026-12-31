# SolidJS Reference

Screenproof checks files importing `solid-js` against `specs/frameworks/solid/SignalsKernel.dfy`.

## Rules (`solid/*`)

| Rule ID                                   | Default   | What it catches                                                                |
| ----------------------------------------- | --------- | ------------------------------------------------------------------------------ |
| `solid/props-destructure-reactivity-loss` | `error`   | Destructuring `props` or calling signal getters once at component top level    |
| `solid/effect-signal-cycle`               | `error`   | `createEffect` forms an unguarded signal read/write cycle                      |
| `solid/memo-impure-write`                 | `error`   | `createMemo` calls a signal setter during derivation                           |
| `solid/async-owner-loss`                  | `error`   | Signal reads or `onCleanup` calls after `await` run with a null SolidJS Owner  |
| `solid/effect-missing-cleanup`            | `warning` | `createEffect` acquires a timer, listener, or subscription without `onCleanup` |

## Common fixes

- Keep `props` intact (`props.foo`) or use `splitProps` / `mergeProps`; call signal getters inside JSX, `createMemo`, or `createEffect`.
- Wrap non-tracking reads in `untrack()` or guard signal setters inside `createEffect` so updates converge.
- Keep `createMemo` pure; move state writes to event handlers or `createEffect`.
- Read signals and register `onCleanup()` synchronously before the first `await` in async effects or memos.
- Pair every timer, event listener, and subscription in `createEffect` with `onCleanup()`.

## Agent checklist

1. Run `screenproof check src/ --rule 'solid/*'` when editing Solid components or primitives.
2. Check that component bodies never snapshot signal values outside reactive scopes.
3. Keep `specs/frameworks/solid/SignalsKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework solid`.
4. State clearly if custom reactive wrappers hide signal getters from the AST extractor.
