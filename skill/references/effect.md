# Effect 3.x and 4.2 (`effect/ui`) Reference

Use `@ontoapp/screenproof/effect` to audit Effect TEA machines and `effect/ui` components without requiring `effect` at runtime.

## Core APIs

- `verifyEffectMachine(spec)` — checks `Data.TaggedEnum` message exhaustiveness, `Command` error-channel handling, and full Harel statechart verification. Returns `diagnostics` and a `model-checker` `EngineReceipt` when clean.
- `verifyEffectUi(spec)` — verifies Effect UI streams, queries, retry schedules, layers, schemas, and concurrency specs.
- `fromEffectUiComponent(descriptor)` — converts an Effect 4.2 `effect/ui` component descriptor into a universal `UiFrameworkAdapter`.
- `createTestHostBridge(options)` — creates a deterministic headless `SurfaceDriver` with controllable clock, actions, text input, and reset.

## Agent checklist

1. List every `TaggedEnum` message variant in `messageVariants` and every handled case in `handledMessages`.
2. Include all `Command` error tags in `commandErrorTags` and confirm every tag has a recovery transition.
3. Mark true end states with `isTerminal: true` and recovery targets with `isRecoveryTarget: true`.
4. Use `createTestHostBridge` for deterministic replay before escalating to live browser checks.
5. Do not treat `model-checked` descriptor proofs as proofs of unmodeled network effects inside `Layer` implementations.
