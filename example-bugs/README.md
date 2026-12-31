# Example Bugs

Curated TypeScript and TSX bugs that compile cleanly and pass standard linters (including `react-hooks/exhaustive-deps`). Screenproof catches them using Bayleaf proofs, inter-component cycle analysis, bounded model checking, symbolic CSS solving, automata synthesis, and data-flow verification.

## Run Screenproof

```sh
bunx screenproof check example-bugs/
```

## What Each Example Demonstrates

| File                                     | Framework  | Why linters miss it                                                          | Check                                                        | Counterexample / finding                                                                              |
| ---------------------------------------- | ---------- | ---------------------------------------------------------------------------- | ------------------------------------------------------------ | ----------------------------------------------------------------------------------------------------- |
| `react/SearchPage.tsx` + `FilterBar.tsx` | React      | Both files satisfy `exhaustive-deps` individually; loop spans two components | `deep/react/react-tree-ping-pong-divergence`                 | `setFilters({ ...next })` allocates a fresh object every commit, re-firing `FilterBar`'s effect       |
| `react/ConcurrentFeed.tsx`               | React 19   | Valid `useOptimistic` reducer; bug only appears under concurrent shifts      | `deep/react/concurrent-optimistic-rollback-clobber`          | `deleteAt(0) before replaceAt(1) shifts target index 1 -> 0`                                          |
| `react/SyncStoreTear.tsx`                | React 19   | Valid `useSyncExternalStore` call; fresh array breaks `Object.is` equality   | `deep/react/react-sync-store-unstable-snapshot`              | `getSnapshot` returns a newly allocated array on every call, causing an infinite render loop          |
| `react/TransitionScopeLoss.tsx`          | React 19   | Async `startTransition` loses transition scope across `await`                | `deep/react/react-transition-post-await-scope-loss`          | `setSaved(true)` runs after `await` outside a nested `startTransition`                                |
| `react/ReducerBailout.tsx`               | React      | Valid TypeScript reducer mutates `state.items` and returns same reference    | `deep/react/react-reducer-inplace-mutation-bailout`          | `Object.is(prev, next)` is `true`, so React silently skips the re-render                              |
| `expo/AccountSheet.tsx`                  | Expo       | Prop-seeded `useState` is hidden two components below the identity prop      | `deep/react/identity-leak-missing-key`                       | Reused fiber keeps `"alice"` draft after `selectedUserId` changes to `"bob"`                          |
| `expo/OfflineCartSync.tsx`               | Expo       | Standard TanStack Query optimistic update pattern with `ctx.prev`            | `deep/concurrency/optimistic-wholesale-rollback`             | `M1 onMutate -> M2 commit -> M1 500 rollback erases M2`                                               |
| `effect/InfiniteFeed.ts`                 | Effect UI  | Valid `InfiniteService` / `StreamService` API calls with missing guards      | `screenproof/effect-infinite-*`, `effect-stream-*`           | Stale page from an earlier filter displayed after filter change; revocation is not terminal           |
| `effect/PaymentRuntime.ts`               | Effect UI  | Valid Effect code; drops `Layer` wiring and in-flight cancellation           | `effect/missing-layer-dependency`, `effect-command-switch-*` | Older in-flight request can finish after a newer request and overwrite latest state                   |
| `exact/TabSelection.ts`                  | Exact      | Clean pure reducer; bug needs `open -> selectNext -> close` sequence         | `prove/refuted` (Bayleaf)                                    | `Start { count: 1, selected: 0 } -> open -> selectNext -> close -> { count: 1, selected: 1 }`         |
| `exact/EscrowLedger.ts`                  | Exact      | Every arm checks non-negative amounts; breaks `available+reserved+spent`     | `prove/refuted` (Bayleaf)                                    | `Start { available: 100, reserved: 0, ... } -> reserve(1) -> release(5) -> reserved: -4`              |
| `typescript/OriginBridge.ts`             | TypeScript | `event.origin.includes("app.example.com")` looks like a valid origin check   | `core/postmessage-sandbox`                                   | `Spoofable origin: https://app.example.com.attacker.test`                                             |
| `typescript/AuthCallback.ts`             | TypeScript | Checks `if (!code \|\| !state)` without binding `state` to session/issuer    | `deep/security/auth/login-csrf`, `auth/idp-mixup`            | Attacker binds victim session via Login CSRF / RFC 9207 IdP mix-up                                    |
| `typescript/WorkspaceSwitchLeak.ts`      | TypeScript | Calls `localStorage.removeItem("token")` on workspace switch                 | `deep/security/tenant-purge/*`                               | Leaves `tenantDocs` module cache uncleared and allows stale async fetch to overwrite the next session |
| `typescript/ResponsiveHeader.tsx`        | TypeScript | Dropdown uses `z-50` above header's `z-10`                                   | `deep/systems/css-stacking-context-occlusion`                | `will-change-transform` ancestor traps dropdown under sticky header (`vw=320, vh=480, fontScale=1`)   |
| `typescript/MediaPreviewLeak.ts`         | TypeScript | Calls `URL.revokeObjectURL(url)` on the happy path                           | `deep/systems/resource-leak-early-return`                    | Early return at line 10 skips `URL.revokeObjectURL(url)`                                              |
