# Framework kernels

Screenproof ships machine-checked Bayleaf Dafny contract kernels under `specs/frameworks/` alongside modular framework plugins under `src/frameworks/`. Each kernel models the core invariants of a supported UI framework and is tracked in [versions.json](../specs/frameworks/versions.json).

## Framework plugins

Each framework lives in one folder under `src/frameworks/<name>/` and registers a `FrameworkPlugin` in `src/frameworks/index.ts` (declaring its `kernels`, `rules`, fast `cue`, and `verify` entrypoint). Adding a new framework requires creating one plugin folder and adding one entry to `BUILTIN_FRAMEWORK_PLUGINS`—`kernel-compose.ts`, `catalog-extra.ts`, `deep-audit.ts`, and `auto-extract-audit.ts` discover plugins dynamically.

## Frameworks and modules

| Framework | Packages               | Verified target   | Peer range              | Spec directory            | Modules                                                                                                         |
| --------- | ---------------------- | ----------------- | ----------------------- | ------------------------- | --------------------------------------------------------------------------------------------------------------- |
| `react`   | `react`, `react-dom`   | `19.x`            | `react >=18.0.0`        | `specs/frameworks/react`  | `UpdateQueue.dfy`, `RenderCommit.dfy`, `ExternalStore.dfy`, `TransitionsSuspense.dfy`, `ReconcileHydration.dfy` |
| `expo`    | `expo`, `react-native` | `52.x` / `0.76.x` | `react-native >=0.74.0` | `specs/frameworks/expo`   | `NavigationLifecycle.dfy`, `OfflineSync.dfy`                                                                    |
| `effect`  | `effect`               | `3.x`             | `effect >=3.0.0`        | `specs/frameworks/effect` | `CommandConcurrency.dfy`, `StreamAndQuery.dfy`                                                                  |
| `exact`   | `@ontoapp/exact`       | `latest`          | none                    | `specs/frameworks/exact`  | `UiMachineKernel.dfy`                                                                                           |

See [React](./react.md), [Expo and React Native](./expo.md), [Effect UI](./effect-ui.md), and [Exact contracts](./exact.md) for the runtime adapters and static checks for each framework.

## Design properties

- **In-repo contract specs.** Kernels live next to the TypeScript analyzers and test suites rather than in a separate modeling repository, so spec updates and code changes ship in the same pull request.
- **Vacuity checks on every run.** Before calling the prover, [verify-framework-specs.ts](../scripts/verify-framework-specs.ts) runs `checkDafnyVacuity` to reject specs with zero obligations, `assume`, `{:axiom}`, bodyless declarations, `requires false`, `assert false`, or trivially true postconditions.
- **Automated drift detection.** Instead of manually re-checking models when a framework releases a major or minor update, weekly CI verifies the manifest specs and executes the framework contract test suite together.
- **Bounded runtime complements.** TypeScript verifiers in `src/react/conformance.ts` check concrete stores, reducers, and transition schedules against the same invariants without requiring users to write temporal formulas.

## Run locally

Verify all frameworks defined in `specs/frameworks/versions.json`:

```sh
bun scripts/verify-framework-specs.ts
```

Common flags:

```sh
# Check a single framework (react, expo, effect, or exact)
bun scripts/verify-framework-specs.ts --framework react

# Emit machine-readable JSON for CI or agent tooling
bun scripts/verify-framework-specs.ts --json

# Fail if native bayleaf is not installed
bun scripts/verify-framework-specs.ts --strict
```

### Status values and exit codes

Each module reports one of five statuses:

| Status               | Meaning                                                               | Exit code                 |
| -------------------- | --------------------------------------------------------------------- | ------------------------- |
| `verified`           | Passed `checkDafnyVacuity` and native `bayleaf verify`.               | `0`                       |
| `skipped-no-bayleaf` | Passed `checkDafnyVacuity`; native `bayleaf` binary is not installed. | `0` (`1` with `--strict`) |
| `vacuous`            | Failed `checkDafnyVacuity` (missing or trivial proof obligations).    | `1`                       |
| `failed`             | Native `bayleaf verify` returned a counterexample, timeout, or error. | `1`                       |
| `missing`            | A module listed in `versions.json` is absent from its spec directory. | `1`                       |

Set `BAYLEAF_PATH` if the native `bayleaf` binary is outside `PATH`.

## Weekly conformance CI

The workflow at [framework-conformance.yml](../.github/workflows/framework-conformance.yml) runs on:

- A weekly schedule (`0 9 * * 1`, Mondays at 09:00 UTC).
- Manual `workflow_dispatch` runs with optional `framework` and `target_version` inputs.
- Pull requests touching `specs/frameworks/**`, `scripts/verify-framework-specs.ts`, or `src/react/conformance.ts`.

On pull requests, failing spec verification or conformance tests fail the check directly. On scheduled and manual dispatch runs, both steps continue on error so the workflow can open or update a single GitHub issue labeled `framework-drift` containing the trigger metadata, failing kernel contracts, and truncated test output. The workflow never commits directly to `main` and uses no custom secrets.

See [CI and release](./ci-and-release.md) for the repository's main CI and publish workflows.
