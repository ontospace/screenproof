# Screenproof 2.3.0 release handoff

The release is in progress. A package version in the source tree does not confirm publication. Check the registry and the release workflows before publishing or migrating consumers.

## Checkpoint on 2027-01-02 at 02:14 UTC

- Screenproof main includes the native parser merge (#14), import isolation (`e20b582`) and grouped unresolved branch reports (`bbfeece`). The import test now keeps a missing dependency unresolved when a different file has a valid import.
- The React model distinguishes a detached setter from an older request that overwrites a mounted hook (`9c61533`). Keyed service responses now replay both completions after a parent update or an enabled event (`2a18717`). The service behavior is an explicit assumption. Concrete replays reached stale writes in three application components. The automatic search still needs verification.
- Loop snapshots and checked refutations landed in `5aa7c97`, native cancellation in `efae414`, and import checks against the bound compiler graph in `3275a60`.
- Bayleaf main includes per-module arithmetic settings (`c8dd166`). The current candidate rejected 54 incorrect arithmetic claims under each of three settings. A separate set of 54 expected successes yielded 37 proofs, 12 errors and 5 timeouts. Investigate these before publication.
- Other active work covers heap and loop proofs, replay of branch conditions, and handling of native solver timeouts.

## Order of work

1. Finish the Bayleaf work. Compare exact output with the pinned Dafny version. Document any reproducible upstream defect in Bayleaf's `KNOWN_BUGS` before making an exception. Use focused tests and remote CI. Verify the published CLI, native addon and wrapper before updating Screenproof.
2. Complete each outstanding proof and rule audit. Record the lowered obligation, backend, limits and proof result. Check actual failures and safe controls at the expected subject. Keep missing results and incomplete checks separate from successful proofs.
3. Replay the application, tooling and framework samples against the candidate. Check for lost detections, duplicate findings, incorrect bounds, timeouts and changes caused by the parser merge. Check the plugin API, autofixes and documentation against the package.
4. Run the full Screenproof checks after focused tests pass. Inspect the package and verify the release on npm. Only then switch consumers to the published dependency, verify their contracts and report confirmed application bugs by project.

## Resuming

Read `AGENTS.md` and check `git status --short --branch`, the index, recent commits and remote heads first. Multiple people can be working in these checkouts. Preserve edits that belong to other contributors. The release checkout keeps private notes and test log locations in `$(git rev-parse --git-dir)/HANDOFF.md`.
