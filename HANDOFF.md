# Screenproof 2.3.0 release handoff

The release is in progress. A package version in the source tree does not confirm publication. Check the registry and the release workflows before publishing or migrating consumers.

## Checkpoint on 2027-01-02 at 02:03 UTC

- Screenproof main includes the native parser merge (#14), import isolation (`e20b582`) and grouped unresolved branch reports (`bbfeece`). The import test now keeps a missing dependency unresolved when a different file has a valid import.
- The React model distinguishes a detached setter from an older request that overwrites a mounted hook (`9c61533`). Work continues on replaying requests with concrete inputs, including guarded controls.
- Bayleaf main includes per-module arithmetic settings (`c8dd166`). Default settings, cast diagnostics, proof controls, parser integration and cancellation still need a final check together.
- Other active work covers heap and loop proofs, replay of branch conditions, and handling of native solver timeouts.

## Order of work

1. Finish the Bayleaf work. Compare exact output with the pinned Dafny version. Document any reproducible upstream defect in Bayleaf's `KNOWN_BUGS` before making an exception. Use focused tests and remote CI. Verify the published CLI, native addon and wrapper before updating Screenproof.
2. Complete each outstanding proof and rule audit. Record the lowered obligation, backend, limits and proof result. Check actual failures and safe controls at the expected subject. Keep missing results and incomplete checks separate from successful proofs.
3. Replay the application, tooling and framework samples against the candidate. Check for lost detections, duplicate findings, incorrect bounds, timeouts and changes caused by the parser merge. Check the plugin API, autofixes and documentation against the package.
4. Run the full Screenproof checks after focused tests pass. Inspect the package and verify the release on npm. Only then switch consumers to the published dependency, verify their contracts and report confirmed application bugs by project.

## Resuming

Read `AGENTS.md` and check `git status --short --branch`, the index, recent commits and remote heads first. Multiple people can be working in these checkouts. Preserve edits that belong to other contributors. The release checkout keeps private notes and test log locations in `$(git rev-parse --git-dir)/HANDOFF.md`.
