# CI and release

Screenproof uses GitHub Actions for CI (`.github/workflows/ci.yml`) and npm publishing via OIDC trusted publishing (`.github/workflows/publish.yml`).

## Run Screenproof in your CI

### CLI commands with `--strict` and `--baseline`

```sh
# Fail on errors, warnings under --strict, missing Chromium (exit 2), or solver caps (exit 3)
bunx screenproof check . --profile strict --strict --receipt receipt.md --json

# Adopt incrementally with a baseline file
bunx screenproof check . --baseline screenproof.baseline.json --strict

# Prove flat-export UI machines with a wall-clock cap
bunx screenproof prove src/machines --strict --max-duration 30000 --receipt prove-receipt.json

# Compare a statechart against main
bunx screenproof diff origin/main statechart.json --json
```

Use `--format github` for inline GitHub Actions annotations (`::error`, `::warning`, `::notice`). Run ESLint or Oxlint with `@ontoapp/screenproof/eslint` as a separate CI step.

### Upload SARIF to GitHub Code Scanning

```yaml
name: Screenproof

on: [push, pull_request]

permissions:
  contents: read
  security-events: write

jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: oven-sh/setup-bun@v2
      - run: bun install --frozen-lockfile
      - name: Run Screenproof
        run: bunx screenproof check src/ --profile strict --strict --format sarif > screenproof.sarif
      - uses: github/codeql-action/upload-sarif@v3
        if: always()
        with:
          sarif_file: screenproof.sarif
```

### Reusable action (`ontospace/screenproof@v1`)

If your repository consumes the composite action (`action.yml` in the `ontospace/screenproof` repository):

```yaml
- uses: ontospace/screenproof@v1
  with:
    path: src/
    profile: strict
    strict: "true"
    format: sarif
```

Check the `ontospace/screenproof` release tags to confirm `action.yml` is present in the tag you pin; otherwise invoke `bunx screenproof check` directly as shown above.

## Repository CI (`ci.yml`)

Every push to `main` and every pull request runs on `ubuntu-latest` and `macos-latest` with `permissions: { contents: read }`:

- Bun `1.4.4` (`oven-sh/setup-bun@v2`)
- Node `24` (`actions/setup-node@v4`)
- `z3` installed via `apt-get` on Linux and `brew` on macOS
- Optional native `bayleaf` detection (runs `verify` and `proof:mutation` when available; logs a notice and skips otherwise)

Steps run in CI:

1. `bun install --frozen-lockfile`
2. `bun run format:check`
3. `bun run lint`
4. `bun run typecheck`
5. `bun run loc:check`
6. `bun run check:ts-lemmascript`
7. `bun run proof:check`
8. `bun run verify` (when native `bayleaf` is available)
9. `bun run proof:mutation` (when native `bayleaf` is available)
10. `bun run check:docs`
11. `bun run build`
12. `bun run test`
13. `bun run pack:check`

Run these locally before opening a PR:

```sh
bun run check:full
bun run check:docs
bun run pack:check
```

## npm trusted publishing setup

`@ontoapp/screenproof` publishes through GitHub Actions OIDC trusted publishing with Node `24` (`npm >= 11.5.1`) and `--provenance`. No static `NPM_TOKEN` secret is used.

One-time setup on `npmjs.com`:

1. Open `https://www.npmjs.com/package/@ontoapp/screenproof/access`.
2. Under **Trusted Publisher**, select **GitHub Actions**.
3. Fill in:
   - **Organization or user:** `ontospace`
   - **Repository:** `screenproof`
   - **Workflow filename:** `publish.yml`
   - **Environment name:** leave blank unless `publish.yml` defines an `environment:` block
4. Save the configuration.

## Release workflow (`publish.yml`)

`.github/workflows/publish.yml` runs on `ubuntu-latest` with `permissions: { contents: read, id-token: write }`, Node `24`, and `registry-url: "https://registry.npmjs.org"`. Triggers:

- Tag push matching `v*` (for example `v1.2.0`)
- Published GitHub Release
- Manual `workflow_dispatch` with `dry_run` input (default `true`)

Steps:

1. Check out with `fetch-depth: 0` and confirm `npm >= 11.5.1`.
2. On tag push, check that `package.json` version matches the tag (`v1.2.0` matches `"1.2.0"`) and that `HEAD` is an ancestor of `origin/main`.
3. Run `bun install --frozen-lockfile`, `bun run build`, and `bun run pack:check`.
4. Pack the tarball into `dist-release/`, write `SHA256SUMS`, append checksums to the job summary, and upload the `release-tarball-checksums` artifact.
5. On `workflow_dispatch` with `dry_run: true`, run `npm publish <tarball> --dry-run --access public`.
6. Otherwise, run `npm publish <tarball> --provenance --access public`.

## Dry-run before tagging

```sh
bun run build
bun run pack:check
bun run check:docs
```

Or run the **Publish package** workflow manually with `dry_run: true`.

See [CLI reference](./cli-reference.md) and [Config and presets](./config-and-presets.md).
