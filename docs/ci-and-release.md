# CI and release

This repository uses GitHub Actions for continuous integration (`.github/workflows/ci.yml`) and npm Trusted Publishing (`.github/workflows/publish.yml`).

## Continuous integration (`ci.yml`)

Every push to `main` and every pull request runs on a **Linux (`ubuntu-latest`) and macOS (`macos-latest`) matrix** with `permissions: { contents: read }`:

- Bun `1.4.4` (`oven-sh/setup-bun@v2`)
- Node `24` (`actions/setup-node@v4`)
- `z3` installed via `apt-get` on Linux and `brew` on macOS
- Optional native `bayleaf` detection (when `bayleaf` is present, shims `dafny` onto `PATH` and runs `verify` and `proof:mutation`; otherwise logs a skip notice)

Steps executed on each platform:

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

Run the local checks before opening a PR:

```sh
bun run check:full
bun run check:docs
bun run pack:check
```

## Trusted Publishing setup (`npmjs.com`)

`@ontoapp/screenproof` publishes to npm using **GitHub Actions OIDC trusted publishing** with Node 24 (`npm >= 11.5.1`) and provenance (`--provenance`). **No static `NPM_TOKEN` secret is used or required anywhere.**

Configure the trusted publisher once on `npmjs.com`:

1. Open `https://www.npmjs.com/package/@ontoapp/screenproof/access` (or create the initial package on first publish).
2. Under **Trusted Publisher**, select **GitHub Actions**.
3. Enter these exact values:
   - **Organization or user:** `ontospace`
   - **Repository:** `screenproof`
   - **Workflow filename:** `publish.yml`
   - **Environment name:** leave blank unless you add an `environment:` block to `publish.yml`
4. Save the trusted publisher configuration.

## Release workflow (`publish.yml`)

`.github/workflows/publish.yml` uses `permissions: { contents: read, id-token: write }`, Node `24`, and `registry-url: "https://registry.npmjs.org"`. It triggers on:

- Tag push matching `v*` (for example `v1.0.0`).
- Published GitHub Release.
- Manual `workflow_dispatch` with input `dry_run` (default `true`).

Release steps:

1. Check out with `fetch-depth: 0` and verify `npm >= 11.5.1`.
2. On tag push, verify `package.json` version matches the tag (`v1.0.0` matches `"1.0.0"`) **and** confirm `HEAD` is an ancestor of `origin/main`.
3. Run `bun install --frozen-lockfile`, `bun run build`, and `bun run pack:check`.
4. Pack the tarball into `dist-release/`, generate `SHA256SUMS`, append checksums to the job summary, and upload `release-tarball-checksums` as an artifact.
5. On `workflow_dispatch` with `dry_run: true`, run `npm publish <tarball> --dry-run --access public`.
6. Otherwise, run `npm publish <tarball> --provenance --access public` using OIDC trusted publishing (zero `NPM_TOKEN`).

## Dry-run before tagging

Test packaging locally before pushing a release tag:

```sh
bun run build
bun run pack:check
bun run check:docs
```

Or trigger **Publish package** in GitHub Actions with `dry_run: true`.

See [CLI reference](./cli-reference.md) and [Config and presets](./config-and-presets.md).
