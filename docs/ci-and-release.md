# CI and release

This repository uses GitHub Actions for continuous integration (`.github/workflows/ci.yml`) and npm Trusted Publishing (`.github/workflows/publish.yml`).

## Continuous integration (`ci.yml`)

Every push to `main` and every pull request runs:

1. `bun install --frozen-lockfile`
2. `bun run typecheck`
3. `bun run build`
4. `bun test`
5. `bun run pack:check`

Run the same checks plus formatting, linting, file-size limits, LemmaScript checks, proof checks, and doc checks locally:

```sh
bun run check:full
bun run check:docs
```

## Trusted Publishing setup (`npmjs.com`)

`@ontoapp/screenproof` publishes to npm using GitHub Actions OIDC trusted publishing with provenance (`--provenance`). No long-lived `NPM_TOKEN` secret is required.

Configure the trusted publisher once on `npmjs.com`:

1. Open `https://www.npmjs.com/package/@ontoapp/screenproof/access` (or create the initial package if first publish).
2. Under **Trusted Publisher**, select **GitHub Actions**.
3. Enter these exact values:
   - **Organization or user:** `ontospace`
   - **Repository:** `screenproof`
   - **Workflow filename:** `publish.yml`
   - **Environment name:** leave blank unless you add an `environment:` block to `publish.yml`
4. Save the trusted publisher configuration.

> Note on Node version: npmjs.com OIDC trusted publishing works best with Node 24 (npm `>= 11.5.1`). In this repository, `.github/workflows/publish.yml` currently pins `node-version: "22"` with `permissions: { contents: read, id-token: true }` and `registry-url: "https://registry.npmjs.org"`. Upgrade `node-version` to `"24"` if your npm CLI version does not support OIDC trusted publishing without a token.

## Release workflow (`publish.yml`)

`.github/workflows/publish.yml` triggers on:

- Tag push matching `v*` (for example `v1.0.0`).
- Published GitHub Release.
- Manual `workflow_dispatch` with `dry_run` (default `true`).

Release steps:

1. Verify `package.json` version matches the tag (`v1.0.0` matches `"1.0.0"`).
2. Run `bun install --frozen-lockfile`, `bun run typecheck`, `bun run build`, `bun test`, and `bun run pack:check`.
3. Run `npm publish --access public --provenance` when not a dry run.

## Dry-run before tagging

Test packaging locally before pushing a release tag:

```sh
bun run build
bun run pack:check
bun run check:docs
```

Or trigger **Publish package** in GitHub Actions with `dry_run: true`.

See [CLI reference](./cli-reference.md) and [Config and presets](./config-and-presets.md).
