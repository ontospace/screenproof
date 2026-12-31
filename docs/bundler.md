# Bundler integration

`@ontoapp/screenproof/bundler` provides build-time verification hooks for Vite, Next.js, and Expo. None of the hooks inject runtime overlays or client code (`injectsRuntimeOverlay: false`).

## Vite (`viteScreenproof`)

```ts
// vite.config.ts
import { defineConfig } from "vite"
import { viteScreenproof } from "@ontoapp/screenproof/bundler"

export default defineConfig({
  plugins: [
    viteScreenproof({
      skipSmt: true,
      failOnError: true,
      failOnWarning: false,
    }),
  ],
})
```

Behavior:

- Sets `name: "screenproof"`, `enforce: "pre"`, `apply: "build"`, and `injectsRuntimeOverlay: false`.
- Collects transformed files matching `include` (default: JS/TS/JSX/TSX outside `node_modules`).
- Runs verification in `buildEnd` (skipped if Vite already reported a build error).
- Fails the build via `this.error(...)` when `failOnError` (default `true`) or `failOnWarning` (default `false`) triggers; otherwise emits `this.warn(...)`.

## Next.js (`nextScreenproof`)

```ts
// next.config.ts
import { nextScreenproof } from "@ontoapp/screenproof/bundler"

export default nextScreenproof({
  failOnError: true,
  skipSmt: true,
})({
  reactStrictMode: true,
})
```

Behavior:

- Wraps your existing `nextConfig.webpack` function without replacing it.
- Attaches the `screenproof-next` plugin only on production builds (`context.dev !== true`).
- Scans `src/`, `app/`, and `pages/` in `compiler.hooks.afterCompile` (skipping `node_modules`, `.git`, `.next`, `dist`, `build`, `out`, `coverage`, `.screenproof-cache`, and `.expo`).
- Throws an `Error` if `failOnError` or `failOnWarning` triggers.

## Expo (`withExpoScreenproof`)

```ts
// app.config.ts
import { withExpoScreenproof } from "@ontoapp/screenproof/bundler"

export default withExpoScreenproof(
  {
    name: "my-app",
    slug: "my-app",
  },
  {
    failOnError: true,
    skipSmt: true,
  }
)
```

Behavior:

- Preserves your Expo config object and attaches `screenproofBuildHook` (`name: "screenproof-expo"`, `injectsRuntimeOverlay: false`, `failOnError`, `run(files?)`).
- Calling `config.screenproofBuildHook.run()` scans `src/`, `app/`, `pages/`, `components/`, `screens/`, and root entry files (`App.{tsx,jsx,ts,js}`, `index.{tsx,jsx,ts,js}`).

## Shared options (`BundlerScreenproofOptions`)

| Option          | Type                                                      | Default                                                   | Description                                                                |
| --------------- | --------------------------------------------------------- | --------------------------------------------------------- | -------------------------------------------------------------------------- |
| `config`        | `ScreenproofConfig`                                       | `{ extends: ["recommended"] }`                            | Presets, `rules`, `ignore`, `overrides`, and `engines` for the build check |
| `rootDir`       | `string`                                                  | Vite `config.root` / `compiler.context` / `process.cwd()` | Project root used for relative paths and dep detection                     |
| `failOnError`   | `boolean`                                                 | `true`                                                    | Fail the build when error findings exist                                   |
| `failOnWarning` | `boolean`                                                 | `false`                                                   | Fail the build when warning findings exist                                 |
| `skipSmt`       | `boolean`                                                 | `true`                                                    | Skip SMT/Bayleaf checks during builds; set `false` for full solver checks  |
| `include`       | `readonly string[]`                                       | All JS/TS/JSX/TSX sources                                 | Substring filters limiting verified files (always excludes `node_modules`) |
| `verify`        | `(files, rootDir) => BundlerVerifyReport \| Promise<...>` | Built-in verifier                                         | Replace the default verification runner                                    |
| `onReport`      | `(report: BundlerVerifyReport) => void`                   | `undefined`                                               | Callback invoked with the completed `BundlerVerifyReport` and `receipt`    |

## Override handling and `skipSmt`

- `defaultVerifyFiles` normalizes paths, drops entries matching `config.ignore`, and resolves per-file severities with `resolveFileRuleSeverities` for every entry in `config.overrides`.
- Rules overridden to `"off"` for a file are dropped from findings for that file; rules overridden to `"warn"` or `"error"` adjust finding severity accordingly.
- When zero files are scanned, the hook returns `ok: true`, `checkedFiles: 0`, and records a `trustBoundary` item stating that nothing was proved.
- `skipSmt` defaults to `true` so bundler builds stay fast. Keep `screenproof check --profile strict` and `screenproof prove` in CI for SMT and deep multi-file checks, or pass `skipSmt: false` explicitly.

See [Config and presets](./config-and-presets.md), [CLI reference](./cli-reference.md), and [CI and release](./ci-and-release.md).
