# Migrating to v3.0.0

Screenproof v3.0.0 replaces the `typescript` package with the async `tsrs` front end, adds native/established parsers across JavaScript, CSS, SCSS/Sass, Tailwind, HTML, Vue, Svelte, Prisma, and SQL, introduces the multi-language plugin API, and drops the Exact framework.

## Breaking changes

### 1. `typescript` replaced by async `tsrs` adapter

The `typescript` runtime dependency has been removed. All TypeScript and JavaScript parsing and type checking run through the `tsrs` async front end (`src/lang/ts/`).

- Syntax helpers stay synchronous on plain `tsrs/ast` nodes; type-checker queries return promises (`await checker.getTypeAtLocation(...)`).
- Missing compiler binary, cancellation, or lost compiler process returns `inconclusive` instead of falling back to an untyped pass.
- The VC cache key version was bumped, so first runs after upgrading rebuild cached proofs.
- If your `tsconfig.json` sets `"skipLibCheck": false`, include `"ESNext.Disposable"` and `"DOM"` in `"lib"` (or use `"target": "ESNext"` with `"DOM"`), because `tsrs`, `@prisma/prisma-schema-wasm`, and `svelte` declarations reference `Symbol.dispose`, `Symbol.asyncDispose`, and DOM types.

### 2. Checker, parser, and plugin helpers are now async

Update callers to `await` these helpers:

- `createSourceProject(project, compiler?)` (`@ontoapp/screenproof/authoring`) — returns `Promise<SourceProject>`.
- `createPluginAst(filePath, code, opts?)` and `createPluginAstSync(ts, filePath, code, sourceFile?, astCache?)` (`@ontoapp/screenproof`, `@ontoapp/screenproof/plugins`, `@ontoapp/screenproof/authoring`, `@ontoapp/screenproof/frameworks`) — both return `Promise<PluginAstFile>`.
- `createBindingResolver(program)` (`@ontoapp/screenproof/authoring`) — its resolver methods query the async `tsrs` checker.
- `ctx.parseAst(path)` and `ctx.source(path)` inside custom rules and framework plugins — both return promises.
- Framework `cue(ctx)` callbacks may return a boolean or a promise.

### 3. Exact framework and `./exact` subpath removed

The `exact` framework plugin and the `@ontoapp/screenproof/exact` package export have been removed. Screenproof now ships **13 built-in frameworks** (including `web` and `node`) backed by **26 Dafny kernels** (1 core + 25 framework kernels) and **15 skill reference topics**.

Remove any imports from `@ontoapp/screenproof/exact` and any `exact/*` rule overrides from `screenproof.config.*`.

### 4. Browser callers of `@ontoapp/screenproof/check` CSS parsing

In Node and Bun, `lightningcss` loads automatically. In browsers, `color.parseColor()` and related CSS parsing helpers rely on `lightningcss-wasm`, which must be initialized once before parsing:

```ts
import { color } from "@ontoapp/screenproof/check"

await color.loadCssParser()
const parsed = color.parseColor("oklch(0.7 0.15 240)")
```

Calling color parsing in a browser before `loadCssParser()` fails with `"the CSS parser is not loaded; await loadCssParser() first"`.

## New in v3.0.0

### Multi-language plugin API

Rules and plugins can declare `languages` (`ts`, `js`, `css`, `scss`, `sass`, `html`, `vue`, `svelte`, `prisma`, `sql`) and extra `extensions`, and read parsed models with `await ctx.source(path)`. See [Authoring plugins, kernels, and library contracts](./authoring.md) and [examples/plugins/](../examples/plugins/README.md).

### JavaScript and CommonJS support

`screenproof check` and `screenproof contracts` now verify plain JavaScript (`.js`, `.jsx`, `.mjs`, `.cjs`), JSDoc-typed JavaScript with `//@` contracts, and CommonJS modules (`require` / `module.exports`). See [examples/javascript/](../examples/javascript/).

### `css/*` rule pack

A new built-in `css` rule set (`src/plugins/css.ts` and `src/plugins/css-markup.ts`) brings Screenproof to **9 built-in rule packs** and **24 `css/*` rules**: **14 stylesheet-only rules** (conditions, overridden declarations, undefined/cyclic variables, property syntax, layer order, ineffective properties, breakpoint gaps, impossible selectors, animations, focus indicator, scheme contrast, and fonts) and **10 markup/cross-language rules** (target size, text-spacing clip, orientation lock, container ancestor, sticky clipping, undefined classes, unused selectors, missing CSS Module exports, custom-property mismatches, and transition/animation listener mismatches).

### Optional `sass-embedded` peer dependency and `sassLoadPaths`

Install `sass-embedded >= 1.80.0` in projects that use `.scss` or `.sass` files. If your build relies on extra Sass load paths, pass `sassLoadPaths` in rule options (directories below the project root):

```json
{
  "rules": {
    "css/undefined-variable": ["error", { "sassLoadPaths": ["src/styles"] }]
  }
}
```

Screenproof compiles Sass without custom JavaScript functions or importers, and expands Tailwind v4 directives using the project's installed `tailwindcss` package. Both assumptions are recorded in the receipt's `trustBoundary`.
