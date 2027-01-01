// Verify packed tarball subpaths, metadata exports, NodeNext/Bundler types, CLI bin, and oxlint jsPlugins in isolated temp dirs.
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"

import { solverCheck } from "./check-solver"

const ROOT = resolve(import.meta.dir, "..")
const PKG = JSON.parse(readFileSync(join(ROOT, "package.json"), "utf8")) as { readonly version: string }

const CODE_SUBPATHS = [
  "@ontoapp/screenproof",
  "@ontoapp/screenproof/check",
  "@ontoapp/screenproof/testing",
  "@ontoapp/screenproof/verify",
  "@ontoapp/screenproof/browser",
  "@ontoapp/screenproof/plugins",
  "@ontoapp/screenproof/authoring",
  "@ontoapp/screenproof/eslint",
  "@ontoapp/screenproof/react",
  "@ontoapp/screenproof/expo",
  "@ontoapp/screenproof/effect",
  "@ontoapp/screenproof/exact",
  "@ontoapp/screenproof/bundler",
  "@ontoapp/screenproof/frameworks",
  "@ontoapp/screenproof/contracts",
] as const

const METADATA_SUBPATHS = ["@ontoapp/screenproof/AGENTS.md", "@ontoapp/screenproof/README.md", "@ontoapp/screenproof/package.json"] as const

interface OxlintDiagnostic {
  readonly code?: string
  readonly message: string
}

const execOrThrow = (cmd: string, args: readonly string[], cwd: string): string => {
  const res = spawnSync(cmd, [...args], { cwd, encoding: "utf8" })
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (${res.status}):\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`)
  }
  return res.stdout
}

const pluginSource = `
import { definePlugin, defineSourceRule, gt } from "@ontoapp/screenproof/authoring";
const retry = definePlugin({
  name: "example", version: "1.0.0",
  rules: [defineSourceRule({
    id: "example/delay", title: "Positive retry delay", engine: "z3",
    trustBoundary: "Safe integer delays on imported calls",
    check({ calls, prove }) {
      for (const call of calls({ from: "client", name: "retry" })) prove(call, gt(call.integer(0, "delay"), 0));
    }
  })]
});
`

const buildResolveScript = (): string => `
import { createRequire } from "node:module";
import { existsSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const codeSubpaths = ${JSON.stringify(CODE_SUBPATHS)};
const metadataSubpaths = ${JSON.stringify(METADATA_SUBPATHS)};
const require = createRequire(import.meta.url);

for (const spec of codeSubpaths) {
  const resolved = import.meta.resolve(spec);
  if (!resolved) throw new Error("Failed to resolve " + spec);
  const mod = await import(spec);
  if (Object.keys(mod).length === 0) throw new Error("Empty module exports for " + spec);
}

for (const spec of metadataSubpaths) {
  const pathOrUrl = require.resolve(spec);
  const fsPath = pathOrUrl.startsWith("file://") ? fileURLToPath(pathOrUrl) : pathOrUrl;
  if (!existsSync(fsPath)) throw new Error("Missing metadata export file for " + spec + " at " + fsPath);
  const content = readFileSync(fsPath, "utf8");
  if (content.trim().length === 0) throw new Error("Empty metadata export for " + spec);
}

${pluginSource}
import {runPlugin} from "@ontoapp/screenproof/authoring";
import {verifyEngineReceipt} from "@ontoapp/screenproof";
import {a11yStrictPlugin} from "@ontoapp/screenproof/plugins";
const id = "a11y/aria-live-anti-storm";
const source = 'export function Region(){return <div aria-live="assertive">Saved</div>}';
const {proved,findings} = await runPlugin(a11yStrictPlugin,{"Live.tsx": source},{config:{extends:[],rules:{[id]:"error"}}});
const token = proved.find(p => p.ruleId === id)?.receipt;
if (findings.length || !verifyEngineReceipt(token,id,["model-checker"]).ok)
  throw new Error("Package subpaths lost engine identity " + JSON.stringify({proved,findings}));
if (verifyEngineReceipt({...token},id,["model-checker"]).ok)
  throw new Error("Cloned evidence passed validation");
const retryResult = await runPlugin(retry, { "app.ts": 'import {retry as run} from "client"; const base = 8; run({delay: base - 4});' });
const retryToken = retryResult.proved.find(p => p.subject === "example/delay")?.receipt;
if (retryResult.findings.length || !verifyEngineReceipt(retryToken, "example/delay", ["smt"]).ok)
  throw new Error("Authoring smoke failed " + JSON.stringify(retryResult));
console.log("RESOLVE_OK:" + codeSubpaths.length + ":" + metadataSubpaths.length);
`

const buildConsumerTypesSource = (): string => `
import type { ProjectCapabilities, ProjectMode, ProofLevel, RuleSetting, ScreenproofConfig, VerificationReceipt } from "@ontoapp/screenproof";
import { bindUiMachine, defineConfig, hasFramework, presets } from "@ontoapp/screenproof";
import { statechart as scNs, verifyStatechart } from "@ontoapp/screenproof/check";
import type { FuzzReport, RaceReport } from "@ontoapp/screenproof/testing";
import { fuzzUiMachine } from "@ontoapp/screenproof/testing";
import type { ProveUiMachineResult, VerifyProvidersOptions } from "@ontoapp/screenproof/verify";
import { createVerifyProviders } from "@ontoapp/screenproof/verify";
import type { GeometryReport, LaunchBrowserOptions } from "@ontoapp/screenproof/browser";
import { auditPageGeometry } from "@ontoapp/screenproof/browser";
import { ALL_BUILTIN_PLUGINS, listAllRules } from "@ontoapp/screenproof/plugins";
import type { EslintFlatConfig, OxlintPresetConfig } from "@ontoapp/screenproof/eslint";
import { configs as eslintConfigs, oxlint, withScreenproof } from "@ontoapp/screenproof/eslint";
import type { ReactProjectionAdapter, ScreenproofProviderValue } from "@ontoapp/screenproof/react";
import { createScreenproofProviderValue, verifyReactExternalStoreContract, verifyReactReducerContract, verifyReactTransitionScheduleContract } from "@ontoapp/screenproof/react";
import type { ExpoAppStateAdapter, ExpoGeometryReport } from "@ontoapp/screenproof/expo";
import { EXPO_MIN_TOUCH_TARGET } from "@ontoapp/screenproof/expo";
import type { EffectMachineReport, EffectMachineSpec } from "@ontoapp/screenproof/effect";
import { verifyEffectMachine } from "@ontoapp/screenproof/effect";
import type { ExactCompileResult, ExactContract } from "@ontoapp/screenproof/exact";
import { compileExactContract } from "@ontoapp/screenproof/exact";
import type { BundlerScreenproofOptions, ViteScreenproofPlugin } from "@ontoapp/screenproof/bundler";
import { viteScreenproof } from "@ontoapp/screenproof/bundler";
import { composeWithKernel, defineFrameworkPlugin, testFrameworkPlugin, type FrameworkRuleSpec } from "@ontoapp/screenproof/frameworks";
import { verifyReducerContract, verifySignalContract, verifyStoreContract, type ReducerContractSpec, type SignalContractSpec, type StoreContractSpec } from "@ontoapp/screenproof/contracts";

export type CheckTypes = [
  ProofLevel,
  VerificationReceipt,
  scNs.Statechart,
  FuzzReport<unknown, unknown>,
  RaceReport<unknown>,
  ProveUiMachineResult,
  VerifyProvidersOptions,
  GeometryReport,
  LaunchBrowserOptions,
  typeof ALL_BUILTIN_PLUGINS,
  ReturnType<typeof listAllRules>,
  EslintFlatConfig,
  OxlintPresetConfig,
  ReactProjectionAdapter<unknown>,
  ScreenproofProviderValue,
  ExpoAppStateAdapter,
  ExpoGeometryReport,
  EffectMachineReport,
  EffectMachineSpec,
  ExactCompileResult,
  ExactContract,
  BundlerScreenproofOptions,
  ViteScreenproofPlugin,
  ProjectMode,
  ProjectCapabilities,
  RuleSetting,
  FrameworkRuleSpec,
  StoreContractSpec<unknown>,
  ReducerContractSpec<unknown, unknown>,
  SignalContractSpec<unknown>,
  ScreenproofConfig["frameworkPlugins"],
];

${pluginSource}
export const checkValues = {
  retry,
  bindUiMachine,
  defineConfig,
  hasFramework,
  presets,
  verifyStatechart,
  fuzzUiMachine,
  createVerifyProviders,
  auditPageGeometry,
  ALL_BUILTIN_PLUGINS,
  listAllRules,
  eslintConfigs,
  oxlint,
  withScreenproof,
  createScreenproofProviderValue,
  verifyReactExternalStoreContract,
  verifyReactReducerContract,
  verifyReactTransitionScheduleContract,
  EXPO_MIN_TOUCH_TARGET,
  verifyEffectMachine,
  compileExactContract,
  viteScreenproof,
  composeWithKernel,
  defineFrameworkPlugin,
  testFrameworkPlugin,
  verifyReducerContract,
  verifySignalContract,
  verifyStoreContract,
};
`

const verifyCli = (consumer: string): void => {
  const binPath = join(consumer, "node_modules/@ontoapp/screenproof/dist/bin/screenproof.mjs")

  const versionOut = execOrThrow("node", [binPath, "--version"], consumer).trim()
  if (versionOut !== PKG.version) {
    throw new Error(`CLI --version mismatch: got "${versionOut}", expected "${PKG.version}"`)
  }

  const rulesRaw = execOrThrow("node", [binPath, "rules", "--profile", "all", "--json"], consumer)
  const rulesParsed = JSON.parse(rulesRaw) as { readonly count: number; readonly rules: readonly unknown[] }
  if (rulesParsed.count < 257 || rulesParsed.rules.length !== rulesParsed.count) {
    throw new Error(`CLI rules --profile all --json expected >= 257 matching rules, got count=${rulesParsed.count}, len=${rulesParsed.rules.length}`)
  }

  for (const ruleId of ["prisma/tx-client-escape", "http/ssrf-url-bypass", "db/toctou-double-spend", "svelte/effect-state-cycle"]) {
    const explainRaw = execOrThrow("node", [binPath, "explain", ruleId, "--json"], consumer)
    const explained = JSON.parse(explainRaw) as { readonly id?: string }
    if (explained.id !== ruleId) {
      throw new Error(`CLI explain ${ruleId} --json returned unexpected payload: ${explainRaw}`)
    }
  }

  const skillOut = execOrThrow("node", [binPath, "skill"], consumer)
  if (!skillOut.toLowerCase().includes("screenproof")) {
    throw new Error("CLI `skill` returned unexpected empty or invalid content")
  }

  const skillEffectOut = execOrThrow("node", [binPath, "skill", "effect"], consumer)
  if (!skillEffectOut.toLowerCase().includes("effect")) {
    throw new Error("CLI `skill effect` returned unexpected empty or invalid content")
  }

  const fixtureDir = join(consumer, "cli-fixture")
  mkdirSync(fixtureDir, { recursive: true })
  writeFileSync(join(fixtureDir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended"], rules: { "nonexistent/should-be-ignored": "error" } }, null, 2), "utf8")
  writeFileSync(join(fixtureDir, "App.tsx"), `export const App = () => <button type="button">OK</button>\n`, "utf8")

  const checkRaw = execOrThrow("node", [binPath, "check", fixtureDir, "--no-config", "--json"], consumer)
  const checkParsed = JSON.parse(checkRaw) as { readonly schemaVersion?: number; readonly passed?: boolean; readonly target?: string }
  if (typeof checkParsed.passed !== "boolean" || checkParsed.schemaVersion !== 1) {
    throw new Error(`CLI check --no-config --json returned invalid receipt: ${checkRaw}`)
  }
}

const verifyOxlintJsPlugin = (consumer: string): void => {
  const oxlintBin = join(ROOT, "node_modules/.bin/oxlint")
  const lintDir = join(consumer, "oxlint-fixture")
  mkdirSync(lintDir, { recursive: true })

  const configPath = join(lintDir, ".oxlintrc.json")
  writeFileSync(
    configPath,
    JSON.stringify(
      {
        plugins: ["react"],
        jsPlugins: [{ name: "screenproof", specifier: "@ontoapp/screenproof/eslint" }],
        rules: {
          "screenproof/no-unsafe-iframe-sandbox": "error",
          "screenproof/no-dynamic-eval-escape": "error",
          "screenproof/require-deps-intent": "error",
        },
      },
      null,
      2
    ),
    "utf8"
  )

  const violationFile = join(lintDir, "bad.tsx")
  writeFileSync(
    violationFile,
    [
      `import { useEffect } from "react"`,
      `export const Bad = ({ id, load }: { id: string; load: (v: string) => void }) => {`,
      `  const fn = new Function("return 1")`,
      `  useEffect(() => {`,
      `    load(id)`,
      `    // eslint-disable-next-line react-hooks/exhaustive-deps`,
      `  }, [id])`,
      `  return <iframe title={String(fn())} sandbox="allow-scripts allow-same-origin" />`,
      `}`,
      "",
    ].join("\n"),
    "utf8"
  )

  const res = spawnSync(oxlintBin, ["--disable-nested-config", "-c", configPath, "--format", "json", violationFile], {
    cwd: consumer,
    encoding: "utf8",
  })
  const raw = res.stdout.trim()
  if (!raw.startsWith("{")) {
    throw new Error(`oxlint jsPlugins check failed (exit ${res.status}):\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`)
  }
  const parsed = JSON.parse(raw) as { readonly diagnostics: readonly OxlintDiagnostic[] }
  const codes = new Set(parsed.diagnostics.map((d) => d.code))
  const expected = ["screenproof(no-unsafe-iframe-sandbox)", "screenproof(no-dynamic-eval-escape)", "screenproof(require-deps-intent)"]
  for (const code of expected) {
    if (!codes.has(code)) {
      throw new Error(`oxlint jsPlugins check missed expected diagnostic "${code}". Got: ${JSON.stringify(parsed.diagnostics)}`)
    }
  }
}

const verifyTypecheck = (consumer: string): void => {
  writeFileSync(join(consumer, "index.ts"), buildConsumerTypesSource(), "utf8")

  const configs: readonly { readonly name: string; readonly module: string; readonly moduleResolution: string }[] = [
    { name: "tsconfig.nodenext.json", module: "NodeNext", moduleResolution: "NodeNext" },
    { name: "tsconfig.bundler.json", module: "ESNext", moduleResolution: "Bundler" },
  ]

  for (const cfg of configs) {
    const cfgPath = join(consumer, cfg.name)
    writeFileSync(
      cfgPath,
      JSON.stringify(
        {
          compilerOptions: {
            target: "ES2024",
            module: cfg.module,
            moduleResolution: cfg.moduleResolution,
            strict: true,
            noUncheckedIndexedAccess: true,
            noEmit: true,
            types: [],
            skipLibCheck: false,
          },
          include: ["index.ts"],
        },
        null,
        2
      ),
      "utf8"
    )
    execOrThrow("bun", ["run", "--bun", "tsrs", "--noEmit", "-p", cfgPath], ROOT)
  }
}

const main = (): void => {
  if (!existsSync(join(ROOT, "dist/index.mjs")) || !existsSync(join(ROOT, "dist/bin/screenproof.mjs"))) {
    execOrThrow("bun", ["run", "build"], ROOT)
  }

  const packDir = mkdtempSync(join(tmpdir(), "screenproof-pack-"))
  try {
    execOrThrow("bun", ["pm", "pack", "--destination", packDir], ROOT)
    const tgz = readdirSync(packDir).find((f) => f.endsWith(".tgz"))
    if (!tgz) throw new Error("bun pm pack did not produce a .tgz archive.")

    const consumer = mkdtempSync(join(tmpdir(), "screenproof-consumer-"))
    try {
      writeFileSync(
        join(consumer, "package.json"),
        JSON.stringify({ name: "screenproof-pack-consumer", private: true, type: "module", dependencies: { "@ontoapp/screenproof": `file:${join(packDir, tgz)}` } }, null, 2),
        "utf8"
      )
      execOrThrow("bun", ["install"], consumer)

      writeFileSync(join(consumer, "resolve-check.mjs"), buildResolveScript(), "utf8")
      const bunOut = execOrThrow("bun", ["resolve-check.mjs"], consumer)
      if (!bunOut.includes(`RESOLVE_OK:${CODE_SUBPATHS.length}:${METADATA_SUBPATHS.length}`)) throw new Error(`Unexpected Bun resolve output: ${bunOut}`)

      const nodeOut = execOrThrow("node", ["resolve-check.mjs"], consumer)
      if (!nodeOut.includes(`RESOLVE_OK:${CODE_SUBPATHS.length}:${METADATA_SUBPATHS.length}`)) throw new Error(`Unexpected Node resolve output: ${nodeOut}`)

      writeFileSync(join(consumer, "solver-check.mjs"), solverCheck("@ontoapp/screenproof/verify"), "utf8")
      process.stdout.write(execOrThrow("node", ["solver-check.mjs"], consumer))
      verifyTypecheck(consumer)
      verifyCli(consumer)
      verifyOxlintJsPlugin(consumer)

      process.stdout.write(
        `pack:check PASS (${tgz}): ${CODE_SUBPATHS.length} code + ${METADATA_SUBPATHS.length} metadata exports resolved in Bun/Node, NodeNext+Bundler types OK, CLI (257+ rules, explain, skill, --no-config check) OK, oxlint jsPlugins OK.\n`
      )
    } finally {
      rmSync(consumer, { recursive: true, force: true })
    }
  } finally {
    rmSync(packDir, { recursive: true, force: true })
  }
}

main()
