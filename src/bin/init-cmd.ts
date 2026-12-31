// lemmascript-exempt(io-adapter): Smart `screenproof init` scaffolding config, AGENTS.md guidance, and CI workflow from detected project features.
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { detectProjectFeatures, listDetectedFrameworks, scanProjectFiles, type ProjectFeatures } from "./fs-scan"

const SKILL_TOPIC_SET = new Set(["react", "expo", "vue", "svelte", "solid", "angular", "nextjs", "http", "db", "prisma", "effect", "exact"])
const AGENTS_MARKER = "screenproof check"

const buildStarterConfig = (mode: "app" | "library") => ({
  schemaVersion: 1,
  $schema: "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json",
  ...(mode === "library" ? { mode: "library" as const } : {}),
  extends: ["recommended"],
  engines: {
    smtTimeoutMs: 5000,
    maxStates: 50000,
    maxZones: 10000,
    browserEngine: "auto",
  },
})

const formatSkillCommands = (frameworks: readonly string[]): string[] => {
  const topics = frameworks.filter((fw) => SKILL_TOPIC_SET.has(fw))
  if (topics.length === 0) return ["`screenproof skill`"]
  return topics.map((t) => `\`screenproof skill ${t}\``)
}

const buildAgentsBlock = (frameworks: readonly string[], mode: "app" | "library"): string => {
  const stackLine = frameworks.length > 0 ? frameworks.join(", ") : "TypeScript"
  const skillList = formatSkillCommands(frameworks).join(", ")
  const modeFlag = mode === "library" ? " --library" : ""
  return [
    "## Screenproof verification",
    "",
    `Detected stack: ${stackLine} (mode: ${mode}).`,
    "",
    `- Before finishing edits, run: \`screenproof check --changed --agent${modeFlag}\``,
    `- To preview safe auto-fixes, run: \`screenproof check --fix --dry-run --diff\``,
    `- Load domain rules with: ${skillList}`,
    "",
  ].join("\n")
}

const buildCiWorkflow = (mode: "app" | "library"): string => {
  const modeFlag = mode === "library" ? " --library" : ""
  return [
    "name: Screenproof",
    "",
    "on:",
    "  pull_request:",
    "  push:",
    "    branches: [main]",
    "",
    "jobs:",
    "  verify:",
    "    runs-on: ubuntu-latest",
    "    steps:",
    "      - uses: actions/checkout@v4",
    "      - uses: oven-sh/setup-bun@v2",
    "      - name: Install Z3 solver",
    "        run: sudo apt-get update && sudo apt-get install -y z3",
    "      - run: bun install --frozen-lockfile",
    "      - name: Cache Screenproof verification results",
    "        uses: actions/cache@v4",
    "        with:",
    "          path: .screenproof-cache",
    "          key: screenproof-${{ runner.os }}-${{ hashFiles('**/bun.lock', '**/package-lock.json', '**/screenproof.config.*') }}-${{ github.sha }}",
    "          restore-keys: |",
    "            screenproof-${{ runner.os }}-${{ hashFiles('**/bun.lock', '**/package-lock.json', '**/screenproof.config.*') }}-",
    "            screenproof-${{ runner.os }}-",
    "      - name: Verify with Screenproof",
    `        run: bunx --bun @ontoapp/screenproof check . --cache-dir .screenproof-cache --format github${modeFlag}`,
    "      # Optional Code Scanning upload:",
    `      # - run: bunx --bun @ontoapp/screenproof check . --cache-dir .screenproof-cache --format sarif${modeFlag} > screenproof.sarif`,
    "      # - uses: github/codeql-action/upload-sarif@v3",
    "      #   with:",
    "      #     sarif_file: screenproof.sarif",
    "",
  ].join("\n")
}

interface PlannedFile {
  readonly path: string
  readonly content: string
  readonly mode: "create" | "append"
}

const safeScanFiles = (dir: string): readonly string[] => {
  try {
    return scanProjectFiles(dir, { maxFiles: 500 }).files
  } catch {
    return []
  }
}

const planConfigFile = (dir: string, mode: "app" | "library"): { readonly planned?: PlannedFile; readonly skipped?: string } => {
  const configPath = join(dir, "screenproof.config.json")
  if (existsSync(configPath)) return { skipped: configPath }
  return { planned: { path: configPath, content: `${JSON.stringify(buildStarterConfig(mode), null, 2)}\n`, mode: "create" } }
}

const planAgentsFile = (dir: string, frameworks: readonly string[], mode: "app" | "library"): { readonly planned?: PlannedFile; readonly skipped?: string } => {
  const agentsPath = join(dir, "AGENTS.md")
  const block = buildAgentsBlock(frameworks, mode)
  if (!existsSync(agentsPath)) return { planned: { path: agentsPath, content: block, mode: "create" } }
  const existing = readFileSync(agentsPath, "utf8")
  if (existing.includes(AGENTS_MARKER)) return { skipped: agentsPath }
  const sep = existing.endsWith("\n") ? "\n" : "\n\n"
  return { planned: { path: agentsPath, content: `${sep}${block}`, mode: "append" } }
}

const planCiFile = (dir: string, mode: "app" | "library"): { readonly planned?: PlannedFile; readonly skipped?: string } => {
  const ciPath = join(dir, ".github/workflows/screenproof.yml")
  if (existsSync(ciPath)) return { skipped: ciPath }
  return { planned: { path: ciPath, content: buildCiWorkflow(mode), mode: "create" } }
}

const writePlannedFile = (item: PlannedFile): void => {
  mkdirSync(dirname(item.path), { recursive: true })
  if (item.mode === "append") {
    const prev = readFileSync(item.path, "utf8")
    writeFileSync(item.path, `${prev}${item.content}`, "utf8")
    return
  }
  writeFileSync(item.path, item.content, "utf8")
}

const formatJsonFlag = (cli: ParsedCli): number => (cli.json ? 2 : 0)

const writeDryRunText = (planned: readonly PlannedFile[], skipped: readonly string[]): void => {
  for (const item of planned) {
    process.stdout.write(`${item.mode === "append" ? "Would append to" : "Would create"} ${item.path}:\n${item.content}`)
  }
  for (const path of skipped) process.stdout.write(`Skipped existing ${path}\n`)
}

const emitDryRun = (cli: ParsedCli, planned: readonly PlannedFile[], skipped: readonly string[], mode: "app" | "library", frameworks: readonly string[]): number => {
  if (cli.json || cli.agent) {
    const out = { dryRun: true, mode, detectedFrameworks: frameworks, planned: planned.map((p) => p.path), skipped }
    process.stdout.write(`${JSON.stringify(out, null, formatJsonFlag(cli))}\n`)
    return EXIT_OK
  }
  writeDryRunText(planned, skipped)
  return EXIT_OK
}

const formatActionLine = (item: PlannedFile): string => `${item.mode === "append" ? "Updated" : "Created"} ${item.path}\n`

const writeCreatedText = (planned: readonly PlannedFile[], skipped: readonly string[], mode: "app" | "library", frameworks: readonly string[]): void => {
  for (const item of planned) process.stdout.write(formatActionLine(item))
  for (const path of skipped) process.stdout.write(`Skipped existing ${path}\n`)
  const stack = frameworks.length > 0 ? frameworks.join(", ") : "generic TypeScript"
  process.stdout.write(`Detected: ${stack} (mode=${mode}).\nNext: run \`screenproof check\` or add @ontoapp/screenproof/eslint (withScreenproof) to your ESLint/Oxlint config.\n`)
}

const emitCreated = (cli: ParsedCli, planned: readonly PlannedFile[], skipped: readonly string[], mode: "app" | "library", frameworks: readonly string[]): number => {
  if (cli.json || cli.agent) {
    const out = { created: planned[0]?.path, files: planned.map((p) => p.path), skipped, mode, detectedFrameworks: frameworks, config: buildStarterConfig(mode) }
    process.stdout.write(`${JSON.stringify(out, null, formatJsonFlag(cli))}\n`)
    return EXIT_OK
  }
  writeCreatedText(planned, skipped, mode, frameworks)
  return EXIT_OK
}

const collectPlans = (cli: ParsedCli, dir: string, frameworks: readonly string[], mode: "app" | "library") => {
  const planned: PlannedFile[] = []
  const skipped: string[] = []
  const push = (res: { readonly planned?: PlannedFile; readonly skipped?: string }): void => {
    if (res.planned !== undefined) planned.push(res.planned)
    if (res.skipped !== undefined) skipped.push(res.skipped)
  }
  push(planConfigFile(dir, mode))
  if (cli.agents) push(planAgentsFile(dir, frameworks, mode))
  if (cli.ci) push(planCiFile(dir, mode))
  return { planned, skipped }
}

const resolveInitMode = (cli: ParsedCli, features: ProjectFeatures): "app" | "library" => (cli.library || features.isLibrary === true ? "library" : "app")

const executeInitPlan = (cli: ParsedCli, planned: readonly PlannedFile[], skipped: readonly string[], mode: "app" | "library", frameworks: readonly string[]): number => {
  if (cli.dryRun) return emitDryRun(cli, planned, skipped, mode, frameworks)
  for (const item of planned) writePlannedFile(item)
  return emitCreated(cli, planned, skipped, mode, frameworks)
}

/** Run smart `screenproof init [PATH] [--agents] [--ci] [--library] [--dry-run]`. */
export const runSmartInitCommand = (cli: ParsedCli): number => {
  const dir = resolve(cli.positionals[0] ?? ".")
  const features = detectProjectFeatures(dir, safeScanFiles(dir))
  const mode = resolveInitMode(cli, features)
  const frameworks = listDetectedFrameworks(features)
  const { planned, skipped } = collectPlans(cli, dir, frameworks, mode)
  if (planned.length === 0) {
    process.stderr.write(`Config already exists at ${join(dir, "screenproof.config.json")}. Remove it first or edit it directly.\n`)
    return EXIT_USAGE
  }
  return executeInitPlan(cli, planned, skipped, mode, frameworks)
}
