// Run one `css/*` rule through the public rule runner with the real solver.
import { resolve } from "node:path"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { makeCssPlugin } from "../src/plugins/css"
import { runZ3Smt2 } from "../src/verify/smt"

/** Sass resolves from the project root. */
const rootDir = resolve(import.meta.dir, "..")

export const checkCss = async (
  rule: string,
  files: Readonly<Record<string, string>> | string,
  mode: "app" | "library" = "app",
  solve: typeof runZ3Smt2 | undefined = runZ3Smt2
) => {
  const sources = typeof files === "string" ? { "a.css": files } : files
  return await runRules({
    target: "css fixture",
    project: { rootDir, files: Object.keys(sources), mode, readFile: (file) => sources[file] },
    config: defineConfig({ extends: [], rules: { [rule]: "error" } }),
    builtInPlugins: [makeCssPlugin(solve)],
  })
}

export const summary = ({ findings }: Awaited<ReturnType<typeof checkCss>>) => findings.map(({ severity, location, level }) => `${severity} ${location} ${level}`)
