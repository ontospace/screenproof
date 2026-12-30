// lemmascript-exempt(build-script): Prototype module kept or replaced in Waves 2-5.
import { mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { spawnSync } from "node:child_process"

const ROOT = resolve(import.meta.dir, "..")

const execOrThrow = (cmd: string, args: string[], cwd: string): string => {
  const res = spawnSync(cmd, args, { cwd, encoding: "utf8" })
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (${res.status}):\n${res.stdout}\n${res.stderr}`)
  }
  return res.stdout
}

const tempDir = mkdtempSync(join(tmpdir(), "screenproof-pack-"))
try {
  execOrThrow("bun", ["pm", "pack", "--destination", tempDir], ROOT)
  const tgz = readdirSync(tempDir).find((f) => f.endsWith(".tgz"))
  if (!tgz) throw new Error("bun pm pack did not produce a .tgz archive.")

  const consumer = mkdtempSync(join(tmpdir(), "screenproof-consumer-"))
  try {
    writeFileSync(
      join(consumer, "package.json"),
      JSON.stringify({ name: "consumer", private: true, type: "module", dependencies: { "@ontoapp/screenproof": `file:${join(tempDir, tgz)}` } }, null, 2)
    )
    execOrThrow("bun", ["install"], consumer)

    const smoke = `
      import * as root from "@ontoapp/screenproof";
      import * as sc from "@ontoapp/screenproof/statechart";
      import * as test from "@ontoapp/screenproof/testing";
      import * as verify from "@ontoapp/screenproof/verify";
      import * as browser from "@ontoapp/screenproof/browser";
      if (typeof root.bindUiMachine !== "function") throw new Error("missing bindUiMachine");
      if (typeof sc.verifyStatechart !== "function") throw new Error("missing verifyStatechart");
      if (typeof test.fuzzUiMachine !== "function") throw new Error("missing fuzzUiMachine");
      if (typeof verify.auditJsxDirectory !== "function") throw new Error("missing auditJsxDirectory");
      if (typeof browser.auditPageGeometry !== "function") throw new Error("missing auditPageGeometry");
      console.log("ALL_SUBPATHS_OK");
    `
    writeFileSync(join(consumer, "smoke.ts"), smoke)
    const bunSmoke = execOrThrow("bun", ["smoke.ts"], consumer)
    if (!bunSmoke.includes("ALL_SUBPATHS_OK")) throw new Error("Unexpected smoke output: " + bunSmoke)

    const binPath = join(consumer, "node_modules/@ontoapp/screenproof/dist/bin/screenproof.mjs")
    execOrThrow("bun", [binPath, "--help"], consumer)
    execOrThrow("node", [binPath, "--help"], consumer)
    process.stdout.write(`Pack check passed (${tgz}): all 5 subpaths + Bun/Node CLI verified.\n`)
  } finally {
    rmSync(consumer, { recursive: true, force: true })
  }
} finally {
  rmSync(tempDir, { recursive: true, force: true })
}
