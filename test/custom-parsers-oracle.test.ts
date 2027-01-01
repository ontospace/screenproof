import { describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { createTsrsTypeOracle } from "../src/verify/tsrs-oracle"

const COMPILER = `"compilerOptions": { "target": "ES2024", "module": "ESNext", "moduleResolution": "Bundler", "strict": true, "composite": true }`
const CASES: readonly (readonly [name: string, type: string, nullable: boolean, arrayOrString: boolean])[] = [
  // The text of these function types ends with a union or an array.
  ["maybe", "(id: string) => string | undefined", false, false],
  ["list", "() => string[]", false, false],
  ["pipe", `"a|b" | "null"`, false, true],
  ["rows", "readonly string[] | [number, string] | string", false, true],
  ["mixed", "string[] | undefined", true, false],
  ["table", "Record<string, string[]>", false, false],
  ["anything", "unknown", true, false],
]

describe("type oracle", () => {
  test("answers from checker types and reads tsconfig references with the JSONC parser", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-oracle-"))
    try {
      const app = join(dir, "app")
      mkdirSync(app)
      // The comma and the bracket in the string, and the comment in the array, are not syntax to remove.
      writeFileSync(
        join(dir, "tsconfig.json"),
        `{\n  // ",]" stays\n  ${COMPILER}, "files": [],\n  "x": "a,]//b", /* note */\n  "references": [{ "path": "./app" }, /* last */],\n}\n`
      )
      writeFileSync(join(app, "tsconfig.json"), `{ ${COMPILER}, "include": ["*.ts"] }`)
      const file = join(app, "cases.ts")
      const code = CASES.map(([name, type]) => `export declare const ${name}: ${type}`).join("\n")
      writeFileSync(file, code)
      const oracle = await createTsrsTypeOracle(dir)
      try {
        for (const [name, , nullable, arrayOrString] of CASES) {
          const at = code.indexOf(`const ${name}:`) + 7
          expect([name, await oracle!.isNullableAt(file, at), await oracle!.isArrayOrStringAt(file, at)]).toEqual([name, nullable, arrayOrString])
        }
      } finally {
        await oracle?.close()
      }
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})
