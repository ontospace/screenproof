import { expect, test } from "bun:test"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { solverSelection } from "../src/verify/bayleaf-selection"

const source = `
module Title {
 lemma Width() ensures |"😀"| == 2 {}
 lemma Add(n:int) ensures n+1 > n {}
}
module TitleShadow { lemma Bad(n:int) ensures n-1 > n {} }
module Other { lemma Twice(n:int) ensures n*2 == n+n {} }
`

test("Bayleaf filters by the whole requested scope, including trailing module separators", async () => {
  const dir = mkdtempSync(join(tmpdir(), "sp-members-"))
  try {
    const cache = createVcCache({ diskDir: dir })
    const check = (memberPrefixes: string[], utf16 = true) => proveDafnyWithBayleaf(source, { memberPrefixes, utf16, cache, ruleId: "test/module-scope" })
    expect(solverSelection(["Title."])).toBe("Title")
    expect(solverSelection(["Title.Add", "Title.Width"])).toBe("Title")
    expect(solverSelection(["Title.", "Other."])).toBeUndefined()
    const both = await check(["Title."])
    expect(both.status).toBe("verified")
    expect(both.members.map((m) => m.name).sort()).toEqual(["Title.Add", "Title.Width"])
    expect(both.receipt?.ruleId).toBe("test/module-scope")
    const scalar = await check(["Title."], false)
    expect(scalar.status).toBe("sat")
    expect(scalar.members.some((m) => m.name === "Title.Width" && m.outcome === "Errors")).toBe(true)
    const mixed = await check(["Title.Add", "Other."])
    expect(mixed.members.map((m) => m.name).sort()).toEqual(["Other.Twice", "Title.Add"])
    expect(mixed.status).toBe("verified")
    const missing = await check(["Title.", "NoSuchModule."])
    expect(missing.status).toBe("unknown")
    expect(missing.receipt).toBeUndefined()
    const sibling = await check(["TitleShadow."])
    expect(sibling.status).toBe("sat")
    expect(sibling.receipt).toBeUndefined()
    const repeat = await check(["Title."])
    expect(repeat.cached).toBe(true)
    expect(repeat.receipt?.queryDigest).toBe(both.receipt?.queryDigest)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}, 30000)
