import { describe, expect, test } from "bun:test"
import { languageById, languageOf, languages } from "../src/lang/registry"

describe("language registry", () => {
  test("maps each extension to exactly one language", () => {
    const extensions = languages().flatMap((language) => language.extensions)
    expect(new Set(extensions).size).toBe(extensions.length)
    for (const language of languages()) for (const extension of language.extensions) expect(languageOf(`dir/file${extension}`)).toBe(languageById(language.id))
  })
  test("uses the final extension of the file name, in any case", () => {
    expect(languageOf("src\\App.MODULE.CSS")?.id).toBe("css")
    expect(languageOf("a.ts/file.scss")?.id).toBe("scss")
    expect(languageOf("types.d.mts")?.id).toBe("ts")
  })
  test("does not claim unknown files or directories with a dot", () => {
    expect(languageOf("README.md")).toBeUndefined()
    expect(languageOf("v1.css/LICENSE")).toBeUndefined()
  })
})
