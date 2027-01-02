import type { TsSourceFile } from "../ast-utils"
import type { FloatModel, Fn } from "./float-model"
import { captureCases, materialize, type BranchInput } from "./float-replay"
import { sheetInputs } from "./float-sheet-inputs"
import { schemaInputs } from "./float-schema-inputs"
import type { InputTrial } from "./float-input-trials"
import type { TrialLibrary } from "./float-input-library"

const trial = (library: TrialLibrary, fn: Fn, exportName: string, args: readonly BranchInput[]): InputTrial => {
  const input = captureCases([{ file: fn.getSourceFile().fileName, exportName, args }])[0]!
  return {
    library,
    call: "JavaScript call " + exportName + "(" + args.map((v) => JSON.stringify(v)).join(", ") + ")",
    prepare: async (m, s) => materialize(m, s, input),
    observe: () => {},
  }
}
// Keep each set of runtime bindings in its own replay environment.
// A blocked startup or a retained store under one library's assumptions
// cannot justify, or prevent, a trial using another library.
export const libraryTrials = function* (m: FloatModel, fn: Fn, name: string, sources: readonly TsSourceFile[]) {
  const inputs = async function* (library: TrialLibrary, cases: AsyncIterable<readonly BranchInput[]>) {
    for await (const args of cases) yield trial(library, fn, name, args)
  }
  const imports = (pkg: string) =>
    sources.some((sf) => sf.imports.some((ref) => m.ts.isStringLiteralLike(ref) && ref.text === pkg && !m.prog.resolveSourceFile(sf.fileName, ref.text)))
  if (imports("xlsx")) yield inputs("xlsx", sheetInputs(m, fn, sources))
  if (imports("zod")) yield inputs("zod", schemaInputs(m, fn))
}
