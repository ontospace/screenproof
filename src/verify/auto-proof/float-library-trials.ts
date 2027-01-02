import type { TsSourceFile } from "../ast-utils"
import type { FloatModel, Fn } from "./float-model"
import { captureCases, materialize, type BranchInput } from "./float-replay"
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
export const libraryTrials = async function* (m: FloatModel, fn: Fn, name: string, sources: readonly TsSourceFile[]) {
  if (sources.some((sf) => sf.imports.some((ref) => m.ts.isStringLiteralLike(ref) && ref.text === "zod" && !m.prog.resolveSourceFile(sf.fileName, ref.text)))) {
    for await (const args of schemaInputs(m, fn)) yield trial("zod", fn, name, args)
  }
}
