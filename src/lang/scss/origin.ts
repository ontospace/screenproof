// Compiled stylesheets and the authored position of each generated line.
import type { CssSite, CssSource } from "../css/model"

export interface StyleOrigin {
  /** Authored file and line of a generated line. */
  readonly site: (line: number) => CssSite
  /** File that owns the cascade position, when `filePath` names only one part of it. */
  readonly entry?: string
  /** The reason why no CSS was produced. */
  readonly failure?: CssSite & { readonly message: string }
}

export interface CompiledSource extends CssSource {
  readonly origin?: StyleOrigin
}

/** The CSS parser reports this at-rule wherever a stylesheet or an import reaches it, so a failure is never silent. */
const unavailableSheet = "@screenproof-unavailable;"

export const failedSource = (filePath: string, line: number, message: string, file = filePath): CompiledSource => ({
  filePath,
  source: unavailableSheet,
  origin: { site: () => ({ file, line }), entry: file, failure: { file, line, message } },
})
