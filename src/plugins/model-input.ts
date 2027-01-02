import type { RuleContext, RuleDiagnostic } from "../kernel/types"
import { coreSchemas } from "./model-core"
import { platformSchemas } from "./model-platform"
import { policySchemas } from "./model-policies"
import type { Schema } from "./model-schema"

const schemas: Readonly<Record<string, Schema>> = { ...coreSchemas, ...platformSchemas, ...policySchemas }

type Decoded = { readonly data: unknown } | { readonly error: string } | undefined

const decode = (ctx: RuleContext, path: string, suffix: string): Decoded => {
  const raw = ctx.project.readFile(path)
  if (raw === undefined) return { error: "Cannot read the model file." }
  const schema = schemas[suffix.slice(0, -5).toLowerCase()]
  if (!schema) return { error: "Missing model decoder for " + suffix }
  const prefix = path.slice(0, -suffix.length).split(/[\\/]/).at(-1) ?? ""
  try {
    const data: unknown = JSON.parse(raw)
    // Generic file names such as view.json and preview.json also occur in unrelated
    // projects. A dedicated *.view.json file or any actual model field opts into checking.
    if (!prefix.endsWith(".") && !schema.recognizes(data)) return undefined
    const error = schema.validate(data, path)
    return error ? { error } : { data }
  } catch (error) {
    return { error: "Invalid JSON model. " + (error instanceof Error ? error.message : String(error)) }
  }
}

/** Errors are diagnostics for each applicable rule, even if a sibling model passed first. */
export const readMatchingJson = async <T>(ctx: RuleContext, pattern: RegExp, diagnostics: RuleDiagnostic[]): Promise<readonly { readonly path: string; readonly data: T }[]> => {
  const targets: { path: string; data: T }[] = []
  for (const path of ctx.project.files) {
    const suffix = pattern.exec(path)?.[0]
    if (suffix === undefined) continue
    const read = async () => decode(ctx, path, suffix)
    const model = await (ctx.memo ? ctx.memo(JSON.stringify(["model", suffix, path]), read) : read())
    if (model === undefined) continue
    if ("error" in model) {
      diagnostics.push({ ruleId: ctx.ruleId, location: path, severity: "error", proofLevel: "unverified", message: model.error })
    } else {
      targets.push({ path, data: model.data as T })
    }
  }
  return targets
}
