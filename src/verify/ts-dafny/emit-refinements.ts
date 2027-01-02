import { withEmitBindings, type EmitCtx } from "./emit-scope"
import { extractFrames } from "./emit-frames"
import { formatIrType, resolveTypeAlias } from "./lower-types"
import { mapOperands } from "./reference-call-ir"
import type { IrExpr, IrModule, IrType } from "./types"

type Quantifier = Extract<IrExpr, { kind: "quant" }>
type Capture = { readonly target: IrExpr; readonly type: IrType; readonly path: string }
type Render = (expr: IrExpr, ctx: EmitCtx) => Promise<string>
type Infer = (expr: IrExpr, ctx: EmitCtx) => IrType | undefined

const pathTo = (expr: IrExpr, binder: string): string | undefined => {
  const fields: string[] = []
  let node = expr
  while (node.kind === "field") {
    fields.push(node.field)
    node = node.target
  }
  if (node.kind === "result") return JSON.stringify(["result", ...fields])
  if (node.kind === "var" && node.name !== binder) return JSON.stringify(["var", node.name, ...fields])
  return undefined
}

// A generated collection refinement is a closed predicate of one immutable
// Dafny value. Factor alpha-equivalent copies into one definition. Every call
// still has to prove that predicate for the snapshot at the actual use.
export const refinementPredicates = (mod: IrModule) => {
  const reserved = new Set([...mod.types, ...mod.consts].map((t) => t.name))
  for (const fn of [...mod.functions, ...(mod.helperFunctions ?? [])]) reserved.add(fn.dafnyName)
  const declarations: string[] = []
  const methods = new Map<string, string>()
  const known = new Map<string, string>()
  let next = 0
  const factor = async (quant: Quantifier, ctx: EmitCtx, infer: Infer, render: Render): Promise<string | undefined> => {
    const binder = quant.vars[0]
    if (!quant.elementRefinement || !binder || quant.vars.length !== 1) return undefined
    let capture: Capture | undefined
    let valid = true
    const replace = async (expr: IrExpr): Promise<IrExpr> => {
      if (!valid) return expr
      if (expr.kind === "var" && expr.name === binder.name) return { kind: "var", name: "spItem" }
      if (expr.kind === "field" || expr.kind === "var" || expr.kind === "result") {
        const path = pathTo(expr, binder.name)
        if (path) {
          const t = infer(expr, ctx)
          const type = t ? resolveTypeAlias(t, ctx.env.typeDecls) : undefined
          if (type?.kind === "seq" || type?.kind === "map") {
            if (capture && capture.path !== path) valid = false
            capture = { target: expr, type, path }
            return { kind: "var", name: "spData" }
          }
        }
      }
      if (["var", "result", "raw", "old", "quant", "let", "seqInit", "mapInit"].includes(expr.kind)) valid = false
      return await mapOperands(expr, replace)
    }
    const body = await replace(quant.body)
    if (!valid || !capture) return undefined
    const { target, type } = capture
    const formal = { name: "spData", type }
    const { elementRefinement: _tag, ...inner } = quant
    const code = await render({ ...inner, body, vars: [{ ...binder, name: "spItem" }] }, withEmitBindings(ctx, [formal]))
    const signature = `(spData: ${formatIrType(type)}) { ${code} }`
    let name = known.get(signature)
    if (!name) {
      do name = "SpCollectionRefinement" + ++next
      while (reserved.has(name))
      known.set(signature, name)
      declarations.push(`  ghost predicate ${name}${signature}`)
    }
    if (ctx.varTypes.has(name)) return undefined
    return `${name}(${await render(target, ctx)})`
  }
  return { factor, declarations, methods, extract: extractFrames(mod, reserved, methods) }
}
