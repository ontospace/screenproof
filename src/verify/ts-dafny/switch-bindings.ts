import { flatMapAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode, type TsStatement } from "../ast-utils"
import { lowerTsExpr, type ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { irTypeToClass, lowerTypeNode, resolveTypeAlias } from "./lower-types"
import { mapOperands } from "./reference-call-ir"
import type { IrExpr, IrStmt, IrType } from "./types"

type Identifier = import("../../lang/ts").Identifier
type Symbol = import("../../lang/ts").Symbol
type Clause = import("../../lang/ts").CaseOrDefaultClause
type Declaration = import("../../lang/ts").VariableDeclaration
type Fresh = (prefix: string) => string
export type SwitchSymbol = (node: Identifier) => Promise<Symbol | undefined>

interface Binding {
  readonly source: Identifier
  readonly declaration: Declaration
  readonly clause: Clause
  readonly constant: boolean
}

interface Slot {
  readonly name: string
  readonly initialized: string
  readonly constant: boolean
}

export interface SwitchBindings {
  readonly prelude: readonly IrStmt[]
  readonly ctx: ExprLowerCtx
  readonly declarationCtx: (stmt: TsStatement, ctx: ExprLowerCtx) => ExprLowerCtx
  readonly lower: (stmts: readonly IrStmt[]) => Promise<readonly IrStmt[]>
}

const variable = (name: string): IrExpr => ({ kind: "var", name })
const boolean = (value: boolean): IrExpr => ({ kind: "bool", value })
const booleanType = { kind: "prim", name: "bool" } as const

/** Before initialization a slot's payload is hidden by its readiness check.
 * Scalar defaults keep the symbolic numeric backends in their own domains. */
const slotValue = (type: IrType, ctx: ExprLowerCtx): IrExpr | undefined => {
  const resolved = resolveTypeAlias(type, ctx.typeDecls)
  if (resolved.kind === "literal") {
    if (typeof resolved.value === "boolean") return boolean(resolved.value)
    if (typeof resolved.value === "string") return { kind: "string", value: resolved.value }
    return { kind: Number.isInteger(resolved.value) ? "int" : "real", value: resolved.value }
  }
  if (resolved.kind !== "prim") return undefined
  if (resolved.runtime === "bigint") return { kind: "int", value: 0, raw: "0" }
  if (resolved.name === "int" || resolved.name === "nat") return { kind: "int", value: 0 }
  if (resolved.name === "real") return { kind: "real", value: 0 }
  if (resolved.name === "string") return { kind: "string", value: "" }
  return resolved.name === "bool" ? boolean(false) : undefined
}

const checkAccess = (slot: Slot, value: IrExpr, write: boolean, fresh: Fresh): IrExpr => {
  const name = fresh("spSwitchBindingCheck")
  return {
    kind: "let",
    name,
    value: write ? value : boolean(true),
    checks: [write && slot.constant ? boolean(false) : variable(slot.initialized)],
    body: write ? variable(name) : value,
  }
}

const lowerAccesses = async (slots: ReadonlyMap<string, Slot>, checkedReads: WeakSet<IrExpr>, fresh: Fresh, body: readonly IrStmt[]): Promise<readonly IrStmt[]> => {
  const access = async (e: IrExpr): Promise<IrExpr> => {
    if (checkedReads.has(e)) return e
    const slot = e.kind === "var" ? slots.get(e.name) : undefined
    return slot ? checkAccess(slot, e, false, fresh) : await mapOperands(e, access)
  }
  const lower = async (list: readonly IrStmt[]): Promise<readonly IrStmt[]> =>
    await flatMapAsync(list, async (stmt): Promise<readonly IrStmt[]> => {
      switch (stmt.kind) {
        case "varDecl": {
          const slot = slots.get(stmt.name)
          if (!slot) return [stmt.init ? { ...stmt, init: await access(stmt.init) } : stmt]
          return [
            { kind: "assign", target: slot.name, value: stmt.init ? await access(stmt.init) : { kind: "null", isUndefined: true } },
            { kind: "assign", target: slot.initialized, value: boolean(true) },
          ]
        }
        case "assign": {
          const slot = slots.get(stmt.target)
          const value = await access(stmt.value)
          if (!stmt.index && !stmt.referenceTarget) return [{ ...stmt, value: slot ? checkAccess(slot, value, true, fresh) : value }]
          if (stmt.referenceTarget) {
            // Keep the mutation's receiver and its occurrence in the RHS in
            // sync, so later reference lowering still evaluates it once.
            const base = stmt.referenceTarget
            const receiver = await access(base)
            const receiverValue = async (e: IrExpr): Promise<IrExpr> =>
              e === base ? receiver : e.kind === "var" || checkedReads.has(e) ? await access(e) : await mapOperands(e, receiverValue)
            return [{ ...stmt, referenceTarget: receiver, value: await receiverValue(stmt.value), ...(stmt.index ? { index: await access(stmt.index) } : {}) }]
          }
          return [...(slot ? [{ kind: "assert" as const, expr: variable(slot.initialized) }] : []), { ...stmt, value, index: await access(stmt.index!) }]
        }
        case "if":
          return [{ ...stmt, cond: await access(stmt.cond), thenBranch: await lower(stmt.thenBranch), ...(stmt.elseBranch ? { elseBranch: await lower(stmt.elseBranch) } : {}) }]
        case "while":
          return [
            {
              ...stmt,
              cond: await access(stmt.cond),
              invariants: await mapAsync(stmt.invariants, access),
              decreases: await mapAsync(stmt.decreases, access),
              body: await lower(stmt.body),
              ...(stmt.step ? { step: await lower(stmt.step) } : {}),
            },
          ]
        case "block":
          return [{ ...stmt, stmts: await lower(stmt.stmts) }]
        case "return":
          return [stmt.value ? { ...stmt, value: await access(stmt.value) } : stmt]
        case "assert":
        case "expr":
        case "ghost":
          return [{ ...stmt, expr: await access(stmt.expr) }]
        case "throw":
        case "break":
        case "continue":
        case "havoc":
          return [stmt]
      }
    })
  return await lower(body)
}

/** JavaScript creates the case-block lexical bindings after reading the
 * discriminant and before trying any selector. A clause initializes its
 * declarations only when its statements run. Resolve uses with the same
 * checker that resolves calls and intrinsics. */
export const prepareSwitchBindings = async (clauses: readonly Clause[], ctx: ExprLowerCtx, fresh: Fresh, symbolOf: SwitchSymbol): Promise<SwitchBindings | string> => {
  const { ts } = ctx
  const unshared: SwitchBindings = { prelude: [], ctx, declarationCtx: (_stmt, current) => current, lower: async (body) => body }
  const bindings = new Map<Symbol, Binding>()
  const names = new Set<string>()
  let repeated: string | undefined
  for (const clause of clauses) {
    for (const stmt of clause.statements) {
      if (!ts.isVariableStatement(stmt)) continue
      const { flags, declarations } = stmt.declarationList
      if (!(flags & ts.NodeFlags.BlockScoped)) return "A var declaration in a switch needs a function-scoped binding model."
      if (flags & ts.NodeFlags.Using) return "A switch using declaration needs a disposal model."
      const constant = Boolean(flags & ts.NodeFlags.Const)
      for (const declaration of declarations) {
        const collect = async (name: import("../../lang/ts").BindingName): Promise<void> => {
          if (ts.isIdentifier(name)) {
            if (names.has(name.text)) repeated = name.text
            names.add(name.text)
            const symbol = await symbolOf(name)
            if (symbol) bindings.set(symbol, { source: name, declaration, constant, clause })
          } else {
            for (const part of name.elements) if (ts.isBindingElement(part)) await collect(part.name!)
          }
        }
        await collect(declaration.name)
      }
    }
  }
  if (repeated !== undefined) return `The switch redeclares the lexical binding "${repeated}".`
  if (!bindings.size) return unshared

  const required = new Set<Symbol>()
  const captured = new Set<Symbol>()
  const shadowedBeforeInitialization = new Set<string>()
  for (const clause of clauses) {
    const visit = async (node: TsNode, nested = false): Promise<void> => {
      if (ts.isTypeNode(node)) return
      if (ts.isIdentifier(node)) {
        const symbol = await symbolOf(node)
        const binding = symbol && bindings.get(symbol)
        if (symbol && binding && node !== binding.source) {
          if (nested) captured.add(symbol)
          if (binding.clause !== clause || node.getStart() < binding.declaration.getEnd()) required.add(symbol)
        } else if (!binding && names.has(node.text)) {
          const declaration = symbol?.valueDeclaration
          if (
            declaration &&
            (ts.isVariableDeclaration(declaration) || ts.isBindingElement(declaration)) &&
            declaration.getStart() >= clause.parent.getStart() &&
            declaration.getEnd() <= clause.parent.getEnd()
          ) {
            const parent = node.parent
            const isDeclaration = (ts.isVariableDeclaration(parent) || ts.isBindingElement(parent)) && parent.name! === node
            if (!isDeclaration && node.getStart() < declaration.getEnd()) shadowedBeforeInitialization.add(node.text)
          }
        }
      }
      await forEachChildAsync(node, async (child) => await visit(child, nested || ts.isFunctionLike(node)))
    }
    await visit(clause)
  }
  if (!required.size) return unshared

  const localNameMap = new Map(ctx.localNameMap)
  const irVarTypes = new Map(ctx.irVarTypes)
  const varTypes = new Map(ctx.varTypes)
  const slots = new Map<string, Slot>()
  const bySymbol = new Map<Symbol, Slot>()
  const checkedReads = new WeakSet<IrExpr>()
  const byDeclaration = new Map<Declaration, Slot>()
  const prelude: IrStmt[] = []
  const isSwitchSlot = async (source: TsExpression): Promise<boolean> => {
    let expr = unwrapExpr(ts, source)
    while (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) expr = unwrapExpr(ts, expr.expression)
    const symbol = ts.isIdentifier(expr) ? await symbolOf(expr) : undefined
    return symbol !== undefined && required.has(symbol)
  }
  const caseCtx: ExprLowerCtx = {
    ...ctx,
    localNameMap,
    irVarTypes,
    varTypes,
    resolveValue: async (source) => ((await isSwitchSlot(source)) ? undefined : await ctx.resolveValue?.(source)),
    resolveIntrinsic: async (source) => ((await isSwitchSlot(source)) ? undefined : await ctx.resolveIntrinsic?.(source)),
    readLocal: async (node, value) => {
      const symbol = await symbolOf(node)
      const slot = symbol && bySymbol.get(symbol)
      if (slot) {
        const read = checkAccess(slot, variable(slot.name), false, fresh)
        checkedReads.add(read)
        return read
      }
      if (value.kind === "var" && slots.has(value.name)) {
        ctx.addTrustNote({
          name: node.text,
          kind: "unsupported-stmt",
          reason: `A binding shadows the switch local "${node.text}" before initialization.`,
          filePath: ctx.filePath,
          line: ctx.lineOfPos(node.getStart()),
        })
        return { kind: "raw", code: "/* shadowed switch binding */ __Unlowerable__" }
      }
      return (await ctx.readLocal?.(node, value)) ?? value
    },
  }
  for (const [symbol, { declaration, source, constant }] of bindings) {
    if (!required.has(symbol)) continue
    if (shadowedBeforeInitialization.has(source.text)) return `A binding shadows the switch local "${source.text}" before initialization.`
    if (captured.has(symbol)) return `The switch binding "${source.text}" escapes to a nested function before switch initialization is established.`
    if (!ts.isIdentifier(declaration.name) || (await ctx.isIntrinsicAliasDeclaration?.(declaration))) {
      return `The switch binding "${source.text}" needs a typed shared slot for its binding pattern.`
    }
    const name = fresh("spSwitchLocal")
    const initialized = fresh("spSwitchInitialized")
    const slot = { name, initialized, constant }
    slots.set(name, slot)
    bySymbol.set(symbol, slot)
    byDeclaration.set(declaration, slot)
    localNameMap.set(source.text, name)
  }
  for (const [declaration, slot] of byDeclaration) {
    const declared = declaration.type && ctx.typeEnv ? await lowerTypeNode(ts, declaration.type, ctx.typeEnv, ctx.realMode) : undefined
    const hint = (await ctx.variableTypeHint?.(declaration, declared)) ?? declared
    const inference: ExprLowerCtx = { ...caseCtx, registerHelper: undefined, addTrustNote: () => {}, usePrelude: () => {} }
    const type = hint ?? (declaration.initializer && inferExprType(await lowerTsExpr(declaration.initializer, inference), inference))
    if (!type || type.kind === "unknown" || (type.kind === "prim" && type.name === "unit")) {
      return `The switch binding "${declaration.name.getText()}" has no resolved type across case entries.`
    }
    const resolved = resolveTypeAlias(type, ctx.typeDecls)
    if (!declaration.initializer && resolved.kind !== "option")
      return `The switch binding "${declaration.name.getText()}" needs a type that represents its initial undefined value.`
    irVarTypes.set(slot.name, type)
    varTypes.set(slot.name, irTypeToClass(type))
    const initial = slotValue(type, ctx)
    prelude.push(
      { kind: "varDecl", name: slot.initialized, type: booleanType, init: boolean(false), mutable: true },
      { kind: "varDecl", name: slot.name, type, mutable: true, ...(initial ? { init: initial } : { ready: slot.initialized }) }
    )
  }

  const declarationCtx = (stmt: TsStatement, current: ExprLowerCtx): ExprLowerCtx => {
    if (!ts.isVariableStatement(stmt)) return current
    const names = new Map<string, string>()
    for (const declaration of stmt.declarationList.declarations) {
      const slot = byDeclaration.get(declaration)
      if (slot && ts.isIdentifier(declaration.name)) names.set(declaration.name.text, slot.name)
    }
    return names.size ? { ...current, allocLocal: (raw) => names.get(raw) ?? current.allocLocal?.(raw) ?? raw } : current
  }
  return { prelude, ctx: caseCtx, declarationCtx, lower: async (body) => await lowerAccesses(slots, checkedReads, fresh, body) }
}
