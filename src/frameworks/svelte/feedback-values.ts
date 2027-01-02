import { reduceAsync } from "../../lang/ts/async"
import { all, any, FALSE, TRUE, literal, not, term, type Term as Predicate } from "../../verify/auto-proof/float-terms"
import type { Atom, ReactiveProgram, Term } from "../../verify/symbolic-reactive-program"
import type { TsExpression } from "../../verify/ast-utils"

type Type = import("../../lang/ts").Type
export interface Origin {
  readonly root: string
  readonly keys: readonly string[]
  readonly epoch: number
  readonly type: Type
}
export interface Value {
  readonly truth: Predicate
  readonly undef: Predicate
  readonly nil: Predicate
  readonly constant?: { value: Atom }
  readonly boolean?: Predicate
  readonly path?: Origin
  readonly host?: "element" | "context" | "pixels" | "bytes"
  readonly through?: string
  readonly refs?: ReadonlySet<string>
}
export const constant = (value: Atom): Value => ({
  truth: literal(Boolean(value)),
  undef: literal(value === undefined),
  nil: literal(value === null),
  constant: { value },
  ...(typeof value === "boolean" ? { boolean: literal(value) } : {}),
})
export const bool = (value: Predicate): Value => ({ truth: value, undef: FALSE, nil: FALSE, boolean: value })

export const feedbackValues = (p: ReactiveProgram) => {
  const {
    ts,
    program: { checker },
    declaration,
    key,
    api,
  } = p.bindings
  let count = 0
  const fresh = (label: string): Predicate => ({ kind: "symbol", sort: "Bool", id: "guard" + count++, input: false, label })
  const arbitrary = (name: string): Value => {
    const undef = fresh(name + " undefined")
    const nil = all([not(undef), fresh(name + " null")])
    return { undef, nil, truth: all([not(undef), not(nil), fresh(name + " truthy")]) }
  }
  const byOrigin = new Map<string, Value>()
  const originKey = (o: Origin) => JSON.stringify([o.root, o.epoch, ...o.keys])
  const alternatives = (t: Type) => (t.isUnion() ? t.types : [t])
  const every = (t: Type, flags: number) => alternatives(t).every((a) => (a.flags & flags) !== 0)
  const fromOrigin = (path: Origin): Value => {
    const id = originKey(path)
    const prior = byOrigin.get(id)
    if (prior) return prior
    const unknown = arbitrary(id)
    const value = every(path.type, ts.TypeFlags.Object) ? { path, truth: TRUE, undef: FALSE, nil: FALSE } : { ...unknown, path }
    byOrigin.set(id, value)
    return value
  }
  const field = async (object: Value, name: string): Promise<Value> => {
    if (object.host === "pixels" && name === "data") return { ...arbitrary(name), host: "bytes" }
    const base = object.path
    if (!base || !every(base.type, ts.TypeFlags.Object)) return arbitrary(name)
    const prop = await checker.getPropertyOfType(base.type, name)
    const decl = prop?.valueDeclaration
    // A getter can allocate a new object or read unrelated mutable state.
    if (!prop || !decl || !ts.isPropertySignature(decl)) return arbitrary(name)
    const type = await checker.getTypeOfSymbolAtLocation(prop, decl)
    const next = fromOrigin({ ...base, type, keys: [...base.keys, name] })
    return object.refs ? { ...next, refs: object.refs } : next
  }
  const propRoot = async (root: TsExpression) => {
    if (!ts.isIdentifier(root)) return
    const d = await declaration(root)
    if (!d || !ts.isBindingElement(d) || d.dotDotDotToken || !ts.isObjectBindingPattern(d.parent)) return
    const decl = d.parent.parent
    if (!ts.isVariableDeclaration(decl) || !decl.initializer || !ts.isCallExpression(decl.initializer) || (await api(decl.initializer.expression)) !== "$props") return
    return d
  }
  const imported = async (root: TsExpression) => {
    const d = await declaration(root)
    return !!d && (ts.isImportSpecifier(d) || ts.isImportClause(d) || ts.isNamespaceImport(d))
  }
  const input = async (n: Term, epoch: number) => {
    let expr = p.lower.origins.get(n)
    if (!expr) return arbitrary("unresolved input")
    const keys: string[] = []
    while (ts.isPropertyAccessExpression(expr) && !expr.questionDotToken) {
      keys.unshift(expr.name.text)
      expr = expr.expression
    }
    const root = await key(expr)
    const binding = await propRoot(expr)
    if (!root || !binding) return arbitrary("external input")
    const type = await checker.getTypeAtLocation(binding.name!)
    return await reduceAsync(keys, field, fromOrigin({ root, keys: [], epoch, type }))
  }
  const strict = (x: Value, y: Value): Predicate => {
    if (x.constant && y.constant) return literal(x.constant.value === y.constant.value)
    if (x.boolean && y.boolean) return term("same", x.boolean, y.boolean)
    if (x.constant?.value === undefined && x.constant) return y.undef
    if (y.constant?.value === undefined && y.constant) return x.undef
    if (x.constant?.value === null) return y.nil
    if (y.constant?.value === null) return x.nil
    // A $state assignment can wrap a plain object in a fresh proxy. Only
    // compare matching data paths by value for reflexive primitive leaves.
    // In particular number includes NaN and object equality is by identity.
    if (
      x.path &&
      y.path &&
      originKey(x.path) === originKey(y.path) &&
      every(x.path.type, ts.TypeFlags.StringLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.Null | ts.TypeFlags.Undefined)
    )
      return TRUE
    return any([all([x.nil, y.nil]), all([x.undef, y.undef]), all([not(x.nil), not(y.nil), not(x.undef), not(y.undef), fresh("equal")])])
  }
  return { arbitrary, fresh, field, strict, input, propRoot, imported }
}
