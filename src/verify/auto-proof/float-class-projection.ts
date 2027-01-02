// Interprocedural return-shape analysis for class-valued results of otherwise
// opaque calls. The effect barrier still runs. Only a fresh class allocation
// on every non-null return permits subsequent getter composition.
import { mapAsync, reduceAsync } from "../../lang/ts/async"
import type { CallExpression, ClassDeclaration, Expression, GetAccessorDeclaration, MethodDeclaration, Statement, Type } from "../../lang/ts"
import type { FloatModel, FlowState, Value } from "./float-model"
import { num } from "./float-model"
import { literal, term, type Term } from "./float-terms"
import { typedArrayAnnotation } from "./float-types"

type Class = ClassDeclaration
type Factory = MethodDeclaration
type Shape = Class | "empty" | "other"
const merge = (a: Shape, b: Shape): Shape => (a === "empty" ? b : b === "empty" || b === a ? a : "other")
const classes = new WeakMap<Value, { cls: Class; world: object }>()
export const classProjectionPremise = "Uses the supplied class implementations and ordinary fields without concurrent writes."
const summaries = new WeakMap<FloatModel, WeakMap<Factory, Shape>>()

const definition = (m: FloatModel, type: Type | undefined): Class | undefined => {
  const d = type?.getSymbol()?.valueDeclaration
  if (!d || !m.ts.isClassDeclaration(d) || !d.name || d.getSourceFile().isDeclarationFile) return
  if (d.heritageClauses?.some((c) => c.token === m.ts.SyntaxKind.ExtendsKeyword) || m.ts.getDecorators(d)?.length) return
  return d
}
const ownerOf = async (m: FloatModel, expr: Expression): Promise<Class | undefined> => definition(m, await m.prog.checker.getTypeAtLocation(expr))

// Dispatch only declaration-backed methods. Look through actual return
// expressions, never a declared return type, overload or type assertion.
const producer = async (m: FloatModel, call: CallExpression, receiver?: Class): Promise<Factory | undefined> => {
  const { ts } = m
  const e = call.expression
  if (!receiver || !ts.isPropertyAccessExpression(e) || e.questionDotToken || call.questionDotToken) return
  const method = (await m.prog.symbolOf(e.name))?.valueDeclaration
  if (!method || !ts.isMethodDeclaration(method) || method.parent !== receiver || !method.body || method.asteriskToken || ts.getDecorators(method)?.length) return
  if (ts.getCombinedModifierFlags(method) & (ts.ModifierFlags.Async | ts.ModifierFlags.Static)) return
  return method
}

const resultOf = async (m: FloatModel, fn: Factory): Promise<Shape> => {
  const { ts } = m
  const memo = summaries.get(m) ?? new WeakMap<Factory, Shape>()
  summaries.set(m, memo)
  const known = memo.get(fn)
  if (known) return known
  memo.set(fn, "other")
  const expression = async (e: Expression): Promise<Shape> => {
    if (ts.isParenthesizedExpression(e)) return await expression(e.expression)
    if (e.kind === ts.SyntaxKind.NullKeyword) return "empty"
    if (ts.isConditionalExpression(e)) return merge(await expression(e.whenTrue), await expression(e.whenFalse))
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
      const base = e.expression.expression
      if (!ts.isPropertyAccessExpression(base) || base.expression.kind !== ts.SyntaxKind.ThisKeyword) return "other"
      const slot = (await m.prog.symbolOf(base.name))?.valueDeclaration
      if (!slot || (!ts.isPropertyDeclaration(slot) && !ts.isParameter(slot))) return "other"
      const callee = await producer(m, e, await ownerOf(m, base))
      return callee ? await resultOf(m, callee) : "other"
    }
    if (!ts.isNewExpression(e) || !ts.isIdentifier(e.expression)) return "other"
    const cls = await ownerOf(m, e)
    if (!cls || (await m.prog.symbolOf(e.expression))?.valueDeclaration !== cls) return "other"
    // Constructors that can substitute another object or expose an
    // accessor before initialization need the full class heap model.
    for (const member of cls.members) {
      if (ts.isConstructorDeclaration(member)) {
        if (member.body?.statements.length || member.parameters.some((p) => p.initializer || !ts.isIdentifier(p.name) || ts.getDecorators(p)?.length)) return "other"
      } else if (ts.isClassStaticBlockDeclaration(member) || (ts.isPropertyDeclaration(member) && member.initializer)) return "other"
    }
    return cls
  }
  const paths = async (n: Statement): Promise<Shape> => {
    if (ts.isBlock(n)) return await reduceAsync<Statement, Shape>(n.statements, async (result, stmt) => merge(result, await paths(stmt)), "empty")
    if (ts.isIfStatement(n)) return merge(await paths(n.thenStatement), n.elseStatement ? await paths(n.elseStatement) : "empty")
    if (ts.isReturnStatement(n)) return n.expression ? await expression(n.expression) : "empty"
    if (ts.isThrowStatement(n) || ts.isVariableStatement(n) || ts.isEmptyStatement(n)) return "empty"
    return "other"
  }
  const shape = fn.body ? await paths(fn.body) : "other"
  memo.set(fn, shape)
  return shape
}

export const retainClassResult = async (m: FloatModel, s: FlowState, call: CallExpression, receiver: Value | undefined, output: Value) => {
  if (receiver?.kind !== "ref" || output.kind !== "opaque") return
  const obj = s.heap.get(receiver.id)
  if (!obj?.input || obj.additionalTypes?.length || obj.written || obj.classObject || !obj.type) return
  const method = await producer(m, call, definition(m, obj.type))
  if (!method) return
  const result = await resultOf(m, method)
  if (typeof result !== "string") classes.set(output, { cls: result, world: s.heap.observationVersion() })
}

type Scalar = { kind: "scalar"; value: Term }
type Slot = { kind: "class"; cls: Class; path: string } | { kind: "typed"; path: string }
type Read = Slot | Scalar
const scalar = (value: Term): Scalar => ({ kind: "scalar", value })
const ops = new Map([
  ["&", "bitAnd"],
  ["|", "bitOr"],
  ["^", "bitXor"],
  ["+", "plus"],
  ["-", "minus"],
  ["*", "times"],
] as const)

// The projection is an overapproximation. Assign an arbitrary number to
// each raw read in a version of a heap. A repeated pure read of the same
// getter and receiver in that version denotes the same lowered term.
const lowerRead = async (m: FloatModel, getter: GetAccessorDeclaration, owner: Class): Promise<Term | undefined> => {
  const { ts, prog } = m
  const active = new Set<MethodDeclaration | GetAccessorDeclaration>()
  const enter = async (fn: MethodDeclaration | GetAccessorDeclaration, self: Slot, args: readonly Scalar[]): Promise<Read | undefined> => {
    const body = fn.body
    if (!body || body.statements.length !== 1 || active.has(fn) || self.kind !== "class" || fn.parent !== self.cls || args.length !== fn.parameters.length) return
    if (ts.getDecorators(fn)?.length || ts.getCombinedModifierFlags(fn) & (ts.ModifierFlags.Async | ts.ModifierFlags.Static) || (ts.isMethodDeclaration(fn) && fn.asteriskToken))
      return
    if (fn.parameters.some((p) => !ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken)) return
    const stmt = body.statements[0]!
    if (!ts.isReturnStatement(stmt) || !stmt.expression) return
    const read = async (e: Expression): Promise<Read | undefined> => {
      if (e.kind === ts.SyntaxKind.ThisKeyword) return self
      if (ts.isParenthesizedExpression(e)) return await read(e.expression)
      if (ts.isNumericLiteral(e)) return scalar(literal(Number(e.text)))
      if (ts.isIdentifier(e)) {
        const decl = (await prog.symbolOf(e))?.valueDeclaration
        if (!decl) return
        if (ts.isParameter(decl)) return args[fn.parameters.indexOf(decl)]
        if (
          ts.isVariableDeclaration(decl) &&
          ts.isVariableDeclarationList(decl.parent) &&
          decl.parent.flags & ts.NodeFlags.Const &&
          decl.initializer &&
          ts.isNumericLiteral(decl.initializer)
        )
          return await read(decl.initializer)
      }
      if (ts.isBinaryExpression(e)) {
        const op = ops.get(e.operatorToken.getText() as "&")
        if (!op) return
        const a = await read(e.left),
          b = await read(e.right)
        if (a?.kind === "scalar" && b?.kind === "scalar") return scalar(term(op, a.value, b.value))
      }
      if (ts.isPropertyAccessExpression(e) && !e.questionDotToken) {
        const base = await read(e.expression)
        if (base?.kind !== "class") return
        const decl = (await prog.symbolOf(e.name))?.valueDeclaration
        if (!decl) return
        if (ts.isGetAccessorDeclaration(decl)) return await enter(decl, base, [])
        if (ts.isParameter(decl)) {
          if (!ts.isConstructorDeclaration(decl.parent) || decl.parent.parent !== base.cls || !ts.isParameterPropertyDeclaration(decl, decl.parent)) return
        } else if (!ts.isPropertyDeclaration(decl) || decl.parent !== base.cls) return
        if (ts.getDecorators(decl)?.length) return
        const path = base.path + "." + e.name.text
        const array = decl.type && (await typedArrayAnnotation(prog, decl.type))
        if (array && !array.startsWith("Big")) return { kind: "typed", path }
        const cls = await ownerOf(m, e)
        if (cls) return { kind: "class", path, cls }
        if (await prog.isNumericType(e)) return scalar(m.fresh(path, "Float64", false))
      }
      if (ts.isElementAccessExpression(e) && !e.questionDotToken) {
        const base = await read(e.expression),
          index = await read(e.argumentExpression)
        if (base?.kind === "typed" && index?.kind === "scalar") {
          // A raw indexed read can also be undefined. Only its numeric
          // coercion, including NaN on a miss, participates here.
          const parent = e.parent
          if (ts.isBinaryExpression(parent) && ["&", "|", "^"].includes(parent.operatorToken.getText())) return scalar(m.fresh(base.path + "[index]", "Float64", false))
        }
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
        const base = await read(e.expression.expression)
        if (base?.kind !== "class") return
        const method = await producer(m, e, base.cls)
        const values = await mapAsync(e.arguments, read)
        if (method && values.every((v): v is Scalar => v?.kind === "scalar")) return await enter(method, base, values)
      }
      return
    }
    active.add(fn)
    const result = await read(stmt.expression)
    active.delete(fn)
    return result
  }
  const field = await enter(getter, { kind: "class", path: owner.name!.text, cls: owner }, [])
  return field?.kind === "scalar" ? field.value : undefined
}

const observations = new WeakMap<object, WeakMap<Value, Map<string, Term>>>()
export const readProjection = async (m: FloatModel, s: FlowState, receiver: Value, key: string): Promise<Value | undefined> => {
  const shape = classes.get(receiver)
  if (!shape || shape.world !== s.heap.observationVersion()) return
  const { cls } = shape
  const getter = cls.members.find((n): n is GetAccessorDeclaration => m.ts.isGetAccessorDeclaration(n) && m.ts.isIdentifier(n.name) && n.name.text === key)
  if (!getter) return
  const world = s.heap.observationVersion()
  let table = observations.get(world)
  if (!table) observations.set(world, (table = new WeakMap()))
  let cache = table.get(receiver)
  if (!cache) table.set(receiver, (cache = new Map()))
  const field = cache.get(key) ?? (await lowerRead(m, getter, cls))
  if (!field) {
    await m.opaqueEffects(s, "unresolved class getter " + key, [receiver], false)
    return
  }
  cache.set(key, field)
  s.concrete = false
  const premise = classProjectionPremise
  if (!s.notes.includes(premise)) s.notes.push(premise)
  return num(field)
}

// Reading an accessor is an operation, never a load from the property
// cache. The object store handles its own getters and exact class objects.
// This branch is for parameters with a source-defined class as their type.
export const declaredAccessor = async (m: FloatModel, s: FlowState, receiver: Value, name: import("./float-symbols").JsPropertyKey) => {
  if (receiver.kind !== "ref" || typeof name !== "string") return
  const object = s.heap.get(receiver.id)
  if (!object?.type || object.classObject || object.fields.has(name)) return
  const { ts } = m
  const declarations = (await object.type.getProperty(name))?.declarations
  const get = declarations?.find(ts.isGetAccessorDeclaration)
  const set = declarations?.find(ts.isSetAccessorDeclaration)
  if (!get && !set) return
  const owner = definition(m, object.type)
  s.concrete = false
  if (!owner || object.additionalTypes?.length || [get, set].some((fn) => fn && (fn.parent !== owner || !fn.body || ts.getDecorators(fn)?.length))) {
    const reason = "accessor implementation unresolved for " + name
    await m.opaqueEffects(s, reason, [receiver], false)
    s.gaps.add(reason)
    return { unknown: true as const }
  }
  if (!s.notes.includes(classProjectionPremise)) s.notes.push(classProjectionPremise)
  return { unknown: false as const, get, set }
}
