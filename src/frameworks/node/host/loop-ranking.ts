import { flatMapAsync } from "../../../lang/ts/async"
import type { Expression, Identifier, Node, Statement } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import { TICK, Uninitialized, isRef, keyOf, type FunctionValue, type Task, type Value } from "./model"
import type { Runtime } from "./runtime"

interface Path {
  readonly guards: readonly string[]
  readonly locals: Map<string, string>
  readonly exact: string[]
  readonly readOnly: Set<string>
  successor?: string
  returned: boolean
}

const rejected = Symbol("outside ranking fragment")
const reject = (): never => {
  throw rejected
}
const conjunction = (parts: readonly string[]): string => (parts.length === 0 ? "true" : parts.map((part) => "(" + part + ")").join(" && "))
const fork = (state: Path, guard: string): Path => ({
  ...state,
  guards: [...state.guards, guard],
  locals: new Map(state.locals),
  readOnly: new Set(state.readOnly),
  exact: state.exact.slice(),
})

/** Lower a recurrent callback from its actual queue entry to guarded integer
 * transitions. The supported body cannot call out, touch shared state, or
 * leave non-tail work. TickRank is checked universally over the reachable
 * interval; every intermediate has a separate IEEE-754 exactness obligation. */
export const rankNextTick = async (r: Runtime, task: Task, sites: readonly Node[]): Promise<boolean> => {
  if (task.callback.kind !== "closure" || task.args.length !== 1 || !Number.isSafeInteger(task.args[0])) return false
  const callback = task.callback
  const initial = task.args[0]
  if (
    typeof initial !== "number" ||
    initial < 0 ||
    callback.node.parameters.length !== 1 ||
    r.tasks.some((other) => other.phase === "Microtask" || (other.phase === "NextTick" && other.id !== task.id))
  )
    return false
  const { ts } = r
  const parameter = callback.node.parameters[0]!
  const body = callback.node.body
  if (body === undefined || !ts.isIdentifier(parameter.name) || parameter.initializer !== undefined || parameter.dotDotDotToken !== undefined) return false
  if ((ts.getCombinedModifierFlags(callback.node) & ts.ModifierFlags.Async) !== 0 || ("asteriskToken" in callback.node && callback.node.asteriskToken !== undefined)) return false

  const k = ts.SyntaxKind
  const localKey = async (node: Identifier): Promise<string> => await r.sourceBinding(node)
  const outer = async (node: Identifier): Promise<Value> => {
    const slot = callback.env.find(await localKey(node))
    if (slot === undefined && node.text === "process" && (await r.program.checker.getSymbolAtLocation(node)) === undefined) return r.resources.get("module namespace:process")
    if (slot === undefined || slot.value === Uninitialized) return reject()
    return slot.value
  }
  const alias = async (raw: Expression): Promise<Value> => {
    const expr = unwrapExpr(ts, raw)
    if (ts.isIdentifier(expr)) {
      if (ts.isFunctionExpression(callback.node) && callback.node.name !== undefined && (await localKey(expr)) === (await localKey(callback.node.name))) return callback
      return await outer(expr)
    }
    if (ts.isPropertyAccessExpression(expr)) {
      const target = await alias(expr.expression)
      if (isRef(target)) {
        const entry = r.object(target)
        if (entry.fields.has(expr.name.text)) return entry.fields.get(expr.name.text)
        if (entry.bindings?.has(expr.name.text)) {
          const binding = entry.bindings.get(expr.name.text)!.value
          if (binding !== Uninitialized) return binding
        }
        if (entry.module === "process" && expr.name.text === "nextTick") return r.native("process", "nextTick")
      }
    }
    return reject()
  }
  const remember = (state: Path, value: string): string => {
    state.exact.push("SafeInteger(" + value + ")")
    return value
  }
  const update = async (state: Path, name: Identifier, op: string, value: string): Promise<{ before: string; after: string }> => {
    const key = await localKey(name)
    const before = state.locals.get(key)
    if (before === undefined || state.readOnly.has(key)) return reject()
    const after = remember(state, "(" + before + op + value + ")")
    state.locals.set(key, after)
    return { before, after }
  }

  const number = async (raw: Expression, state: Path): Promise<string> => {
    const expr = unwrapExpr(ts, raw)
    if (ts.isNumericLiteral(expr)) {
      const value = Number(expr.text)
      return Number.isSafeInteger(value) ? String(value) : reject()
    }
    if (ts.isIdentifier(expr)) {
      const local = state.locals.get(await localKey(expr))
      if (local !== undefined) return local
      const value = await outer(expr)
      return typeof value === "number" && Number.isSafeInteger(value) ? String(value) : reject()
    }
    if (ts.isPrefixUnaryExpression(expr) || ts.isPostfixUnaryExpression(expr)) {
      if (expr.operator === k.MinusToken) return remember(state, "(-" + (await number(expr.operand, state)) + ")")
      if ((expr.operator === k.PlusPlusToken || expr.operator === k.MinusMinusToken) && ts.isIdentifier(expr.operand)) {
        const changed = await update(state, expr.operand, expr.operator === k.PlusPlusToken ? "+" : "-", "1")
        return ts.isPostfixUnaryExpression(expr) ? changed.before : changed.after
      }
      return reject()
    }
    if (ts.isBinaryExpression(expr)) {
      const op = expr.operatorToken.kind
      if (op === k.PlusToken || op === k.MinusToken)
        return remember(state, "(" + (await number(expr.left, state)) + (op === k.PlusToken ? "+" : "-") + (await number(expr.right, state)) + ")")
      if (ts.isIdentifier(expr.left) && (op === k.EqualsToken || op === k.PlusEqualsToken || op === k.MinusEqualsToken)) {
        const key = await localKey(expr.left)
        const before = state.locals.get(key)
        if (before === undefined || state.readOnly.has(key)) return reject()
        const right = await number(expr.right, state)
        const after = op === k.EqualsToken ? right : remember(state, "(" + before + (op === k.PlusEqualsToken ? "+" : "-") + right + ")")
        state.locals.set(key, after)
        return after
      }
    }
    return reject()
  }

  const condition = async (raw: Expression, state: Path): Promise<string> => {
    const expr = unwrapExpr(ts, raw)
    if (expr.kind === k.TrueKeyword || expr.kind === k.FalseKeyword) return expr.kind === k.TrueKeyword ? "true" : "false"
    if (ts.isPrefixUnaryExpression(expr) && expr.operator === k.ExclamationToken) return "!(" + (await condition(expr.operand, state)) + ")"
    if (ts.isBinaryExpression(expr)) {
      const op = new Map([
        [k.LessThanToken, "<"],
        [k.LessThanEqualsToken, "<="],
        [k.GreaterThanToken, ">"],
        [k.GreaterThanEqualsToken, ">="],
        [k.EqualsEqualsEqualsToken, "=="],
        [k.ExclamationEqualsEqualsToken, "!="],
      ]).get(expr.operatorToken.kind)
      if (op !== undefined) return "(" + (await number(expr.left, state)) + op + (await number(expr.right, state)) + ")"
    }
    return "(" + (await number(expr, state)) + "!=0)"
  }

  const action = async (raw: Expression, state: Path): Promise<void> => {
    const expr = unwrapExpr(ts, raw)
    if (!ts.isCallExpression(expr)) {
      await number(expr, state)
      return
    }
    if (expr.questionDotToken !== undefined || state.successor !== undefined || expr.arguments.length !== 2) return reject()
    const api = await alias(expr.expression)
    const target = await alias(expr.arguments[0]!)
    if (api !== r.native("process", "nextTick") || !sameCallback(target, callback)) return reject()
    state.successor = await number(expr.arguments[1]!, state)
  }

  const statement = async (stmt: Statement, state: Path): Promise<Path[]> => {
    if (state.returned || ts.isEmptyStatement(stmt)) return [state]
    if (ts.isBlock(stmt)) return await statements(stmt.statements, [state])
    if (ts.isIfStatement(stmt)) {
      const test = await condition(stmt.expression, state)
      return [
        ...(await statement(stmt.thenStatement, fork(state, test))),
        ...(stmt.elseStatement === undefined ? [fork(state, "!(" + test + ")")] : await statement(stmt.elseStatement, fork(state, "!(" + test + ")"))),
      ]
    }
    if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (decl.initializer === undefined || !ts.isIdentifier(decl.name) || state.locals.has(await localKey(decl.name))) return reject()
        state.locals.set(await localKey(decl.name), await number(decl.initializer, state))
        if ((stmt.declarationList.flags & ts.NodeFlags.Const) !== 0) state.readOnly.add(await localKey(decl.name))
      }
    } else if (ts.isExpressionStatement(stmt)) await action(stmt.expression, state)
    else if (ts.isReturnStatement(stmt)) {
      if (stmt.expression !== undefined) await action(stmt.expression, state)
      state.returned = true
    } else return reject()
    return [state]
  }
  const statements = async (items: readonly Statement[], entry: readonly Path[]): Promise<Path[]> => {
    let paths = [...entry]
    for (const item of items) {
      if (paths.length > 32) return reject()
      paths = await flatMapAsync(paths, async (path) => await statement(item, path))
    }
    return paths
  }

  try {
    const state: Path = { guards: [], locals: new Map([[await localKey(parameter.name), "remaining"]]), exact: [], readOnly: new Set(), returned: false }
    const paths = ts.isBlock(body) ? await statements(body.statements, [state]) : (await action(body, state), [state])
    if (!paths.some((path) => path.successor !== undefined)) return false
    const implications = paths.map((path) => {
      const obligations = [...path.exact]
      if (path.successor !== undefined) obligations.push("TickRank(remaining," + path.successor + ")")
      return "(" + conjunction(path.guards) + " ==> " + conjunction(obligations) + ")"
    })
    const domain = "RankInput(remaining," + initial + ")"
    const proposition = "forall remaining: int {:trigger " + domain + "} :: " + domain + " ==> (" + conjunction(implications) + ")"
    for (const site of sites)
      r.observe(
        TICK,
        site,
        "next-tick queue ranking",
        "The pending next-tick callback releases the queue because every recursive tick decreases a nonnegative exact integer.",
        "The proposed next-tick ranking does not establish termination for all admitted callback states.",
        proposition,
        { callback: keyOf(callback.node), initial, paths: paths.map(({ guards, exact, successor }) => ({ guards, exact, successor })), model: "guarded exact-integer recurrence" },
        true
      )
    return true
  } catch (issue) {
    if (issue !== rejected) throw issue
    return false
  }
}

const sameCallback = (value: Value, expected: FunctionValue): boolean => value === expected
