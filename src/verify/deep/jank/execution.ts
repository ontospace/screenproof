import { flatMapAsync, forEachAsync, mapAsync, reduceAsync } from "../../../lang/ts/async"
import type { BindingName, ForInitializer, ParameterDeclaration, TypeNode } from "../../../lang/ts"
import { unwrapExpr, type TsNode, type TsSourceFile, type TsStatement } from "../../ast-utils"
import { allocateArray, arrayItem, arrayLength, expressionCut, iterable, readProperty } from "./execution-browser"
import { branch, capPaths, evaluate, invoke } from "./execution-expr"
import {
  callRef,
  cloneState,
  emit,
  fresh,
  initialState,
  isFunctionNode,
  isKind,
  isReference,
  issue,
  keyOf,
  strictEquals,
  symbolKey,
  truth,
  unknown,
  type ExecutionContext,
  type FunctionNode,
  type Path,
  type State,
  type Value,
} from "./execution-values"

export const MAX_PATHS = 128
const MAX_CALL_DEPTH = 12
const MAX_CONTROL_ITERATIONS = 128

const namedType = (type: TypeNode | undefined): string => type?.getText().split("<", 1)[0] ?? ""
const DOM_TYPE = /^(?:(?:HTML|SVG)\w*Element|Element|HTMLElement|Node|Document|Window|EventTarget|VisualViewport)$/
export const parameterValue = async (ctx: ExecutionContext, param: ParameterDeclaration): Promise<Value> => {
  const { ts } = ctx.program
  const id = await symbolKey(ctx, param.name, param.name.getText())
  const type = param.type
  if (type && ts.isArrayTypeNode(type)) {
    return { kind: "array", id, length: ctx.itemCount, itemKind: DOM_TYPE.test(namedType(type.elementType)) ? "dom" : "data", boundedArray: true }
  }
  const name = namedType(type)
  if (name === "Array" || name === "ReadonlyArray" || name === "NodeListOf" || name === "HTMLCollectionOf") {
    return {
      kind: "array",
      id,
      length: ctx.itemCount,
      itemKind: DOM_TYPE.test(namedType(type && ts.isTypeReferenceNode(type) ? type.typeArguments?.[0] : undefined)) ? "dom" : "data",
      boundedArray: true,
    }
  }
  if (name === "boolean" || name === "number" || name === "string") return unknown(id, name)
  if (DOM_TYPE.test(name)) return { kind: "dom", id }
  if (!type || name === "any" || name === "unknown") return { kind: "external", id }
  return unknown(id)
}

const bind = async (ctx: ExecutionContext, state: State, name: BindingName, value: Value): Promise<State[]> => {
  const { ts } = ctx.program
  if (ts.isIdentifier(name)) {
    state.env.set(await symbolKey(ctx, name, name.text), value)
    return [state]
  }
  return await reduceAsync(
    name.elements,
    async (states, element, i) =>
      await flatMapAsync(states, async (current) => {
        if (ts.isOmittedExpression(element)) return [current]
        if (element.dotDotDotToken) {
          issue(current, "Rest binding cannot be lowered.")
          return [current]
        }
        const rawName = element.propertyName ?? element.name!
        const keys = ts.isArrayBindingPattern(name)
          ? [{ state: current, value: String(i) }]
          : ts.isComputedPropertyName(rawName)
            ? await evaluate(ctx, current, rawName.expression)
            : [{ state: current, value: rawName.getText().replace(/^['"]|['"]$/g, "") }]
        return await flatMapAsync(keys, async (key) => {
          const property = keyOf(key.value)
          if (property === undefined) {
            issue(key.state, "Destructuring property key cannot be resolved.")
            return [key.state]
          }
          const entry = readProperty(ctx, key.state, element, value, property)
          const choices = entry === undefined && element.initializer ? await evaluate(ctx, key.state, element.initializer) : [{ state: key.state, value: entry }]
          return await flatMapAsync(choices, async (p) => await bind(ctx, p.state, element.name!, p.value))
        })
      }),
    [state]
  )
}

export const executeFunction = async (ctx: ExecutionContext, state: State, fn: Extract<Value, { kind: "function" }>, args: readonly Value[]): Promise<Path[]> => {
  const { ts } = ctx.program
  const node = fn.node
  if (state.active.length >= MAX_CALL_DEPTH || state.active.includes(node) || node.asteriskToken) {
    issue(state, "Recursive, generator, or deeply nested call cannot be expanded.")
    return [{ state, value: unknown(fresh(ctx, "call result"), "any", false, true) }]
  }
  const active = state.active
  state.active = [...active, node]
  const bound = await reduceAsync(
    node.parameters,
    async (states, parameter, index) =>
      await flatMapAsync(states, async (current) => {
        if (parameter.dotDotDotToken) return await bind(ctx, current, parameter.name, allocateArray(ctx, current, args.slice(index)))
        const input = args[index]
        const values = input === undefined && parameter.initializer ? await evaluate(ctx, current, parameter.initializer) : [{ state: current, value: input }]
        return await flatMapAsync(values, async (p) => await bind(ctx, p.state, parameter.name, p.value))
      }),
    [state]
  )
  const paths = await flatMapAsync(bound, async (s) =>
    ts.isBlock(node.body) ? (await statements(ctx, [s], node.body.statements)).map((p) => ({ state: p, value: p.value })) : await evaluate(ctx, s, node.body)
  )
  return paths.map((p) => {
    p.state.active = active
    if (p.state.completion === "return") {
      p.state.completion = "normal"
      p.state.value = undefined
    }
    return p
  })
}

const withLoop = (state: State, node: TsNode, index: number, symbolic: boolean): readonly State["loops"][number][] => {
  const previous = state.loops
  state.loops = [...previous, { node, index, symbolic }]
  emit(state, node, { kind: "iteration" })
  return previous
}

export const executeIterator = async (ctx: ExecutionContext, state: State, node: TsNode, callee: Extract<Value, { kind: "builtin" }>, args: readonly Value[]): Promise<Path[]> => {
  const receiver = callee.receiver
  const callback = args[0]
  if (!receiver || !isKind(callback, "function")) {
    issue(state, "Collection callback is unresolved.")
    return [{ state, value: undefined }]
  }
  if (receiver.boundedArray) state.cardinality = ctx.observedCardinality = true
  const length = arrayLength(state, receiver)
  const name = callee.api.slice(6)
  type IteratorPath = { readonly state: State; readonly values: readonly Value[]; readonly done: boolean; readonly result: Value }
  let paths: IteratorPath[] = [{ state, values: [], done: false, result: name === "every" ? true : name === "some" ? false : name === "findIndex" ? -1 : undefined }]
  let start = 0
  if (name === "reduce") {
    if (args.length > 1) paths = [{ state, values: [], done: false, result: args[1] }]
    else if (length > 0) {
      paths = [{ state, values: [], done: false, result: arrayItem(ctx, state, node, receiver, 0) }]
      start = 1
    } else state.completion = "throw"
  }
  for (let index = start; index < length; index++) {
    if (paths.every((p) => p.done || p.state.completion !== "normal")) break
    paths = capPaths(
      ctx,
      await flatMapAsync(paths, async (p) => {
        if (p.done || p.state.completion !== "normal" || expressionCut(ctx, p.state)) return [p]
        const previous = withLoop(p.state, node, index, receiver.boundedArray === true)
        const entry = arrayItem(ctx, p.state, node, receiver, index)
        const params = name === "reduce" ? [p.result, entry, index, receiver] : [entry, index, receiver]
        return (await invoke(ctx, p.state, node, callback, params)).flatMap((next) => {
          next.state.loops = previous
          if (name === "map") return [{ ...p, state: next.state, values: [...p.values, next.value] }]
          if (name === "flatMap") {
            const value = next.value
            const values =
              isReference(value) && value.kind === "array" ? Array.from({ length: arrayLength(next.state, value) }, (_, i) => arrayItem(ctx, next.state, node, value, i)) : [value]
            return [{ ...p, state: next.state, values: [...p.values, ...values] }]
          }
          if (name === "reduce") return [{ ...p, state: next.state, result: next.value }]
          if (name === "forEach") return [{ ...p, state: next.state }]
          return branch(next.state, truth(next.value)).map((b) => {
            if (name === "filter") return { ...p, state: b.state, values: b.answer ? [...p.values, entry] : p.values }
            if (name === "every") return { ...p, state: b.state, done: !b.answer, result: b.answer }
            if (name === "some") return { ...p, state: b.state, done: b.answer, result: b.answer }
            return { ...p, state: b.state, done: b.answer, result: b.answer ? (name === "find" ? entry : index) : p.result }
          })
        })
      })
    )
  }
  return paths.map((p) => ({ state: p.state, value: ["map", "flatMap", "filter"].includes(name) ? allocateArray(ctx, p.state, p.values) : p.result }))
}

const initialize = async (ctx: ExecutionContext, state: State, init: ForInitializer | undefined): Promise<State[]> => {
  if (!init) return [state]
  const { ts } = ctx.program
  if (!ts.isVariableDeclarationList(init)) return (await evaluate(ctx, state, init)).map((p) => p.state)
  return await reduceAsync(
    init.declarations,
    async (states, decl) =>
      await flatMapAsync(states, async (current) => {
        if (current.completion !== "normal") return [current]
        const initValues = decl.initializer ? await evaluate(ctx, current, decl.initializer) : [{ state: current, value: undefined }]
        return await flatMapAsync(initValues, async (p) => await bind(ctx, p.state, decl.name, p.value))
      }),
    [state]
  )
}

const loopAction = (state: State, label: string | undefined): "next" | "exit" => {
  if (state.completion === "normal") return "next"
  if ((state.completion === "break" || state.completion === "continue") && (state.label === undefined || state.label === label)) {
    const next = state.completion === "continue"
    state.completion = "normal"
    state.label = undefined
    return next ? "next" : "exit"
  }
  return "exit"
}

const iterableLoop = async (
  ctx: ExecutionContext,
  state: State,
  node: import("../../../lang/ts").ForOfStatement | import("../../../lang/ts").ForInStatement,
  label: string | undefined
): Promise<State[]> => {
  const { ts } = ctx.program
  return await flatMapAsync(await evaluate(ctx, state, node.expression), async (p) => {
    const forIn = ts.isForInStatement(node)
    const keys = forIn && isReference(p.value) && p.value.kind === "object" ? [...(p.state.heap.get(p.value.id)?.keys() ?? [])] : undefined
    const collection = forIn ? undefined : iterable(ctx, p.value)
    if ((!collection && !keys) || !ts.isVariableDeclarationList(node.initializer)) {
      issue(p.state, "Loop iterable or assignment target cannot be resolved.")
      return [p.state]
    }
    if (typeof collection === "object" && collection.boundedArray) p.state.cardinality = ctx.observedCardinality = true
    const decl = node.initializer.declarations[0]
    if (!decl) return [p.state]
    let active = [p.state]
    const exited: State[] = []
    for (let index = 0; active.length > 0; index++) {
      const nextStates: State[] = []
      for (const current of active) {
        if (index >= (keys?.length ?? arrayLength(current, collection!)) || expressionCut(ctx, current)) {
          exited.push(current)
          continue
        }
        const previous = withLoop(current, node, index, typeof collection === "object" && collection.boundedArray === true)
        if (ts.isForOfStatement(node) && node.awaitModifier) emit(current, node, { kind: "yield", mayRunTask: true, ambient: cloneState(current) })
        const value = keys ? keys[index] : arrayItem(ctx, current, node, collection!, index)
        const paths = await flatMapAsync(await bind(ctx, current, decl.name, value), async (s) => await statement(ctx, s, node.statement))
        for (const s of paths) {
          s.loops = previous
          if (loopAction(s, label) === "next") nextStates.push(s)
          else exited.push(s)
        }
      }
      active = capPaths(ctx, nextStates)
    }
    return capPaths(ctx, exited)
  })
}

const conditionalLoop = async (
  ctx: ExecutionContext,
  state: State,
  node: import("../../../lang/ts").ForStatement | import("../../../lang/ts").WhileStatement | import("../../../lang/ts").DoStatement,
  label: string | undefined
): Promise<State[]> => {
  const { ts } = ctx.program
  let active = await initialize(ctx, state, ts.isForStatement(node) ? node.initializer : undefined)
  const guard = ts.isForStatement(node) ? node.condition : node.expression
  const exited: State[] = []
  for (let index = 0; active.length > 0; index++) {
    const nextStates: State[] = []
    for (const current of active) {
      const previous = current.loops
      current.loops = [...previous, { node, index, symbolic: false }]
      const conditions =
        guard && !(ts.isDoStatement(node) && index === 0)
          ? (await evaluate(ctx, current, guard)).flatMap((p) => (p.state.completion === "normal" ? branch(p.state, truth(p.value)) : [{ state: p.state, answer: false }]))
          : [{ state: current, answer: true }]
      for (const condition of conditions) {
        if (!condition.answer || index >= MAX_CONTROL_ITERATIONS) {
          condition.state.loops = previous
          if (condition.answer) issue(condition.state, `Loop reached the ${MAX_CONTROL_ITERATIONS}-iteration control bound.`)
          exited.push(condition.state)
          continue
        }
        emit(condition.state, node, { kind: "iteration" })
        for (const path of await statement(ctx, condition.state, node.statement)) {
          const action = loopAction(path, label)
          const posts = action === "next" && ts.isForStatement(node) && node.incrementor ? (await evaluate(ctx, path, node.incrementor)).map((p) => p.state) : [path]
          for (const post of posts) {
            post.loops = previous
            if (action === "exit" || post.completion !== "normal") exited.push(post)
            else nextStates.push(post)
          }
        }
      }
    }
    active = capPaths(ctx, nextStates)
  }
  return capPaths(ctx, exited)
}

const switchStatement = async (ctx: ExecutionContext, state: State, node: import("../../../lang/ts").SwitchStatement): Promise<State[]> => {
  const { ts } = ctx.program
  const clauses = node.caseBlock.clauses
  return await flatMapAsync(await evaluate(ctx, state, node.expression), async (discriminant) => {
    const matches: { state: State; start: number }[] = []
    let unmatched = [discriminant.state]
    let defaultIndex = clauses.length
    await forEachAsync(clauses, async (clause, i) => {
      if (ts.isDefaultClause(clause)) {
        defaultIndex = i
        return
      }
      unmatched = capPaths(
        ctx,
        await flatMapAsync(unmatched, async (s) =>
          (await evaluate(ctx, s, clause.expression)).flatMap((p) =>
            branch(p.state, truth(strictEquals(discriminant.value, p.value))).flatMap((b) => {
              if (b.answer) {
                matches.push({ state: b.state, start: i })
                return []
              }
              return [b.state]
            })
          )
        )
      )
    })
    matches.push(...unmatched.map((s) => ({ state: s, start: defaultIndex })))
    return capPaths(
      ctx,
      await flatMapAsync(matches, async (m) =>
        (
          await statements(
            ctx,
            [m.state],
            clauses.slice(m.start).flatMap((clause) => [...clause.statements])
          )
        ).map((s) => {
          if (s.completion === "break" && s.label === undefined) s.completion = "normal"
          return s
        })
      )
    )
  })
}

const statement = async (ctx: ExecutionContext, state: State, node: TsStatement, label?: string): Promise<State[]> => {
  if (state.completion !== "normal" || expressionCut(ctx, state)) return [state]
  const { ts } = ctx.program
  if (ts.isBlock(node)) return await statements(ctx, [state], node.statements)
  if (ts.isVariableStatement(node)) return await initialize(ctx, state, node.declarationList)
  if (ts.isExpressionStatement(node)) return (await evaluate(ctx, state, node.expression)).map((p) => p.state)
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    const paths = node.expression ? await evaluate(ctx, state, node.expression) : [{ state, value: undefined }]
    return paths.map((p) => {
      if (p.state.completion === "normal") {
        p.state.completion = ts.isReturnStatement(node) ? "return" : "throw"
        p.state.value = p.value
      }
      return p.state
    })
  }
  if (ts.isIfStatement(node)) {
    return capPaths(
      ctx,
      await flatMapAsync(
        await evaluate(ctx, state, node.expression),
        async (p) =>
          await flatMapAsync(branch(p.state, truth(p.value)), async (b) => {
            const target = b.answer ? node.thenStatement : node.elseStatement
            return target === undefined ? [b.state] : await statement(ctx, b.state, target)
          })
      )
    )
  }
  if (ts.isForOfStatement(node) || ts.isForInStatement(node)) return await iterableLoop(ctx, state, node, label)
  if (ts.isForStatement(node) || ts.isWhileStatement(node) || ts.isDoStatement(node)) return await conditionalLoop(ctx, state, node, label)
  if (ts.isSwitchStatement(node)) return await switchStatement(ctx, state, node)
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
    state.completion = ts.isBreakStatement(node) ? "break" : "continue"
    state.label = node.label?.text
    return [state]
  }
  if (ts.isLabeledStatement(node)) {
    return (await statement(ctx, state, node.statement, node.label.text)).map((p) => {
      if (p.completion === "break" && node.label.text === p.label) {
        p.completion = "normal"
        p.label = undefined
      }
      return p
    })
  }
  if (ts.isTryStatement(node)) {
    const paths = await flatMapAsync(await statement(ctx, state, node.tryBlock), async (p) => {
      if (p.completion !== "throw" || !node.catchClause) return [p]
      p.completion = "normal"
      const name = node.catchClause.variableDeclaration?.name
      const bound = name ? await bind(ctx, p, name, p.value) : [p]
      return await flatMapAsync(bound, async (s) => await statement(ctx, s, node.catchClause!.block))
    })
    if (!node.finallyBlock) return paths
    return await flatMapAsync(paths, async (p) => {
      const { completion, label: savedLabel, value } = p
      p.completion = "normal"
      return (await statement(ctx, p, node.finallyBlock!)).map((next) => {
        if (next.completion === "normal") {
          next.completion = completion
          next.label = savedLabel
          next.value = value
        }
        return next
      })
    })
  }
  if (ts.isExportAssignment(node)) return (await evaluate(ctx, state, node.expression)).map((p) => p.state)
  if (
    ts.isImportDeclaration(node) ||
    ts.isExportDeclaration(node) ||
    ts.isFunctionDeclaration(node) ||
    ts.isInterfaceDeclaration(node) ||
    ts.isTypeAliasDeclaration(node) ||
    ts.isEmptyStatement(node)
  )
    return [state]
  issue(state, `Statement ${ts.SyntaxKind[node.kind]} cannot be lowered.`)
  return [state]
}

const statements = async (ctx: ExecutionContext, initial: State[], body: readonly TsStatement[]): Promise<State[]> => {
  return await reduceAsync(body, async (states, node) => capPaths(ctx, await flatMapAsync(states, async (s) => await statement(ctx, s, node))), initial)
}

export const executeRoots = async (
  ctx: ExecutionContext,
  files: readonly TsSourceFile[],
  rootFiles: readonly TsSourceFile[] = files,
  selected?: ReadonlySet<TsStatement>
): Promise<State[]> => {
  const { ts } = ctx.program
  const needed = (file: TsSourceFile) => (selected ? file.statements.filter((node) => selected.has(node)) : file.statements)
  const base = await reduceAsync(files, async (states, file) => await statements(ctx, states, needed(file)), [initialState()])
  const roots = rootFiles.flatMap((file) =>
    needed(file).flatMap<FunctionNode>((s) => {
      if (isFunctionNode(ctx.program, s)) return [s]
      if (ts.isVariableStatement(s))
        return s.declarationList.declarations.flatMap((d) => {
          const value = d.initializer ? unwrapExpr(ts, d.initializer) : undefined
          return value && isFunctionNode(ctx.program, value) ? [value] : []
        })
      return []
    })
  )
  const out = [...base]
  for (const root of roots) {
    for (const ambient of base) {
      if (out.length >= ctx.maxPaths) {
        ctx.truncated = true
        return out.slice(0, ctx.maxPaths)
      }
      if (ambient.completion !== "normal") continue
      const s = cloneState(ambient)
      s.completion = "normal"
      s.value = undefined
      s.effects = []
      s.facts = []
      s.issues = []
      s.steps = 0
      out.push(
        ...(await executeFunction(ctx, s, callRef(root), await mapAsync(root.parameters, async (p) => await parameterValue(ctx, p)))).map((p) => {
          p.state.value = p.value
          return p.state
        })
      )
    }
  }
  return capPaths(ctx, out)
}
