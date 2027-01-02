import { flatMapAsync } from "../../lang/ts/async"
import { observe, chain, done, fork, gap, literal, opaque, sequence, UNDEFINED, type FnValue, type Frame, type Outcome, type RunState, type Runtime, type Value } from "./model"
import type * as TypeScript from "../../lang/ts"
import { unwrapExpr, type TsNode, type TsStatement } from "../ast-utils"
import { arrayValue, heapAlloc, knownArray, lexicalFrame, memberKey, nextLexical, readMember, writeMember, writeName } from "./bindings"
import { evaluate } from "./expressions"
import { moduleDefaultKey } from "./imports"
import { delayedInput, promisePossibilities, settle } from "./promises"
import { calc, choose, concrete, truth } from "./values"

type Control = { readonly kind: "next" } | { readonly kind: "return"; readonly value: Value } | { readonly kind: "break" | "continue"; readonly label?: string }

const NEXT: Control = { kind: "next" }
const LOOP_LIMIT = 24
const PATH_LIMIT = 160
const CALL_LIMIT = 20

export const limitPaths = <T>(paths: readonly Outcome<T>[], n: TsNode): readonly Outcome<T>[] => {
  if (paths.length <= PATH_LIMIT) return paths
  // Depth-first expansion can spend the entire budget inside the first
  // mapper callback. Keep short paths (including the empty traversal) in
  // contention, without treating a truncated exploration as exhaustive.
  const kept = [...paths].sort((a, b) => a.state.choices.size - b.state.choices.size).slice(0, PATH_LIMIT)
  for (const path of kept) {
    path.state.pathLimitReached = true
    gap(path.state, n, `path limit exceeded (${PATH_LIMIT})`)
  }
  return kept
}

export const bindPattern = async (rt: Runtime, s: RunState, frame: Frame, pattern: TypeScript.BindingName, v: Value): Promise<readonly Outcome<void>[]> => {
  const { ts } = rt.program
  if (ts.isIdentifier(pattern)) {
    const value = v.kind === "atom" && v.origin === "reactive" && rt.program.ts.isBindingElement(pattern.parent) ? { ...v, label: pattern.text } : v
    if (value.kind === "state-read" && (value.path?.length ?? 0) === 0 && !s.stateLabels.has(value.slot)) s.stateLabels.set(value.slot, pattern.text)
    await writeName(rt, s, frame, pattern, value)
    return done(s, undefined)
  }
  return await chain(
    await sequence(s, [...pattern.elements], async (state, el, index) => {
      if (ts.isOmittedExpression(el)) return done(state, undefined)
      const subject = concrete(v)
      const key = ts.isArrayBindingPattern(pattern)
        ? String(index)
        : memberKey(rt, el.propertyName ?? (ts.isIdentifier(el.name!) ? el.name! : (el.name!.getChildAt(0) as TypeScript.PropertyName)))
      let value: Value
      if (el.dotDotDotToken !== undefined) {
        const array = knownArray(state, subject)
        if (key !== undefined && array !== undefined) value = arrayValue(state, array.slice(index))
        else {
          gap(state, el, "object or dynamic destructuring rest")
          value = opaque(state, el)
        }
      } else if (key === undefined || (subject.kind === "literal" && (subject.value === null || subject.value === undefined))) {
        gap(state, el, "destructuring property is unavailable")
        value = opaque(state, el)
      } else value = await readMember(rt, state, subject, key, el.name!)

      if (el.initializer !== undefined) {
        const initializer = el.initializer
        return await chain(choose(state, calc("===", value, UNDEFINED)), async (b, useDefault) =>
          useDefault
            ? await chain(await evaluate(rt, b, frame, initializer), async (next, fallback) => await bindPattern(rt, next, frame, el.name!, fallback))
            : await bindPattern(rt, b, frame, el.name!, value)
        )
      }
      return await bindPattern(rt, state, frame, el.name!, value)
    }),
    async (out) => done(out, undefined)
  )
}

export const executeFunction = async (rt: Runtime, s: RunState, fn: FnValue, args: readonly Value[], site?: TsNode, depth = 0): Promise<readonly Outcome<Value>[]> => {
  const n = fn.node
  if (depth > CALL_LIMIT || s.fuel-- <= 0) {
    gap(s, n, "call or step limit exceeded")
    return done(s, opaque(s, n))
  }
  const frame: Frame = { id: s.nextId++, fn: n, outer: fn.outer, depth, ...(site !== undefined ? { site } : {}) }
  return await chain(
    await sequence(s, [...n.parameters], async (state, p, i) => {
      const arg = p.dotDotDotToken === undefined ? (args[i] ?? UNDEFINED) : arrayValue(state, args.slice(i))
      const init = p.initializer
      if (init === undefined) return await bindPattern(rt, state, frame, p.name, arg)
      return await chain(choose(state, calc("===", arg, UNDEFINED)), async (b, useDefault) =>
        useDefault
          ? await chain(await evaluate(rt, b, frame, init), async (next, value) => await bindPattern(rt, next, frame, p.name, value))
          : await bindPattern(rt, b, frame, p.name, arg)
      )
    }),
    async (state) => {
      if (n.body === undefined) {
        gap(state, n, "callable body is unavailable")
        return done(state, opaque(state, n))
      }
      if (!rt.program.ts.isBlock(n.body)) return await evaluate(rt, state, frame, n.body)
      return await chain(await executeStatements(rt, state, frame, n.body.statements), async (out, ctl) => done(out, ctl.kind === "return" ? ctl.value : UNDEFINED))
    }
  )
}

const declarations = async (rt: Runtime, s: RunState, frame: Frame, list: TypeScript.VariableDeclarationList): Promise<readonly Outcome<Control>[]> =>
  await chain(
    await sequence(
      s,
      [...list.declarations],
      async (state, d) =>
        await chain(
          d.initializer === undefined ? done(state, UNDEFINED) : await evaluate(rt, state, frame, d.initializer),
          async (next, v) => await bindPattern(rt, next, frame, d.name, v)
        )
    ),
    async (out) => done(out, NEXT)
  )

const loopLimit = (s: RunState, n: TsNode): readonly Outcome<Control>[] => {
  gap(s, n, `loop iteration limit exceeded (${LOOP_LIMIT})`)
  return done(s, NEXT)
}
const matchesLabel = (ctl: Control, label: string | undefined): boolean => (ctl.kind === "break" || ctl.kind === "continue") && (ctl.label === undefined || ctl.label === label)

const executeLoop = async (
  rt: Runtime,
  s: RunState,
  frame: Frame,
  n: TypeScript.ForStatement | TypeScript.WhileStatement | TypeScript.DoStatement,
  label?: string
): Promise<readonly Outcome<Control>[]> => {
  const { ts } = rt.program
  const init = ts.isForStatement(n) ? n.initializer : undefined
  const test = ts.isForStatement(n) ? n.condition : n.expression
  const increment = ts.isForStatement(n) ? n.incrementor : undefined
  const forNames = init !== undefined && ts.isVariableDeclarationList(init) && (init.flags & ts.NodeFlags.BlockScoped) !== 0 ? init.declarations.map((d) => d.name) : []
  const initial = await lexicalFrame(rt, s, frame, forNames)
  const step = async (state: RunState, iteration: number, current: Frame): Promise<readonly Outcome<Control>[]> => {
    if (iteration >= LOOP_LIMIT) return loopLimit(state, n)
    const control = (ts.isDoStatement(n) && iteration === 0) || test === undefined ? done(state, literal(true)) : await evaluate(rt, state, current, test)
    return await chain(
      control,
      async (a, cond) =>
        await chain(choose(a, cond), async (b, include) => {
          if (!include) return done(b, NEXT)
          return await chain(await executeStatement(rt, b, current, n.statement), async (c, ctl) => {
            if (matchesLabel(ctl, label) && ctl.kind === "break") return done(c, NEXT)
            if (ctl.kind !== "next" && !matchesLabel(ctl, label)) return done(c, ctl)
            const next = forNames.length === 0 ? current : nextLexical(c, current)
            return await chain(increment === undefined ? done(c, UNDEFINED) : await evaluate(rt, c, next, increment), async (d) => await step(d, iteration + 1, next))
          })
        })
    )
  }
  if (init === undefined) return await step(s, 0, initial)
  return ts.isVariableDeclarationList(init)
    ? await chain(await declarations(rt, s, initial, init), async (a) => await step(a, 0, initial))
    : await chain(await evaluate(rt, s, initial, init), async (a) => await step(a, 0, initial))
}

const executeForOf = async (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.ForOfStatement, label?: string): Promise<readonly Outcome<Control>[]> =>
  await chain(await evaluate(rt, s, frame, n.expression), async (a, subject) => {
    const normal = knownArray(a, subject)
    const arr = normal ?? rt.adapter?.iterate?.(a, subject, n)
    if (arr === undefined || n.awaitModifier !== undefined) {
      gap(a, n, "for-of over an unresolved or asynchronous iterator")
      return done(a, NEXT)
    }
    const init = n.initializer
    if (!rt.program.ts.isVariableDeclarationList(init) || init.declarations[0] === undefined) {
      gap(a, n, "for-of assignment target is not modeled")
      return done(a, NEXT)
    }
    const pattern = init.declarations[0].name
    const step = async (state: RunState, index: number): Promise<readonly Outcome<Control>[]> => {
      if (normal === undefined) {
        const current = rt.adapter?.iterate?.(state, subject, n)
        if (current?.length !== arr.length || current.some((value, i) => value !== arr[i])) {
          gap(state, n, "for-of changed its modeled iterator during iteration")
          return done(state, NEXT)
        }
      }
      if (index === arr.length) return done(state, NEXT)
      const iteration = (init.flags & rt.program.ts.NodeFlags.BlockScoped) === 0 ? frame : await lexicalFrame(rt, state, frame, [pattern])
      return await chain(
        await bindPattern(rt, state, iteration, pattern, arr[index]!),
        async (b) =>
          await chain(await executeStatement(rt, b, iteration, n.statement), async (c, ctl) => {
            if (ctl.kind === "break" && matchesLabel(ctl, label)) return done(c, NEXT)
            return ctl.kind === "next" || matchesLabel(ctl, label) ? await step(c, index + 1) : done(c, ctl)
          })
      )
    }
    return await step(a, 0)
  })

const executeSwitch = async (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.SwitchStatement, label?: string): Promise<readonly Outcome<Control>[]> =>
  await chain(await evaluate(rt, s, frame, n.expression), async (a, subject) => {
    const clauses = n.caseBlock.clauses
    const { ts } = rt.program
    const defaultIndex = clauses.findIndex((c) => ts.isDefaultClause(c))
    const executeFrom = async (state: RunState, index: number): Promise<readonly Outcome<Control>[]> => {
      const clause = clauses[index]
      if (clause === undefined) return done(state, NEXT)
      return await chain(await executeStatements(rt, state, frame, clause.statements), async (b, ctl) => {
        if (ctl.kind === "break" && matchesLabel(ctl, label)) return done(b, NEXT)
        return ctl.kind === "next" ? await executeFrom(b, index + 1) : done(b, ctl)
      })
    }
    const select = async (state: RunState, index: number): Promise<readonly Outcome<Control>[]> => {
      const clause = clauses[index]
      if (clause === undefined) return defaultIndex === -1 ? done(state, NEXT) : await executeFrom(state, defaultIndex)
      if (ts.isDefaultClause(clause)) return await select(state, index + 1)
      return await chain(
        await evaluate(rt, state, frame, clause.expression),
        async (b, key) => await chain(choose(b, calc("===", subject, key)), async (c, matches) => (matches ? await executeFrom(c, index) : await select(c, index + 1)))
      )
    }
    return await select(a, 0)
  })

const executeTry = async (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.TryStatement): Promise<readonly Outcome<Control>[]> => {
  const recover = async (result: Outcome<Control>): Promise<readonly Outcome<Control>[]> => {
    if (result.kind === "await") return [{ ...result, resume: async (a, rejected, resolved) => await flatMapAsync(await result.resume(a, rejected, resolved), recover) }]
    if (result.kind !== "throw" || n.catchClause === undefined) return [result]
    const { block, variableDeclaration } = n.catchClause
    const a = result.state
    return variableDeclaration === undefined
      ? await executeStatements(rt, a, frame, block.statements)
      : await chain(await bindPattern(rt, a, frame, variableDeclaration.name, result.value), async (b) => await executeStatements(rt, b, frame, block.statements))
  }
  const cleanupFlow = async (result: Outcome<Control>): Promise<readonly Outcome<Control>[]> => {
    if (n.finallyBlock === undefined) return [result]
    if (result.kind === "await") return [{ ...result, resume: async (a, rejected, resolved) => await flatMapAsync(await result.resume(a, rejected, resolved), cleanupFlow) }]
    return await chain(await executeStatements(rt, result.state, frame, n.finallyBlock.statements), async (a, ctl) =>
      ctl.kind === "next" ? [{ ...result, state: a }] : done(a, ctl)
    )
  }
  return await flatMapAsync(await flatMapAsync(await executeStatements(rt, s, frame, n.tryBlock.statements), recover), cleanupFlow)
}

// A regular TypeScript enum creates one mutable object at declaration
// time. Numeric members also assign E[value] = name, in declaration order.
// Run computed initializers through the same evaluator as other statements.
const executeEnum = async (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.EnumDeclaration): Promise<readonly Outcome<Control>[]> => {
  const { ts } = rt.program
  if (n.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return done(s, NEXT)
  const symbol = await rt.program.symbolOf(n.name)
  if (symbol?.declarations?.length !== 1 || n.modifiers?.some((m) => m.kind === ts.SyntaxKind.ConstKeyword)) {
    gap(s, n, "merged or erased enum has no unique runtime representation")
    return done(s, NEXT)
  }
  const obj = heapAlloc(s, "object")
  await writeName(rt, s, frame, n.name, obj)
  let states = done(s, NEXT)
  for (const member of n.members) {
    const name = memberKey(rt, member.name)
    if (name === undefined || name === "__proto__") {
      for (const path of states) gap(path.state, member, "enum key requires a dynamic property definition")
      return states
    }
    const constant = await rt.program.checker.getConstantValue(member)
    states = limitPaths(
      await chain(states, async (a) => {
        const values =
          constant !== undefined
            ? done<Value>(a, literal(constant))
            : member.initializer
              ? await evaluate(rt, a, frame, member.initializer)
              : done<Value>(a, opaque(a, member, "enum value"))
        return await chain(values, async (b, v) => {
          const value = concrete(v)
          writeMember(b, obj, name, value, member)
          if (value.kind === "literal" && typeof value.value === "number") writeMember(b, obj, String(value.value), literal(name), member)
          else if (value.kind !== "literal" || typeof value.value !== "string" || constant === undefined) gap(b, member, "enum reverse mapping is unresolved")
          return done(b, NEXT)
        })
      }),
      member
    )
  }
  return states
}

const executeStatement = async (rt: Runtime, s: RunState, frame: Frame, n: TsStatement, label?: string): Promise<readonly Outcome<Control>[]> => {
  const { ts } = rt.program
  if (s.fuel-- <= 0) {
    gap(s, n, "execution step limit exceeded")
    return done(s, NEXT)
  }
  if (ts.isBlock(n)) {
    const names = n.statements.flatMap((st) =>
      ts.isVariableStatement(st) && (st.declarationList.flags & ts.NodeFlags.BlockScoped) !== 0 ? st.declarationList.declarations.map((d) => d.name) : []
    )
    return await executeStatements(rt, s, await lexicalFrame(rt, s, frame, names), n.statements)
  }
  if (ts.isEnumDeclaration(n)) return await executeEnum(rt, s, frame, n)
  if (ts.isVariableStatement(n)) {
    if (n.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return done(s, NEXT)
    return await declarations(rt, s, frame, n.declarationList)
  }
  if (ts.isExpressionStatement(n)) return await chain(await evaluate(rt, s, frame, n.expression), async (a) => done(a, NEXT))
  if (ts.isIfStatement(n))
    return await chain(
      await evaluate(rt, s, frame, n.expression),
      async (a, cond) =>
        await chain(choose(a, cond), async (b, take) => {
          observe(b, n, "control", [truth(cond)])
          const selected = take
            ? await executeStatement(rt, b, frame, n.thenStatement)
            : n.elseStatement === undefined
              ? done(b, NEXT)
              : await executeStatement(rt, b, frame, n.elseStatement)
          return await chain(selected, async (next, ctl) => {
            next.contextControls = new Set()
            return done(next, ctl)
          })
        })
    )
  if (ts.isReturnStatement(n)) {
    const project = rt.adapter?.projectReturns
    const before = project && s.phase === "render" && frame.depth === 0 && frame.fn === rt.component.fn && n.parent === frame.fn.body ? fork(s) : undefined
    const paths = n.expression === undefined ? done(s, UNDEFINED) : await evaluate(rt, s, frame, n.expression)
    const results = before && project && paths.length >= PATH_LIMIT ? project(before, paths) : paths
    return await chain(results, async (a, value) => done(a, { kind: "return", value }))
  }
  if (ts.isThrowStatement(n))
    return await chain(await evaluate(rt, s, frame, n.expression), async (a, value): Promise<readonly Outcome<Control>[]> => [{ kind: "throw", state: a, value }])
  if (ts.isLabeledStatement(n))
    return await chain(await executeStatement(rt, s, frame, n.statement, n.label.text), async (a, ctl) => done(a, ctl.kind === "break" && ctl.label === n.label.text ? NEXT : ctl))
  if (ts.isBreakStatement(n) || ts.isContinueStatement(n))
    return done(s, {
      kind: ts.isBreakStatement(n) ? "break" : "continue",
      ...(n.label !== undefined ? { label: n.label.text } : {}),
    })
  if (ts.isForStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n)) return await executeLoop(rt, s, frame, n, label)
  if (ts.isForOfStatement(n)) return await executeForOf(rt, s, frame, n, label)
  if (ts.isSwitchStatement(n)) return await executeSwitch(rt, s, frame, n, label)
  if (ts.isTryStatement(n)) return await executeTry(rt, s, frame, n)
  if (ts.isExportAssignment(n))
    return await chain(await evaluate(rt, s, frame, unwrapExpr(ts, n.expression)), async (a, value) => {
      a.env.set(moduleDefaultKey(n.getSourceFile().fileName), value)
      return done(a, NEXT)
    })
  if (
    ts.isEmptyStatement(n) ||
    ts.isFunctionDeclaration(n) ||
    ts.isInterfaceDeclaration(n) ||
    ts.isTypeAliasDeclaration(n) ||
    ts.isImportDeclaration(n) ||
    ts.isExportDeclaration(n) ||
    ts.isImportEqualsDeclaration(n)
  )
    return done(s, NEXT)
  gap(s, n, `statement ${ts.SyntaxKind[n.kind]} has no React execution model`)
  return done(s, NEXT)
}

export const executeStatements = async (rt: Runtime, s: RunState, frame: Frame, statements: readonly TsStatement[]): Promise<readonly Outcome<Control>[]> => {
  let paths: readonly Outcome<Control>[] = done(s, NEXT)
  for (const statement of statements)
    paths = limitPaths(await chain(paths, async (a, ctl) => (ctl.kind === "next" ? await executeStatement(rt, a, frame, statement) : done(a, ctl))), statement)
  return paths
}

export const scheduleAwait = (state: RunState, suspended: Extract<Outcome<Value>, { kind: "await" }>, resultPromise?: string): void => {
  const { promise } = suspended
  const waitsFor = promise.kind === "promise" && promise.pending === true ? promise.id : undefined
  state.deferred.push({
    node: suspended.node,
    description: "await",
    ...delayedInput(state, promise),
    causal: true,
    ...(state.effectOwner !== undefined ? { owner: state.effectOwner } : {}),
    ...(state.transitionOrigin === undefined ? {} : { transitionOrigin: state.transitionOrigin }),
    ...(waitsFor !== undefined ? { waitsFor } : {}),
    run: async (s) =>
      await chain(promisePossibilities(s, suspended.node, promise), async (ready, resolution) =>
        (await suspended.resume(ready, resolution.kind === "rejected", resolution.value)).flatMap((out) => {
          if (out.kind === "await") {
            scheduleAwait(out.state, out, resultPromise)
            return done(out.state, UNDEFINED)
          }
          if (resultPromise === undefined) return [out]
          settle(out.state, resultPromise, { kind: out.kind === "throw" ? "rejected" : "fulfilled", value: out.value })
          return done(out.state, UNDEFINED)
        })
      ),
  })
}

export const awaitValue = (s: RunState, n: TsNode, value: Value): readonly Outcome<Value>[] => [
  {
    kind: "await",
    state: s,
    node: n,
    promise: value,
    resume: async (next, rejected, resolved) => {
      return rejected
        ? [{ kind: "throw", state: next, value: resolved ?? opaque(next, n, "promise rejection") }]
        : done(next, resolved ?? (value.kind === "promise" ? value.result : value))
    },
  },
]
