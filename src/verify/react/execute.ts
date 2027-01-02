import { observe } from "./model"
import type * as TypeScript from "typescript"
import { unwrapExpr, type TsNode, type TsStatement } from "../ast-utils"
import { arrayValue, knownArray, lexicalFrame, memberKey, nextLexical, readMember, writeName } from "./bindings"
import { evaluate } from "./expressions"
import { moduleDefaultKey } from "./imports"
import { delayedInput, promisePossibilities, settle } from "./promises"
import { chain, done, fork, gap, literal, opaque, sequence, UNDEFINED, type FnValue, type Frame, type Outcome, type RunState, type Runtime, type Value } from "./model"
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

export const bindPattern = (rt: Runtime, s: RunState, frame: Frame, pattern: TypeScript.BindingName, v: Value): readonly Outcome<void>[] => {
  const { ts } = rt.program
  if (ts.isIdentifier(pattern)) {
    const value = v.kind === "atom" && v.origin === "reactive" && rt.program.ts.isBindingElement(pattern.parent) ? { ...v, label: pattern.text } : v
    if (value.kind === "state-read" && (value.path?.length ?? 0) === 0 && !s.stateLabels.has(value.slot)) s.stateLabels.set(value.slot, pattern.text)
    writeName(rt, s, frame, pattern, value)
    return done(s, undefined)
  }
  return chain(
    sequence(s, [...pattern.elements], (state, el, index) => {
      if (ts.isOmittedExpression(el)) return done(state, undefined)
      const subject = concrete(v)
      const key = ts.isArrayBindingPattern(pattern)
        ? String(index)
        : memberKey(rt, el.propertyName ?? (ts.isIdentifier(el.name) ? el.name : (el.name.getChildAt(0) as TypeScript.PropertyName)))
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
      } else value = readMember(rt, state, subject, key, el.name)

      if (el.initializer !== undefined) {
        const initializer = el.initializer
        return chain(choose(state, calc("===", value, UNDEFINED)), (b, useDefault) =>
          useDefault ? chain(evaluate(rt, b, frame, initializer), (next, fallback) => bindPattern(rt, next, frame, el.name, fallback)) : bindPattern(rt, b, frame, el.name, value)
        )
      }
      return bindPattern(rt, state, frame, el.name, value)
    }),
    (out) => done(out, undefined)
  )
}

export const executeFunction = (rt: Runtime, s: RunState, fn: FnValue, args: readonly Value[], site?: TsNode, depth = 0): readonly Outcome<Value>[] => {
  const n = fn.node
  if (depth > CALL_LIMIT || s.fuel-- <= 0) {
    gap(s, n, "call or step limit exceeded")
    return done(s, opaque(s, n))
  }
  const frame: Frame = { id: s.nextId++, fn: n, outer: fn.outer, depth, ...(site !== undefined ? { site } : {}) }
  return chain(
    sequence(s, [...n.parameters], (state, p, i) => {
      const arg = p.dotDotDotToken === undefined ? (args[i] ?? UNDEFINED) : arrayValue(state, args.slice(i))
      const init = p.initializer
      if (init === undefined) return bindPattern(rt, state, frame, p.name, arg)
      return chain(choose(state, calc("===", arg, UNDEFINED)), (b, useDefault) =>
        useDefault ? chain(evaluate(rt, b, frame, init), (next, value) => bindPattern(rt, next, frame, p.name, value)) : bindPattern(rt, b, frame, p.name, arg)
      )
    }),
    (state) => {
      if (n.body === undefined) {
        gap(state, n, "callable body is unavailable")
        return done(state, opaque(state, n))
      }
      if (!rt.program.ts.isBlock(n.body)) return evaluate(rt, state, frame, n.body)
      return chain(executeStatements(rt, state, frame, n.body.statements), (out, ctl) => done(out, ctl.kind === "return" ? ctl.value : UNDEFINED))
    }
  )
}

const declarations = (rt: Runtime, s: RunState, frame: Frame, list: TypeScript.VariableDeclarationList): readonly Outcome<Control>[] =>
  chain(
    sequence(s, [...list.declarations], (state, d) =>
      chain(d.initializer === undefined ? done(state, UNDEFINED) : evaluate(rt, state, frame, d.initializer), (next, v) => bindPattern(rt, next, frame, d.name, v))
    ),
    (out) => done(out, NEXT)
  )

const loopLimit = (s: RunState, n: TsNode): readonly Outcome<Control>[] => {
  gap(s, n, `loop iteration limit exceeded (${LOOP_LIMIT})`)
  return done(s, NEXT)
}
const matchesLabel = (ctl: Control, label: string | undefined): boolean => (ctl.kind === "break" || ctl.kind === "continue") && (ctl.label === undefined || ctl.label === label)

const executeLoop = (
  rt: Runtime,
  s: RunState,
  frame: Frame,
  n: TypeScript.ForStatement | TypeScript.WhileStatement | TypeScript.DoStatement,
  label?: string
): readonly Outcome<Control>[] => {
  const { ts } = rt.program
  const init = ts.isForStatement(n) ? n.initializer : undefined
  const test = ts.isForStatement(n) ? n.condition : n.expression
  const increment = ts.isForStatement(n) ? n.incrementor : undefined
  const forNames = init !== undefined && ts.isVariableDeclarationList(init) && (init.flags & ts.NodeFlags.BlockScoped) !== 0 ? init.declarations.map((d) => d.name) : []
  const initial = lexicalFrame(rt, s, frame, forNames)
  const step = (state: RunState, iteration: number, current: Frame): readonly Outcome<Control>[] => {
    if (iteration >= LOOP_LIMIT) return loopLimit(state, n)
    const control = (ts.isDoStatement(n) && iteration === 0) || test === undefined ? done(state, literal(true)) : evaluate(rt, state, current, test)
    return chain(control, (a, cond) =>
      chain(choose(a, cond), (b, include) => {
        if (!include) return done(b, NEXT)
        return chain(executeStatement(rt, b, current, n.statement), (c, ctl) => {
          if (matchesLabel(ctl, label) && ctl.kind === "break") return done(c, NEXT)
          if (ctl.kind !== "next" && !matchesLabel(ctl, label)) return done(c, ctl)
          const next = forNames.length === 0 ? current : nextLexical(c, current)
          return chain(increment === undefined ? done(c, UNDEFINED) : evaluate(rt, c, next, increment), (d) => step(d, iteration + 1, next))
        })
      })
    )
  }
  if (init === undefined) return step(s, 0, initial)
  return ts.isVariableDeclarationList(init)
    ? chain(declarations(rt, s, initial, init), (a) => step(a, 0, initial))
    : chain(evaluate(rt, s, initial, init), (a) => step(a, 0, initial))
}

const executeForOf = (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.ForOfStatement, label?: string): readonly Outcome<Control>[] =>
  chain(evaluate(rt, s, frame, n.expression), (a, subject) => {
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
    const step = (state: RunState, index: number): readonly Outcome<Control>[] => {
      if (normal === undefined) {
        const current = rt.adapter?.iterate?.(state, subject, n)
        if (current?.length !== arr.length || current.some((value, i) => value !== arr[i])) {
          gap(state, n, "for-of changed its modeled iterator during iteration")
          return done(state, NEXT)
        }
      }
      if (index === arr.length) return done(state, NEXT)
      const iteration = (init.flags & rt.program.ts.NodeFlags.BlockScoped) === 0 ? frame : lexicalFrame(rt, state, frame, [pattern])
      return chain(bindPattern(rt, state, iteration, pattern, arr[index]!), (b) =>
        chain(executeStatement(rt, b, iteration, n.statement), (c, ctl) => {
          if (ctl.kind === "break" && matchesLabel(ctl, label)) return done(c, NEXT)
          return ctl.kind === "next" || matchesLabel(ctl, label) ? step(c, index + 1) : done(c, ctl)
        })
      )
    }
    return step(a, 0)
  })

const executeSwitch = (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.SwitchStatement, label?: string): readonly Outcome<Control>[] =>
  chain(evaluate(rt, s, frame, n.expression), (a, subject) => {
    const clauses = n.caseBlock.clauses
    const { ts } = rt.program
    const defaultIndex = clauses.findIndex((c) => ts.isDefaultClause(c))
    const executeFrom = (state: RunState, index: number): readonly Outcome<Control>[] => {
      const clause = clauses[index]
      if (clause === undefined) return done(state, NEXT)
      return chain(executeStatements(rt, state, frame, clause.statements), (b, ctl) => {
        if (ctl.kind === "break" && matchesLabel(ctl, label)) return done(b, NEXT)
        return ctl.kind === "next" ? executeFrom(b, index + 1) : done(b, ctl)
      })
    }
    const select = (state: RunState, index: number): readonly Outcome<Control>[] => {
      const clause = clauses[index]
      if (clause === undefined) return defaultIndex === -1 ? done(state, NEXT) : executeFrom(state, defaultIndex)
      if (ts.isDefaultClause(clause)) return select(state, index + 1)
      return chain(evaluate(rt, state, frame, clause.expression), (b, key) =>
        chain(choose(b, calc("===", subject, key)), (c, matches) => (matches ? executeFrom(c, index) : select(c, index + 1)))
      )
    }
    return select(a, 0)
  })

const executeTry = (rt: Runtime, s: RunState, frame: Frame, n: TypeScript.TryStatement): readonly Outcome<Control>[] => {
  const recover = (result: Outcome<Control>): readonly Outcome<Control>[] => {
    if (result.kind === "await") return [{ ...result, resume: (a, rejected, resolved) => result.resume(a, rejected, resolved).flatMap(recover) }]
    if (result.kind !== "throw" || n.catchClause === undefined) return [result]
    const { block, variableDeclaration } = n.catchClause
    const a = result.state
    return variableDeclaration === undefined
      ? executeStatements(rt, a, frame, block.statements)
      : chain(bindPattern(rt, a, frame, variableDeclaration.name, result.value), (b) => executeStatements(rt, b, frame, block.statements))
  }
  const cleanupFlow = (result: Outcome<Control>): readonly Outcome<Control>[] => {
    if (n.finallyBlock === undefined) return [result]
    if (result.kind === "await") return [{ ...result, resume: (a, rejected, resolved) => result.resume(a, rejected, resolved).flatMap(cleanupFlow) }]
    return chain(executeStatements(rt, result.state, frame, n.finallyBlock.statements), (a, ctl) => (ctl.kind === "next" ? [{ ...result, state: a }] : done(a, ctl)))
  }
  return executeStatements(rt, s, frame, n.tryBlock.statements).flatMap(recover).flatMap(cleanupFlow)
}

const executeStatement = (rt: Runtime, s: RunState, frame: Frame, n: TsStatement, label?: string): readonly Outcome<Control>[] => {
  const { ts } = rt.program
  if (s.fuel-- <= 0) {
    gap(s, n, "execution step limit exceeded")
    return done(s, NEXT)
  }
  if (ts.isBlock(n)) {
    const names = n.statements.flatMap((st) =>
      ts.isVariableStatement(st) && (st.declarationList.flags & ts.NodeFlags.BlockScoped) !== 0 ? st.declarationList.declarations.map((d) => d.name) : []
    )
    return executeStatements(rt, s, lexicalFrame(rt, s, frame, names), n.statements)
  }
  if (ts.isVariableStatement(n)) {
    if (n.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return done(s, NEXT)
    return declarations(rt, s, frame, n.declarationList)
  }
  if (ts.isExpressionStatement(n)) return chain(evaluate(rt, s, frame, n.expression), (a) => done(a, NEXT))
  if (ts.isIfStatement(n))
    return chain(evaluate(rt, s, frame, n.expression), (a, cond) =>
      chain(choose(a, cond), (b, take) => {
        observe(b, n, "control", [truth(cond)])
        const selected = take ? executeStatement(rt, b, frame, n.thenStatement) : n.elseStatement === undefined ? done(b, NEXT) : executeStatement(rt, b, frame, n.elseStatement)
        return chain(selected, (next, ctl) => {
          next.contextControls = new Set()
          return done(next, ctl)
        })
      })
    )
  if (ts.isReturnStatement(n)) {
    const project = rt.adapter?.projectReturns
    const before = project && s.phase === "render" && frame.depth === 0 && frame.fn === rt.component.fn && n.parent === frame.fn.body ? fork(s) : undefined
    const paths = n.expression === undefined ? done(s, UNDEFINED) : evaluate(rt, s, frame, n.expression)
    const results = before && project && paths.length >= PATH_LIMIT ? project(before, paths) : paths
    return chain(results, (a, value) => done(a, { kind: "return", value }))
  }
  if (ts.isThrowStatement(n)) return chain(evaluate(rt, s, frame, n.expression), (a, value): readonly Outcome<Control>[] => [{ kind: "throw", state: a, value }])
  if (ts.isLabeledStatement(n))
    return chain(executeStatement(rt, s, frame, n.statement, n.label.text), (a, ctl) => done(a, ctl.kind === "break" && ctl.label === n.label.text ? NEXT : ctl))
  if (ts.isBreakStatement(n) || ts.isContinueStatement(n))
    return done(s, {
      kind: ts.isBreakStatement(n) ? "break" : "continue",
      ...(n.label !== undefined ? { label: n.label.text } : {}),
    })
  if (ts.isForStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n)) return executeLoop(rt, s, frame, n, label)
  if (ts.isForOfStatement(n)) return executeForOf(rt, s, frame, n, label)
  if (ts.isSwitchStatement(n)) return executeSwitch(rt, s, frame, n, label)
  if (ts.isTryStatement(n)) return executeTry(rt, s, frame, n)
  if (ts.isExportAssignment(n))
    return chain(evaluate(rt, s, frame, unwrapExpr(ts, n.expression)), (a, value) => {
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

export const executeStatements = (rt: Runtime, s: RunState, frame: Frame, statements: readonly TsStatement[]): readonly Outcome<Control>[] => {
  let paths: readonly Outcome<Control>[] = done(s, NEXT)
  for (const statement of statements)
    paths = limitPaths(
      chain(paths, (a, ctl) => (ctl.kind === "next" ? executeStatement(rt, a, frame, statement) : done(a, ctl))),
      statement
    )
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
    run: (s) =>
      chain(promisePossibilities(s, suspended.node, promise), (ready, resolution) =>
        suspended.resume(ready, resolution.kind === "rejected", resolution.value).flatMap((out) => {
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
    resume: (next, rejected, resolved) => {
      return rejected
        ? [{ kind: "throw", state: next, value: resolved ?? opaque(next, n, "promise rejection") }]
        : done(next, resolved ?? (value.kind === "promise" ? value.result : value))
    },
  },
]
