import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import { walkReactiveAst } from "../../verify/symbolic-reactive-bindings"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import type { VueObligation } from "./extract"

interface SourceBinding {
  readonly isStore: boolean
  readonly usesRefHelper: boolean
}

const resolveSource = (program: ReactiveProgram, expression: TsExpression, seen = new Set<TsNode>()): SourceBinding | undefined => {
  const { ts, api, constant } = program.bindings
  const n = unwrapExpr(ts, expression)
  if (seen.has(n)) return undefined
  seen.add(n)
  const init = constant(n)
  if (init) return resolveSource(program, init, seen)
  if (!ts.isCallExpression(n)) return undefined
  const name = api(n.expression)
  if (name === "reactive" || name === "shallowReactive" || name === "readonly" || name === "shallowReadonly") return { isStore: false, usesRefHelper: false }
  if (name === "toRefs" || name === "storeToRefs") {
    const first = n.arguments[0]
    const binding = first !== undefined ? resolveSource(program, first, seen) : undefined
    if (binding === undefined || binding.isStore !== (name === "storeToRefs")) return undefined
    return { ...binding, usesRefHelper: true }
  }
  const factory = constant(n.expression)
  const define = factory === undefined ? undefined : unwrapExpr(ts, factory)
  if (define && ts.isCallExpression(define) && api(define.expression) === "defineStore") return { isStore: true, usesRefHelper: false }
  return undefined
}

const insideReevaluation = (program: ReactiveProgram, node: TsNode): boolean => {
  const { ts, callback } = program.bindings
  const tracked = new Set(
    program.callbacks.flatMap((site) => {
      const expr = site.node.arguments[0]
      const fn = callback(expr)
      if (fn !== undefined) return [fn]
      if (site.kind === "derived" && expr !== undefined && ts.isObjectLiteralExpression(expr)) {
        const getter = expr.properties.find((p) => p.name?.getText() === "get")
        if (getter !== undefined && ts.isMethodDeclaration(getter)) return [getter]
        if (getter !== undefined && ts.isPropertyAssignment(getter)) return [callback(getter.initializer)].flatMap((f) => (f !== undefined ? [f] : []))
      }
      return []
    })
  )
  for (let n = node.parent; n !== undefined; n = n.parent) {
    if (ts.isFunctionLike(n)) return tracked.has(n as import("typescript").FunctionLikeDeclaration)
  }
  return false
}

export const extractVueDestructure = (program: ReactiveProgram, file: string, offset: number): readonly VueObligation[] => {
  const { ts, sf } = program.bindings
  const out: VueObligation[] = []
  walkReactiveAst(ts, sf, (n) => {
    if (!ts.isVariableDeclaration(n) || !ts.isObjectBindingPattern(n.name) || n.initializer === undefined) return
    const binding = resolveSource(program, n.initializer)
    if (binding === undefined || (!binding.usesRefHelper && insideReevaluation(program, n))) return
    for (const element of n.name.elements) {
      if (
        !ts.isIdentifier(element.name) ||
        element.dotDotDotToken !== undefined ||
        element.initializer !== undefined ||
        (element.propertyName !== undefined && !(ts.isIdentifier(element.propertyName) || ts.isStringLiteral(element.propertyName)))
      )
        continue
      const read = element.propertyName?.getText(sf) ?? element.name.text
      out.push({
        ruleId: "vue/reactive-destructure-loss",
        file,
        line: sf.getLineAndCharacterOfPosition(element.getStart()).line + offset + 1,
        subject: element.name.text,
        safe: binding.usesRefHelper,
        message: binding.usesRefHelper ? `The bound ref observes later replacements of "${read}".` : `Destructuring "${read}" captures its value at initialization.`,
        symbolic: { kind: "destructure", steps: [binding] },
      })
    }
  })
  return out
}
