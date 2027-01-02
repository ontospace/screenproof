import { mapAsync, someAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { previewReactiveCheck, setReactiveCheck, type ReactiveCheck } from "../../verify/symbolic-reactive-analysis"
import { walkReactiveAst } from "../../verify/symbolic-reactive-bindings"
import type { ReactiveFunction, ReactiveProgram, ReactiveStatement, Term } from "../../verify/symbolic-reactive-program"
import type { AngularObligation } from "./extract"

type Class = import("../../lang/ts").ClassDeclaration
type Method = import("../../lang/ts").MethodDeclaration | import("../../lang/ts").ConstructorDeclaration

export const containsOp = (body: readonly ReactiveStatement[], name: string): boolean => {
  const scan = (term: Term): boolean => {
    switch (term.kind) {
      case "operation":
        return term.name === name || term.args.some(scan)
      case "call":
        return term.args.some(scan) || containsOp(term.fn.body, name)
      case "invoke":
        return scan(term.target) || term.args.some(scan)
      case "unary":
      case "await":
      case "untrack":
      case "assign":
        return scan(term.value)
      case "binary":
        return scan(term.left) || scan(term.right)
      case "choose":
        return scan(term.test) || scan(term.yes) || scan(term.no)
      case "intrinsic":
        return term.args.some(scan)
      case "mutate":
        return scan(term.receiver) || term.args.some(scan)
      case "record":
        return term.fields.some((part) => scan(part.value))
      case "property":
        return scan(term.object) || scan(term.key)
      case "opaque":
        return term.args?.some(scan) ?? false
      default:
        return false
    }
  }
  return body.some((stmt) => {
    if (stmt.kind === "break") return false
    if (stmt.kind === "if") return scan(stmt.test) || containsOp(stmt.yes, name) || containsOp(stmt.no, name)
    if (stmt.kind === "loop") return scan(stmt.test) || containsOp(stmt.body, name) || containsOp(stmt.after, name)
    if (stmt.kind === "try") return containsOp(stmt.body, name) || containsOp(stmt.catchBody ?? [], name) || containsOp(stmt.finallyBody ?? [], name)
    return scan(stmt.value)
  })
}

const isAngularOwner = async (program: ReactiveProgram, cls: Class): Promise<boolean> => {
  const { ts, api } = program.bindings
  return await someAsync(ts.getDecorators(cls) ?? [], async (dec) => {
    const e = unwrapExpr(ts, dec.expression)
    return ts.isCallExpression(e) && ["Component", "Directive", "Injectable"].includes((await api(e.expression)) ?? "")
  })
}

interface LifecycleSite {
  readonly node: TsNode
  readonly label: string
  readonly check: ReactiveCheck
}
export const lifecycleSites = async (program: ReactiveProgram): Promise<readonly LifecycleSite[]> => {
  const { ts, sf } = program.bindings
  const out: LifecycleSite[] = []
  await walkReactiveAst(ts, sf, async (n) => {
    if (!ts.isClassDeclaration(n) || !(await isAngularOwner(program, n))) return
    const methods = n.members.filter((m): m is Method => (ts.isConstructorDeclaration(m) || ts.isMethodDeclaration(m)) && m.body !== undefined)
    const ctor = methods.find((m) => ts.isConstructorDeclaration(m))
    const destroy = methods.find((m) => m.name?.getText(sf) === "ngOnDestroy")
    const ctorFn = ctor !== undefined ? await program.lower.lowerFunction(ctor) : undefined
    const destroyFn = destroy !== undefined ? await program.lower.lowerFunction(destroy) : undefined
    const propsSubscribe = await someAsync(
      n.members,
      async (m) => ts.isPropertyDeclaration(m) && m.initializer !== undefined && containsOp([{ kind: "expr", value: await program.lower.expression(m.initializer) }], "subscribe")
    )
    const lead: readonly [TsNode, ReactiveFunction][] = ctor !== undefined && ctorFn !== undefined ? [[ctor, ctorFn]] : propsSubscribe ? [[n, { params: [], body: [] }]] : []
    const all: readonly [TsNode, ReactiveFunction][] = [
      ...lead,
      ...(await mapAsync(
        methods.filter((m) => m !== ctor && m !== destroy),
        async (m): Promise<[TsNode, ReactiveFunction]> => [m, await program.lower.lowerFunction(m)]
      )),
    ]
    for (const [node, fn] of all) {
      if (!(node === ctor || node === n) && !containsOp(fn.body, "subscribe")) continue
      if (node === ctor && !propsSubscribe && !containsOp(fn.body, "subscribe")) continue
      const method = ts.isMethodDeclaration(node) ? node.name.getText(sf) : "constructor"
      const check: ReactiveCheck = {
        kind: "cleanup",
        fn,
        program,
        ownerEntry: node === ctor || node === n,
        ...(ctorFn !== undefined && node !== ctor ? { ownerPrefix: ctorFn } : {}),
        ...(destroyFn !== undefined ? { ownerDestroy: destroyFn } : {}),
        repeatableEntry: method !== "constructor" && method !== "ngOnInit" && method !== "ngAfterViewInit",
      }
      out.push({ node, label: `${n.name?.text ?? "Component"}.${method}`, check })
    }
  })
  return out
}

export const extractAngularSubscriptions = async (program: ReactiveProgram, sf: TsSourceFile, file: string): Promise<readonly AngularObligation[]> =>
  (await lifecycleSites(program)).map(({ node, label, check }) => {
    const preview = previewReactiveCheck(check)
    const ob: AngularObligation = {
      kind: "subscription",
      ruleId: "angular/subscription-lifecycle-leak",
      file,
      line: sf.getLineAndCharacterOfPosition(node.getStart()).line + 1,
      symbol: label,
      safe: preview.safe,
      detail: preview.message,
    }
    setReactiveCheck(ob, check)
    return ob
  })
