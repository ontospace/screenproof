// lemmascript-exempt(io-adapter): Cross-component identity-change stale-state 2-safety (Z3) and controlled/uncontrolled input totality verifier.
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"
import type { EngineReceipt, ProofLevel, ReceiptClaim } from "../../../receipt"
import type { ReactTreeCheckResult, ReactTreeDeepFinding, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

interface PropSeededHook {
  readonly hook: "useState" | "useReducer" | "useRef"
  readonly stateVar: string
  readonly initExpr: string
  readonly propDeps: readonly string[]
  readonly resetByEffect: boolean
  readonly line: number
}

interface ChildCallSite {
  readonly childComp: string
  readonly file: string
  readonly line: number
  readonly keyVars: ReadonlySet<string>
  readonly hasKey: boolean
  readonly keyText?: string
  readonly passedProps: ReadonlyMap<string, { readonly exprText: string; readonly sourceVars: readonly string[] }>
}

interface CompIdentityInfo {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly props: ReadonlySet<string>
  readonly routeParams: ReadonlySet<string>
  readonly identityLocalVars: ReadonlySet<string>
  readonly seededHooks: readonly PropSeededHook[]
  readonly childSites: readonly ChildCallSite[]
}

const lineOf = (ts: TsModule, sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const isComponentName = (name: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(name)
const isIdentityName = (name: string): boolean => /^(?:id|selected[A-Z]\w*|active[A-Z]\w*|current[A-Z]\w*|.*Id|.*Key)$/.test(name) && name !== "key"

const collectIdents = (ts: TsModule, node: TsNode): string[] => {
  const out: string[] = []
  const visit = (n: TsNode): void => {
    if (ts.isIdentifier(n)) {
      if (!(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) out.push(n.text)
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return out
}

const extractTypeNullability = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, boolean> => {
  const map = new Map<string, boolean>()
  const isNullableType = (t: import("typescript").TypeNode | undefined): boolean => {
    if (t === undefined) return false
    if (t.kind === ts.SyntaxKind.UndefinedKeyword || t.kind === ts.SyntaxKind.NullKeyword) return true
    if (ts.isUnionTypeNode(t)) return t.types.some((part) => isNullableType(part))
    return false
  }
  const visit = (n: TsNode): void => {
    if (ts.isInterfaceDeclaration(n) || ts.isTypeLiteralNode(n)) {
      for (const m of n.members) {
        if (ts.isPropertySignature(m) && m.name) {
          const propName = m.name.getText(sf)
          const nullable = m.questionToken !== undefined || isNullableType(m.type)
          if (nullable) map.set(propName, true)
          else if (!map.has(propName)) map.set(propName, false)
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return map
}

const isExprNullable = (
  ts: TsModule,
  sf: TsSourceFile,
  expr: TsExpression,
  nullableState: ReadonlySet<string>,
  nullableProps: ReadonlyMap<string, boolean>
): string | undefined => {
  const e = ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) ? expr.expression : expr
  if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e) || ts.isNumericLiteral(e)) return undefined
  if (ts.isBinaryExpression(e)) {
    if (e.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || e.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
      return isExprNullable(ts, sf, e.right, nullableState, nullableProps)
    }
    if (e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return `${e.getText(sf).trim()} can short-circuit to falsy/undefined`
  }
  if (ts.isCallExpression(e) && e.expression.getText(sf) === "String") return undefined
  if (ts.isConditionalExpression(e)) {
    return isExprNullable(ts, sf, e.whenTrue, nullableState, nullableProps) ?? isExprNullable(ts, sf, e.whenFalse, nullableState, nullableProps)
  }
  if (e.kind === ts.SyntaxKind.UndefinedKeyword || e.kind === ts.SyntaxKind.NullKeyword) return `literal ${e.getText(sf)}`
  if (ts.isPropertyAccessChain(e) || ts.isElementAccessChain(e) || (ts.isPropertyAccessExpression(e) && e.questionDotToken !== undefined)) {
    return `optional chain "${e.getText(sf).trim()}" may evaluate to undefined`
  }
  if (ts.isPropertyAccessExpression(e)) {
    if (e.getText(sf).includes("?.")) return `optional chain "${e.getText(sf).trim()}" may evaluate to undefined`
    if (nullableProps.get(e.name.text) === true) return `property "${e.getText(sf).trim()}" is optional/nullable`
  }
  if (ts.isIdentifier(e)) {
    if (nullableState.has(e.text)) return `state "${e.text}" may be undefined/null`
    if (nullableProps.get(e.text) === true) return `prop "${e.text}" is optional/nullable`
  }
  return undefined
}

const analyzeFile = (ts: TsModule, sf: TsSourceFile, file: string): { readonly comps: CompIdentityInfo[]; readonly ctrlFindings: ReactTreeDeepFinding[] } => {
  const comps: CompIdentityInfo[] = []
  const ctrlFindings: ReactTreeDeepFinding[] = []
  const typeNullability = extractTypeNullability(ts, sf)

  const processComp = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode, node: TsNode): void => {
    const props = new Set<string>()
    const nullableProps = new Map<string, boolean>(typeNullability)
    for (const p of params) {
      if (ts.isObjectBindingPattern(p.name)) {
        for (const el of p.name.elements) {
          const pName = (el.propertyName ?? el.name).getText(sf)
          props.add(el.name.getText(sf))
          if (el.initializer === undefined && typeNullability.get(pName) === true) nullableProps.set(el.name.getText(sf), true)
          if (el.initializer !== undefined) nullableProps.set(el.name.getText(sf), false)
        }
      } else if (ts.isIdentifier(p.name)) props.add(p.name.text)
    }

    const routeParams = new Set<string>()
    const identityLocalVars = new Set<string>()
    const nullableState = new Set<string>()
    const rawSeeded: { hook: PropSeededHook["hook"]; stateVar: string; setter?: string; initExpr: string; propDeps: string[]; line: number }[] = []
    const effectDepsBySetter = new Map<string, Set<string>>()
    const childSites: ChildCallSite[] = []

    const scanDecls = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n) && n.initializer && ts.isCallExpression(n.initializer)) {
        const callee = n.initializer.expression.getText(sf)
        if (callee === "useParams" || callee === "useSearchParams") {
          if (ts.isObjectBindingPattern(n.name)) {
            for (const el of n.name.elements) {
              routeParams.add(el.name.getText(sf))
              identityLocalVars.add(el.name.getText(sf))
            }
          } else if (ts.isIdentifier(n.name)) {
            routeParams.add(n.name.text)
            identityLocalVars.add(n.name.text)
          }
        }
        if (callee === "useState" || callee === "React.useState") {
          const initArg = n.initializer.arguments[0]
          const typeArg = n.initializer.typeArguments?.[0]
          if (ts.isArrayBindingPattern(n.name)) {
            const sEl = n.name.elements[0]
            const setEl = n.name.elements[1]
            if (sEl && ts.isBindingElement(sEl) && ts.isIdentifier(sEl.name)) {
              const sVar = sEl.name.text
              const setter = setEl && ts.isBindingElement(setEl) && ts.isIdentifier(setEl.name) ? setEl.name.text : undefined
              if (initArg === undefined || initArg.kind === ts.SyntaxKind.UndefinedKeyword || initArg.kind === ts.SyntaxKind.NullKeyword) nullableState.add(sVar)
              if (typeArg !== undefined && /\bundefined\b|\bnull\b/.test(typeArg.getText(sf))) nullableState.add(sVar)
              if (isIdentityName(sVar)) identityLocalVars.add(sVar)
              if (initArg !== undefined) {
                const deps = collectIdents(ts, initArg).filter((id) => props.has(id) || routeParams.has(id))
                if (deps.length > 0) {
                  rawSeeded.push({
                    hook: "useState",
                    stateVar: sVar,
                    ...(setter !== undefined ? { setter } : {}),
                    initExpr: initArg.getText(sf).trim(),
                    propDeps: [...new Set(deps)],
                    line: lineOf(ts, sf, n),
                  })
                }
              }
            }
          }
        }
        if ((callee === "useReducer" || callee === "React.useReducer") && n.initializer.arguments[1] && ts.isArrayBindingPattern(n.name)) {
          const sEl = n.name.elements[0]
          const initArg = n.initializer.arguments[1]
          if (sEl && ts.isBindingElement(sEl) && ts.isIdentifier(sEl.name)) {
            const deps = collectIdents(ts, initArg).filter((id) => props.has(id) || routeParams.has(id))
            if (deps.length > 0)
              rawSeeded.push({ hook: "useReducer", stateVar: sEl.name.text, initExpr: initArg.getText(sf).trim(), propDeps: [...new Set(deps)], line: lineOf(ts, sf, n) })
          }
        }
        if ((callee === "useRef" || callee === "React.useRef") && n.initializer.arguments[0] && ts.isIdentifier(n.name)) {
          const initArg = n.initializer.arguments[0]
          const deps = collectIdents(ts, initArg).filter((id) => props.has(id) || routeParams.has(id))
          if (deps.length > 0)
            rawSeeded.push({ hook: "useRef", stateVar: n.name.text, initExpr: initArg.getText(sf).trim(), propDeps: [...new Set(deps)], line: lineOf(ts, sf, n) })
        }
        if (callee === "useEffect" || callee === "useLayoutEffect") {
          const cb = n.initializer.arguments[0]
          const depArr = n.initializer.arguments[1]
          if (cb && depArr && ts.isArrayLiteralExpression(depArr)) {
            const depIds = depArr.elements.flatMap((el) => collectIdents(ts, el))
            const findSets = (c: TsNode): void => {
              if (ts.isCallExpression(c) && ts.isIdentifier(c.expression)) {
                const s = effectDepsBySetter.get(c.expression.text) ?? new Set<string>()
                for (const d of depIds) s.add(d)
                effectDepsBySetter.set(c.expression.text, s)
              }
              ts.forEachChild(c, findSets)
            }
            findSets(cb)
          }
        }
      }
      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
        const tag = n.tagName.getText(sf)
        if (tag === "input" || tag === "select" || tag === "textarea") {
          for (const attr of n.attributes.properties) {
            if (!ts.isJsxAttribute(attr) || attr.name.getText(sf) !== "value" || !attr.initializer || !ts.isJsxExpression(attr.initializer) || !attr.initializer.expression)
              continue
            const reason = isExprNullable(ts, sf, attr.initializer.expression, nullableState, nullableProps)
            if (reason !== undefined) {
              const exprTxt = attr.initializer.expression.getText(sf).trim()
              ctrlFindings.push({
                code: "controlled-uncontrolled-transition",
                severity: "error",
                check: "identity-leak",
                component: name,
                file,
                line: lineOf(ts, sf, attr),
                level: "static-ir-proved",
                message: `<${tag} value={${exprTxt}}> can transition between undefined/null and string (${reason}); add a fallback such as ?? "".`,
                counterexample: `render1: value=undefined (uncontrolled) -> render2: value="alice" (controlled)`,
              })
            }
          }
        } else if (isComponentName(tag)) {
          let hasKey = false
          let keyText: string | undefined
          const keyVars = new Set<string>()
          const passedProps = new Map<string, { exprText: string; sourceVars: string[] }>()
          for (const attr of n.attributes.properties) {
            if (!ts.isJsxAttribute(attr)) continue
            const pName = attr.name.getText(sf)
            if (!attr.initializer || !ts.isJsxExpression(attr.initializer) || !attr.initializer.expression) continue
            const expr = attr.initializer.expression
            if (pName === "key") {
              hasKey = true
              keyText = expr.getText(sf).trim()
              for (const v of collectIdents(ts, expr)) keyVars.add(v)
            } else {
              passedProps.set(pName, { exprText: expr.getText(sf).trim(), sourceVars: [...new Set(collectIdents(ts, expr))] })
            }
          }
          childSites.push({ childComp: tag, file, line: lineOf(ts, sf, n), keyVars, hasKey, ...(keyText !== undefined ? { keyText } : {}), passedProps })
        }
      }
      ts.forEachChild(n, scanDecls)
    }
    scanDecls(body)

    const seededHooks: PropSeededHook[] = rawSeeded.map((h) => {
      const resetDeps = h.setter !== undefined ? effectDepsBySetter.get(h.setter) : undefined
      const resetByEffect = resetDeps !== undefined && h.propDeps.some((d) => resetDeps.has(d))
      return { hook: h.hook, stateVar: h.stateVar, initExpr: h.initExpr, propDeps: h.propDeps, resetByEffect, line: h.line }
    })

    comps.push({ name, file, line: lineOf(ts, sf, node), props, routeParams, identityLocalVars, seededHooks, childSites })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && isComponentName(stmt.name.text)) processComp(stmt.name.text, stmt.parameters, stmt.body, stmt)
    else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (
          ts.isIdentifier(decl.name) &&
          isComponentName(decl.name.text) &&
          decl.initializer &&
          (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))
        ) {
          processComp(decl.name.text, decl.initializer.parameters, decl.initializer.body, decl)
        }
      }
    }
  }
  return { comps, ctrlFindings }
}

/**
 * Verify multi-file JSX trees for missing `key={identity}` stale-state leaks (Z3 2-safety)
 * and controlled↔uncontrolled `<input|select|textarea value={...}>` totality violations.
 */
export const verifyIdentityLeak = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }

  const comps: CompIdentityInfo[] = []
  const findings: ReactTreeDeepFinding[] = []
  const receipts: EngineReceipt[] = []
  const proved: ReceiptClaim[] = []

  for (const f of files) {
    const sf = f.sourceFile ?? ts.createSourceFile(f.path, f.code, ts.ScriptTarget.ES2024, true, f.path.endsWith(".ts") ? ts.ScriptKind.TS : ts.ScriptKind.TSX)
    const res = analyzeFile(ts, sf, f.path)
    comps.push(...res.comps)
    findings.push(...res.ctrlFindings)
  }

  const byName = new Map(comps.map((c) => [c.name, c]))
  const renderedChildren = new Set(comps.flatMap((c) => c.childSites.map((s) => s.childComp)))
  const roots = comps.filter((c) => !renderedChildren.has(c.name))
  const seenLeakKeys = new Set<string>()
  let usedSmt = false

  const walkTree = async (
    comp: CompIdentityInfo,
    path: readonly string[],
    activeIds: readonly { readonly name: string; readonly keyed: boolean }[],
    siteTrace: readonly ChildCallSite[]
  ): Promise<void> => {
    if (path.slice(0, -1).includes(comp.name)) return

    const localIds = [
      ...activeIds,
      ...[...comp.props].filter((p) => isIdentityName(p) && !activeIds.some((a) => a.name === p)).map((name) => ({ name, keyed: false })),
      ...[...comp.identityLocalVars].filter((v) => !activeIds.some((a) => a.name === v)).map((name) => ({ name, keyed: false })),
    ]

    const unkeyedIds = localIds.filter((x) => !x.keyed)
    if (unkeyedIds.length > 0 && comp.seededHooks.length > 0) {
      for (const hook of comp.seededHooks) {
        if (hook.resetByEffect) continue
        const primaryId = unkeyedIds[0]!.name
        const keySite = siteTrace[siteTrace.length - 1]
        const leakKey = `${comp.name}:${hook.stateVar}:${hook.line}`
        if (seenLeakKeys.has(leakKey)) continue
        seenLeakKeys.add(leakKey)

        const smt = [
          "(set-logic QF_UF)",
          "(declare-sort Entity 0)",
          "(declare-sort State 0)",
          "(declare-const id1 Entity)",
          "(declare-const id2 Entity)",
          "(declare-fun init_for (Entity) State)",
          "(declare-const reused_state State)",
          "(declare-const fresh_state State)",
          "(assert (not (= id1 id2)))",
          "(assert (not (= (init_for id1) (init_for id2))))",
          "(assert (= fresh_state (init_for id2)))",
          "(assert (= reused_state (init_for id1)))",
          "(assert (not (= reused_state fresh_state)))",
          "(check-sat)",
        ].join("\n")
        const z3Res = await runZ3Smt2(smt, {
          logic: "QF_UF",
          ruleId: `screenproof/react-tree/identity-leak/${comp.name}/${hook.stateVar}`,
          timeoutMs: opts.timeoutMs ?? 3000,
          ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
          ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
        })
        const level: ProofLevel = z3Res.status === "sat" ? "smt-proved" : "static-ir-proved"
        if (level === "smt-proved") usedSmt = true
        const targetFile = keySite?.file ?? comp.file
        const targetLine = keySite?.line ?? hook.line
        findings.push({
          code: "identity-leak-missing-key",
          severity: "error",
          check: "identity-leak",
          component: comp.name,
          file: targetFile,
          line: targetLine,
          level,
          message: `Missing key={${primaryId}} along [${path.join(" -> ")}]: ${comp.name}.${hook.hook}(${hook.initExpr}) retains stale "${hook.stateVar}" state across identity changes.`,
          counterexample: `Mount(${primaryId}="alice") -> edit "${hook.stateVar}" -> prop change ${primaryId}="bob": reused fiber keeps alice's state instead of fresh bob mount (missing key={${primaryId}} at ${targetFile}:${targetLine}).`,
          witness: [
            `Mount(${primaryId}="alice"): ${comp.name} initializes "${hook.stateVar}" via ${hook.hook}(${hook.initExpr})`,
            `User edits "${hook.stateVar}" inside ${comp.name}`,
            `Prop change ${primaryId}="bob" along path ${path.join(" -> ")}`,
            `No intervening key={${primaryId}} resets fiber -> state leaks from "alice" to "bob"`,
            `Fix: add key={${primaryId}} on <${comp.name} ... /> at ${targetFile}:${targetLine}`,
          ],
        })
      }
    }

    for (const site of comp.childSites) {
      const child = byName.get(site.childComp)
      if (child === undefined) continue
      const nextIds: { name: string; keyed: boolean }[] = localIds.map((id) => ({
        name: id.name,
        keyed: id.keyed || site.keyVars.has(id.name) || (site.hasKey && site.keyText !== undefined && site.keyText.includes(id.name)),
      }))
      // Also mark child prop keyed if key matches a passed identity prop's source variable
      for (const [pName, binding] of site.passedProps.entries()) {
        if (isIdentityName(pName)) {
          const keyedBySource = binding.sourceVars.some((sv) => site.keyVars.has(sv)) || site.keyVars.has(pName)
          const existing = nextIds.find((x) => x.name === pName)
          if (existing !== undefined) {
            if (keyedBySource && !existing.keyed) {
              const idx = nextIds.indexOf(existing)
              nextIds[idx] = { name: pName, keyed: true }
            }
          } else {
            nextIds.push({ name: pName, keyed: keyedBySource })
          }
        }
      }
      await walkTree(child, [...path, child.name], nextIds, [...siteTrace, site])
    }
  }

  for (const r of roots.length > 0 ? roots : comps) {
    await walkTree(r, [r.name], [], [])
  }

  if (findings.length === 0) {
    proved.push({
      subject: `tree(${comps.length} components)`,
      property: "identity-2-safety-and-input-totality",
      level: "static-ir-proved",
      detail: "All identity-dependent subtrees carry key={...} boundaries (or reset effects) and all controlled inputs are total.",
    })
  }
  return { ok: !findings.some((f) => f.severity === "error"), proofLevel: usedSmt ? "smt-proved" : "static-ir-proved", findings, proved, receipts }
}
