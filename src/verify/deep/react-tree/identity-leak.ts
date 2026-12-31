// lemmascript-exempt(io-adapter): Cross-component identity-change stale-state static verifier and controlled/uncontrolled input totality checker.
import { getCachedAst } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import type { ProofLevel, ReceiptClaim } from "../../../receipt"
import { emitIdentityIso, upgradeResultWithReceipts } from "./bayleaf-lower"
import { createSharedKernelBatch, isKernelResActive, markSmtIf, receiptOf, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, fastNodeText, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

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
  readonly passedProps: ReadonlyMap<string, readonly string[]>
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
const NON_IDENTITY_SUFFIX_RE =
  /(?:Color|Style|Opacity|Width|Height|Size|Index|Offset|Count|State|Target|Label|Title|Text|Icon|Class|ClassName|Visible|Open|Enabled|Disabled|Loading|Pending|Error|Focus|Focused|Hovered|Pressed)$/
const isIdentityName = (name: string): boolean =>
  name !== "key" && !NON_IDENTITY_SUFFIX_RE.test(name) && /^(?:id|selected[A-Z]\w*|active[A-Z]\w*|current[A-Z]\w*|.*Id|.*Key)$/.test(name)

const isNegExpr = (ts: TsModule, e: TsExpression): boolean => ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken
const isBooleanCall = (ts: TsModule, e: TsExpression): boolean => ts.isCallExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "Boolean"
const isBoolBin = (ts: TsModule, e: TsExpression): boolean => ts.isBinaryExpression(e) && isBoolCompareOp(ts, e.operatorToken.kind)
const isBooleanSeedExpr = (ts: TsModule, expr: TsExpression): boolean => isNegExpr(ts, expr) || isBooleanCall(ts, expr) || isBoolBin(ts, expr)

const isBoolCompareOp = (ts: TsModule, k: import("typescript").SyntaxKind): boolean =>
  k === ts.SyntaxKind.EqualsEqualsEqualsToken ||
  k === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
  k === ts.SyntaxKind.EqualsEqualsToken ||
  k === ts.SyntaxKind.ExclamationEqualsToken

const isFnNode = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isPlainIdentCall = (ts: TsModule, n: TsNode): string | undefined => (ts.isCallExpression(n) && ts.isIdentifier(n.expression) ? n.expression.text : undefined)

const isInnerFn = (ts: TsModule, n: TsNode, body: TsNode): boolean => n !== body && isFnNode(ts, n)
const recordSyncedCall = (ts: TsModule, n: TsNode, inIf: boolean, synced: Set<string>): void => {
  const callee = inIf ? isPlainIdentCall(ts, n) : undefined
  if (callee !== undefined) synced.add(callee)
}

const collectRenderSyncedSetters = (ts: TsModule, body: TsNode): Set<string> => {
  const synced = new Set<string>()
  const visit = (n: TsNode, inIf: boolean): void => {
    if (isInnerFn(ts, n, body)) return
    recordSyncedCall(ts, n, inIf, synced)
    ts.forEachChild(n, (c) => visit(c, inIf || ts.isIfStatement(n)))
  }
  visit(body, false)
  return synced
}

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
  const typeNullability = /<(?:input|select|textarea)[\s/>]/.test(sf.text) ? extractTypeNullability(ts, sf) : new Map<string, boolean>()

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
        const callee = fastCalleeName(ts, n.initializer.expression)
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
              if (initArg !== undefined && !isBooleanSeedExpr(ts, initArg)) {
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
        const tag = fastNodeText(ts, sf, n.tagName)
        if (tag === "input" || tag === "select" || tag === "textarea") {
          for (const attr of n.attributes.properties) {
            if (
              !ts.isJsxAttribute(attr) ||
              fastNodeText(ts, sf, attr.name) !== "value" ||
              !attr.initializer ||
              !ts.isJsxExpression(attr.initializer) ||
              !attr.initializer.expression
            )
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
          const passedProps = new Map<string, readonly string[]>()
          for (const attr of n.attributes.properties) {
            if (!ts.isJsxAttribute(attr)) continue
            const pName = fastNodeText(ts, sf, attr.name)
            if (!attr.initializer || !ts.isJsxExpression(attr.initializer) || !attr.initializer.expression) continue
            const expr = attr.initializer.expression
            if (pName === "key") {
              hasKey = true
              keyText = fastNodeText(ts, sf, expr).trim()
              for (const v of collectIdents(ts, expr)) keyVars.add(v)
            } else {
              passedProps.set(pName, [...new Set(collectIdents(ts, expr))])
            }
          }
          childSites.push({ childComp: tag, file, line: lineOf(ts, sf, n), keyVars, hasKey, ...(keyText !== undefined ? { keyText } : {}), passedProps })
        }
      }
      ts.forEachChild(n, scanDecls)
    }
    scanDecls(body)

    const renderSyncedSetters = collectRenderSyncedSetters(ts, body)
    const seededHooks: PropSeededHook[] = rawSeeded.map((h) => {
      const resetDeps = h.setter !== undefined ? effectDepsBySetter.get(h.setter) : undefined
      const resetByEffect = (resetDeps !== undefined && h.propDeps.some((d) => resetDeps.has(d))) || (h.setter !== undefined && renderSyncedSetters.has(h.setter))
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

const IDENTITY_CUE_RE = /\b(?:useState|useReducer|useRef|useEffect|useLayoutEffect|useParams|useSearchParams)\b|<[A-Z]|<(?:input|select|textarea)[\s/>]/
const emptyIdentResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })
const identityClaims = (compsCount: number, finalFindings: readonly ReactTreeDeepFinding[], active: boolean): ReceiptClaim[] =>
  finalFindings.length > 0
    ? []
    : [
        {
          subject: `tree(${compsCount} components)`,
          property: "identity-2-safety-and-input-totality",
          level: active ? "smt-proved" : "static-ir-proved",
          detail: "All identity-dependent subtrees carry key={...} boundaries (or reset effects) and all controlled inputs are total.",
        },
      ]
const finishIdentity = (compsCount: number, findings: readonly ReactTreeDeepFinding[], batch: SharedKernelBatch): ReactTreeCheckResult => {
  const res = batch.resultOf("react/ReconcileHydration")
  const active = compsCount > 0 && isKernelResActive(res)
  const finalFindings = markSmtIf(findings, active)
  return upgradeResultWithReceipts(finalFindings, identityClaims(compsCount, finalFindings, active), compsCount > 0 ? receiptOf(res) : [], active)
}
/** Collect identity-isolation obligations across matched files into a shared `ReconcileHydration` kernel batch. */
export const prepareIdentityLeak = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => f.sourceFile !== undefined || IDENTITY_CUE_RE.test(f.code))) return emptyIdentResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyIdentResult

  const comps: CompIdentityInfo[] = []
  const findings: ReactTreeDeepFinding[] = []

  for (const f of files) {
    if (f.sourceFile === undefined && !IDENTITY_CUE_RE.test(f.code)) continue
    const sf = f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code)
    const res = analyzeFile(ts, sf, f.path)
    comps.push(...res.comps)
    findings.push(...res.ctrlFindings)
  }

  const byName = new Map(comps.map((c) => [c.name, c]))
  const renderedChildren = new Set(comps.flatMap((c) => c.childSites.map((s) => s.childComp)))
  const roots = comps.filter((c) => !renderedChildren.has(c.name))
  const seenLeakKeys = new Set<string>()
  const visitedStates = new Set<string>()
  const activeStack = new Set<string>()
  const path: string[] = []
  const siteTrace: ChildCallSite[] = []

  type ActiveId = { origin: string; local: string; keyed: boolean }

  const isKeyedAtSite = (site: ChildCallSite, names: readonly string[]): boolean =>
    site.hasKey && names.some((n) => site.keyVars.has(n) || (site.keyText !== undefined && site.keyText.includes(n)))

  const mergeActiveId = (out: ActiveId[], item: ActiveId): void => {
    const prev = out.find((x) => x.local === item.local)
    if (prev === undefined) out.push({ ...item })
    else if (item.keyed) prev.keyed = true
  }

  const stepPropPropagation = (localIds: readonly ActiveId[], site: ChildCallSite, pName: string, sourceVars: readonly string[], next: ActiveId[]): void => {
    const matched = localIds.find((id) => sourceVars.includes(id.local))
    if (matched !== undefined)
      mergeActiveId(next, { origin: matched.origin, local: pName, keyed: matched.keyed || isKeyedAtSite(site, [matched.local, matched.origin, pName, ...sourceVars]) })
    else if (isIdentityName(pName)) mergeActiveId(next, { origin: pName, local: pName, keyed: isKeyedAtSite(site, [pName, ...sourceVars]) })
  }

  const propagateIdsToChild = (localIds: readonly ActiveId[], site: ChildCallSite): ActiveId[] => {
    const next: ActiveId[] = []
    for (const [pName, sourceVars] of site.passedProps.entries()) stepPropPropagation(localIds, site, pName, sourceVars, next)
    return next
  }

  const walkTree = (comp: CompIdentityInfo, activeIds: readonly ActiveId[]): void => {
    if (activeStack.has(comp.name)) return

    const localIds: ActiveId[] = activeIds.map((x) => ({ ...x }))
    const seenLocalNames = new Set(localIds.map((x) => x.local))
    for (const p of comp.props) {
      if (isIdentityName(p) && !seenLocalNames.has(p)) {
        seenLocalNames.add(p)
        localIds.push({ origin: p, local: p, keyed: false })
      }
    }
    for (const v of comp.identityLocalVars) {
      if (!seenLocalNames.has(v)) {
        seenLocalNames.add(v)
        localIds.push({ origin: v, local: v, keyed: false })
      }
    }

    const stateKey =
      comp.name +
      "\0" +
      localIds
        .map((x) => `${x.local}:${x.origin}:${x.keyed ? 1 : 0}`)
        .sort()
        .join(",")
    if (visitedStates.has(stateKey)) return
    visitedStates.add(stateKey)

    activeStack.add(comp.name)
    path.push(comp.name)

    const unkeyedByLocal = new Map(localIds.filter((x) => !x.keyed).map((x) => [x.local, x]))
    if (unkeyedByLocal.size > 0 && siteTrace.length > 0 && comp.seededHooks.length > 0) {
      for (const hook of comp.seededHooks) {
        if (hook.resetByEffect) continue
        const matchedDep = hook.propDeps.find((d) => unkeyedByLocal.has(d))
        if (matchedDep === undefined) continue
        const primaryId = unkeyedByLocal.get(matchedDep)!.origin
        const keySite = siteTrace[siteTrace.length - 1]
        const leakKey = `${comp.name}:${hook.stateVar}:${hook.line}`
        if (seenLeakKeys.has(leakKey)) continue
        seenLeakKeys.add(leakKey)

        const level: ProofLevel = "static-ir-proved"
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
      const nextIds = propagateIdsToChild(localIds, site)
      siteTrace.push(site)
      walkTree(child, nextIds)
      siteTrace.pop()
    }
    path.pop()
    activeStack.delete(comp.name)
  }

  for (const r of roots.length > 0 ? roots : comps) {
    walkTree(r, [])
  }

  if (comps.length > 0) {
    const keyed = !findings.some((f) => f.code === "identity-leak-missing-key")
    batch.forKernel("react/ReconcileHydration").add(`identIso:${keyed ? 1 : 0}`, "IdentityIso", (id) => emitIdentityIso({ id, keyed }))
  }
  return () => finishIdentity(comps.length, findings, batch)
}
/**
 * Verify multi-file JSX trees for missing `key={identity}` stale-state leaks
 * and controlled↔uncontrolled `<input|select|textarea value={...}>` totality violations.
 */
export const verifyIdentityLeak = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareIdentityLeak(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
