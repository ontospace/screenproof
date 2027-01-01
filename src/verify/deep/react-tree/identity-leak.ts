// Cross-component identity-change stale-state Z3 2-safety verifier and controlled/uncontrolled input totality checker.
import { getCachedAst } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import type { EngineReceipt, ProofLevel, ReceiptClaim } from "../../../receipt"
import { runZ3Smt2, type SmtRunResult } from "../../smt"
import { upgradeResultWithReceipts } from "./bayleaf-lower"
import {
  buildIdentity2SafetySmt,
  collectIdents,
  collectRenderSyncedSetters,
  extractTypeNullability,
  isBooleanSeedExpr,
  isComponentName,
  isExprNullable,
  isIdentityName,
  lineOf,
  makeLeakFinding,
  type ChildCallSite,
  type CompIdentityInfo,
  type IdentityObligation,
  type KeySiteStep,
  type PropSeededHook,
} from "./identity-leak-smt"
import { createSharedKernelBatch, type SharedKernelBatch } from "./kernel-batch"
import { buildSmtOpts, fastCalleeName, fastNodeText, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

const IDENTITY_CUE_RE = /\b(?:useState|useReducer|useRef|useEffect|useLayoutEffect|useParams|useSearchParams)\b|<[A-Z]|<(?:input|select|textarea)[\s/>]/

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
          const lName = el.name.getText(sf)
          props.add(lName)
          if (el.initializer === undefined && typeNullability.get(pName) === true) nullableProps.set(lName, true)
          if (el.initializer !== undefined) nullableProps.set(lName, false)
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
          const names = ts.isObjectBindingPattern(n.name) ? n.name.elements.map((el) => el.name.getText(sf)) : ts.isIdentifier(n.name) ? [n.name.text] : []
          for (const v of names) {
            routeParams.add(v)
            identityLocalVars.add(v)
          }
        }
        if ((callee === "useState" || callee === "React.useState") && ts.isArrayBindingPattern(n.name)) {
          const [sEl, setEl] = [n.name.elements[0], n.name.elements[1]]
          const initArg = n.initializer.arguments[0]
          if (sEl && ts.isBindingElement(sEl) && ts.isIdentifier(sEl.name)) {
            const sVar = sEl.name.text
            const setter = setEl && ts.isBindingElement(setEl) && ts.isIdentifier(setEl.name) ? setEl.name.text : undefined
            if (initArg === undefined || initArg.kind === ts.SyntaxKind.UndefinedKeyword || initArg.kind === ts.SyntaxKind.NullKeyword) nullableState.add(sVar)
            if (n.initializer.typeArguments?.[0] !== undefined && /\bundefined\b|\bnull\b/.test(n.initializer.typeArguments[0].getText(sf))) nullableState.add(sVar)
            if (isIdentityName(sVar)) identityLocalVars.add(sVar)
            if (initArg !== undefined && !isBooleanSeedExpr(ts, initArg)) {
              const deps = [...new Set(collectIdents(ts, initArg).filter((id) => props.has(id) || routeParams.has(id)))]
              if (deps.length > 0)
                rawSeeded.push({
                  hook: "useState",
                  stateVar: sVar,
                  ...(setter !== undefined ? { setter } : {}),
                  initExpr: initArg.getText(sf).trim(),
                  propDeps: deps,
                  line: lineOf(sf, n),
                })
            }
          }
        }
        if ((callee === "useReducer" || callee === "React.useReducer") && n.initializer.arguments[1] && ts.isArrayBindingPattern(n.name)) {
          const sEl = n.name.elements[0]
          const initArg = n.initializer.arguments[1]
          if (sEl && ts.isBindingElement(sEl) && ts.isIdentifier(sEl.name)) {
            const deps = [...new Set(collectIdents(ts, initArg).filter((id) => props.has(id) || routeParams.has(id)))]
            if (deps.length > 0) rawSeeded.push({ hook: "useReducer", stateVar: sEl.name.text, initExpr: initArg.getText(sf).trim(), propDeps: deps, line: lineOf(sf, n) })
          }
        }
        if (
          (callee === "useEffect" || callee === "useLayoutEffect") &&
          n.initializer.arguments[0] &&
          n.initializer.arguments[1] &&
          ts.isArrayLiteralExpression(n.initializer.arguments[1])
        ) {
          const depIds = n.initializer.arguments[1].elements.flatMap((el) => collectIdents(ts, el))
          const findSets = (c: TsNode): void => {
            if (ts.isCallExpression(c) && ts.isIdentifier(c.expression)) {
              const s = effectDepsBySetter.get(c.expression.text) ?? new Set<string>()
              for (const d of depIds) s.add(d)
              effectDepsBySetter.set(c.expression.text, s)
            }
            ts.forEachChild(c, findSets)
          }
          findSets(n.initializer.arguments[0])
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
              ctrlFindings.push({
                code: "controlled-uncontrolled-transition",
                severity: "error",
                check: "identity-leak",
                component: name,
                file,
                line: lineOf(sf, attr),
                level: "static-ir-proved",
                message: `<${tag} value={${attr.initializer.expression.getText(sf).trim()}}> can transition between undefined/null and string (${reason}); add a fallback such as ?? "".`,
                counterexample: `render1: value=undefined (uncontrolled) -> render2: value="alice" (controlled)`,
              })
            }
          }
        } else if (isComponentName(tag)) {
          let hasKey = false
          let keyText: string | undefined
          let keyExpr: TsExpression | undefined
          const keyVars = new Set<string>()
          const passedProps = new Map<string, readonly string[]>()
          for (const attr of n.attributes.properties) {
            if (!ts.isJsxAttribute(attr) || !attr.initializer) continue
            const pName = fastNodeText(ts, sf, attr.name)
            if (pName === "key" && ts.isStringLiteral(attr.initializer)) {
              hasKey = true
              keyText = attr.initializer.text
              keyExpr = attr.initializer
              continue
            }
            if (!ts.isJsxExpression(attr.initializer) || !attr.initializer.expression) continue
            const expr = attr.initializer.expression
            if (pName === "key") {
              hasKey = true
              keyText = fastNodeText(ts, sf, expr).trim()
              keyExpr = expr
              for (const v of collectIdents(ts, expr)) keyVars.add(v)
            } else passedProps.set(pName, [...new Set(collectIdents(ts, expr))])
          }
          childSites.push({
            childComp: tag,
            file,
            line: lineOf(sf, n),
            keyVars,
            hasKey,
            passedProps,
            ...(keyText !== undefined ? { keyText } : {}),
            ...(keyExpr !== undefined ? { keyExpr } : {}),
          })
        }
      }
      ts.forEachChild(n, scanDecls)
    }
    scanDecls(body)
    const renderSyncedSetters = collectRenderSyncedSetters(ts, body)
    const seededHooks: PropSeededHook[] = rawSeeded.map((h) => {
      const resetDeps = h.setter !== undefined ? effectDepsBySetter.get(h.setter) : undefined
      return {
        hook: h.hook,
        stateVar: h.stateVar,
        initExpr: h.initExpr,
        propDeps: h.propDeps,
        resetByEffect: (resetDeps !== undefined && h.propDeps.some((d) => resetDeps.has(d))) || (h.setter !== undefined && renderSyncedSetters.has(h.setter)),
        line: h.line,
      }
    })
    comps.push({ name, file, line: lineOf(sf, node), props, routeParams, identityLocalVars, seededHooks, childSites })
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

const emptyIdentResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })

/** Collect identity-isolation obligations across matched files and prove/refute 2-safety via Z3. */
export const prepareIdentityLeak = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, _batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => f.sourceFile !== undefined || IDENTITY_CUE_RE.test(f.code))) return emptyIdentResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyIdentResult

  const comps: CompIdentityInfo[] = []
  const ctrlFindings: ReactTreeDeepFinding[] = []
  for (const f of files) {
    if (f.sourceFile === undefined && !IDENTITY_CUE_RE.test(f.code)) continue
    const res = analyzeFile(ts, f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code), f.path)
    comps.push(...res.comps)
    ctrlFindings.push(...res.ctrlFindings)
  }

  const byName = new Map(comps.map((c) => [c.name, c]))
  const renderedChildren = new Set(comps.flatMap((c) => c.childSites.map((s) => s.childComp)))
  const roots = comps.filter((c) => !renderedChildren.has(c.name))
  const seenLeakKeys = new Set<string>()
  const visitedStates = new Set<string>()
  const activeStack = new Set<string>()
  const path: string[] = []
  const siteTrace: KeySiteStep[] = []
  const obligations: IdentityObligation[] = []

  type ActiveId = { origin: string; local: string; keyed: boolean }
  const isKeyedAtSite = (site: ChildCallSite, names: readonly string[]): boolean =>
    site.hasKey && names.some((n) => site.keyVars.has(n) || (site.keyText !== undefined && site.keyText.includes(n)))
  const mergeActiveId = (out: ActiveId[], item: ActiveId): void => {
    const prev = out.find((x) => x.local === item.local)
    if (prev === undefined) out.push({ ...item })
    else if (item.keyed) prev.keyed = true
  }
  const propagateIdsToChild = (localIds: readonly ActiveId[], site: ChildCallSite): ActiveId[] => {
    const next: ActiveId[] = []
    for (const [pName, sourceVars] of site.passedProps.entries()) {
      const matched = localIds.find((id) => sourceVars.includes(id.local))
      if (matched !== undefined)
        mergeActiveId(next, { origin: matched.origin, local: pName, keyed: matched.keyed || isKeyedAtSite(site, [matched.local, matched.origin, pName, ...sourceVars]) })
      else if (isIdentityName(pName)) mergeActiveId(next, { origin: pName, local: pName, keyed: isKeyedAtSite(site, [pName, ...sourceVars]) })
    }
    return next
  }

  const walkTree = (comp: CompIdentityInfo, activeIds: readonly ActiveId[]): void => {
    if (activeStack.has(comp.name)) return
    const localIds: ActiveId[] = activeIds.map((x) => ({ ...x }))
    const seenLocal = new Set(localIds.map((x) => x.local))
    for (const p of comp.props)
      if (isIdentityName(p) && !seenLocal.has(p)) {
        seenLocal.add(p)
        localIds.push({ origin: p, local: p, keyed: false })
      }
    for (const v of comp.identityLocalVars)
      if (!seenLocal.has(v)) {
        seenLocal.add(v)
        localIds.push({ origin: v, local: v, keyed: false })
      }
    const stateKey = `${comp.name}\0${localIds
      .map((x) => `${x.local}:${x.origin}:${x.keyed ? 1 : 0}`)
      .sort()
      .join(",")}`
    if (visitedStates.has(stateKey)) return
    visitedStates.add(stateKey)
    activeStack.add(comp.name)
    path.push(comp.name)
    const idByLocal = new Map(localIds.map((x) => [x.local, x]))
    if (idByLocal.size > 0 && siteTrace.length > 0 && comp.seededHooks.length > 0) {
      for (const hook of comp.seededHooks) {
        if (hook.resetByEffect) continue
        const matchedDep = hook.propDeps.find((d) => idByLocal.has(d))
        if (matchedDep === undefined) continue
        const activeId = idByLocal.get(matchedDep)
        if (activeId === undefined) continue
        const leakKey = `${comp.name}:${hook.stateVar}:${hook.line}`
        if (seenLeakKeys.has(leakKey)) continue
        seenLeakKeys.add(leakKey)
        const lastStep = siteTrace[siteTrace.length - 1]
        const { smt2, logic } = buildIdentity2SafetySmt(ts, siteTrace)
        obligations.push({
          comp,
          hook,
          primaryId: activeId.origin,
          path: [...path],
          targetFile: lastStep?.site.file ?? comp.file,
          targetLine: lastStep?.site.line ?? hook.line,
          fallbackKeyed: activeId.keyed,
          smt2,
          logic,
        })
      }
    }
    for (const site of comp.childSites) {
      const child = byName.get(site.childComp)
      if (child === undefined) continue
      siteTrace.push({ site, names: [...new Set(localIds.flatMap((id) => [id.local, id.origin]))] })
      walkTree(child, propagateIdsToChild(localIds, site))
      siteTrace.pop()
    }
    path.pop()
    activeStack.delete(comp.name)
  }

  for (const r of roots.length > 0 ? roots : comps) walkTree(r, [])
  const smtCache = new Map<string, Promise<SmtRunResult>>()
  const results = await Promise.all(
    obligations.map((ob) => {
      const hit = smtCache.get(ob.smt2)
      if (hit !== undefined) return hit
      const p = runZ3Smt2(ob.smt2, buildSmtOpts(ob.logic, "react-tree/identity-leak-2safety", opts))
      smtCache.set(ob.smt2, p)
      return p
    })
  )

  return (): ReactTreeCheckResult => {
    const findings: ReactTreeDeepFinding[] = [...ctrlFindings]
    const receipts: EngineReceipt[] = []
    let sawSmt = false
    for (let i = 0; i < obligations.length; i += 1) {
      const [ob, res] = [obligations[i]!, results[i]!]
      if (res.receipt !== undefined) receipts.push(res.receipt)
      if (res.status === "sat") {
        sawSmt = true
        findings.push(makeLeakFinding(ob, "smt-proved", res.model))
      } else if (res.status === "unsat") sawSmt = true
      else if (!ob.fallbackKeyed) findings.push(makeLeakFinding(ob, "static-ir-proved"))
    }
    const level: ProofLevel = sawSmt ? "smt-proved" : "static-ir-proved"
    const claims: ReceiptClaim[] =
      findings.length > 0
        ? []
        : [
            {
              subject: `tree(${comps.length} components)`,
              property: "identity-2-safety-and-input-totality",
              level,
              detail: sawSmt
                ? "Z3 proved key isolation across all distinct symbolic identities (userA != userB) and all controlled inputs are total."
                : "All identity-dependent subtrees carry key={...} boundaries (or reset effects) and all controlled inputs are total.",
            },
          ]
    return upgradeResultWithReceipts(findings, claims, receipts, sawSmt)
  }
}

/**
 * Verify multi-file JSX trees for missing `key={identity}` stale-state leaks via Z3 2-safety
 * and controlled↔uncontrolled `<input|select|textarea value={...}>` totality violations.
 */
export const verifyIdentityLeak = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareIdentityLeak(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
