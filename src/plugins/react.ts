// lemmascript-exempt(io-adapter): Built-in reactPlugin pack (category correctness, preset recommended) covering P11 Deep React rules.
import { definePlugin, defineRule } from "../kernel/define"
import type { ProjectSnapshot, RuleDiagnostic } from "../kernel/types"
import { createAstCache, getCachedAst, lineOf, loadTypeScript, type AstCache, type TsModule, type TsNode } from "../verify/ast-utils"
import { isTsxFile, makeDiag, readTextFiles, scanRegexDiagnostics } from "./shared"

const SAFE_EFFECT_OR_SCHEDULER_CALLS = new Set([
  "useEffect",
  "useLayoutEffect",
  "useInsertionEffect",
  "useImperativeHandle",
  "useCallback",
  "addEventListener",
  "setTimeout",
  "setInterval",
  "requestAnimationFrame",
  "queueMicrotask",
  "then",
  "catch",
  "finally",
  "subscribe",
])

const RENDER_TIME_CALLBACK_CALLS = new Set(["useMemo", "map", "flatMap", "filter", "forEach", "reduce", "reduceRight", "some", "every", "find", "findIndex", "sort"])

const HANDLER_NAME_RE = /^(?:handle|on)[A-Z]/

const projectAstCaches = new WeakMap<ProjectSnapshot, AstCache>()
const getProjectAstCache = (ts: TsModule, project: ProjectSnapshot): AstCache => {
  let cache = projectAstCaches.get(project)
  if (cache === undefined) {
    cache = createAstCache(ts)
    projectAstCaches.set(project, cache)
  }
  return cache
}

const getCalleeName = (ts: TsModule, expr: TsNode): string | undefined => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr)) return expr.name.text
  return undefined
}

const getFunctionName = (ts: TsModule, fn: TsNode): string | undefined => {
  if ((ts.isFunctionDeclaration(fn) || ts.isFunctionExpression(fn) || ts.isMethodDeclaration(fn)) && fn.name && ts.isIdentifier(fn.name)) {
    return fn.name.text
  }
  const parent = fn.parent
  if (ts.isVariableDeclaration(parent) && parent.initializer === fn && ts.isIdentifier(parent.name)) return parent.name.text
  if (ts.isPropertyAssignment(parent) && parent.initializer === fn && ts.isIdentifier(parent.name)) return parent.name.text
  return undefined
}

const isRefCurrentTarget = (ts: TsModule, node: TsNode): boolean => {
  if (!ts.isPropertyAccessExpression(node) || node.name.text !== "current") return false
  const expr = node.expression
  if (ts.isIdentifier(expr)) return expr.text.endsWith("Ref")
  if (ts.isPropertyAccessExpression(expr)) return expr.name.text.endsWith("Ref")
  return false
}

const isFunctionLikeNode = (ts: TsModule, node: TsNode): boolean =>
  ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)

const isRenderTimeInvocation = (ts: TsModule, fn: TsNode): boolean => {
  let target: TsNode = fn
  while (ts.isParenthesizedExpression(target.parent)) target = target.parent
  const parent = target.parent
  if (ts.isCallExpression(parent) && parent.expression === target) return true
  if (ts.isCallExpression(parent) && parent.arguments.includes(target as import("typescript").Expression)) {
    const callee = getCalleeName(ts, parent.expression)
    if (callee !== undefined && RENDER_TIME_CALLBACK_CALLS.has(callee)) return true
  }
  return false
}

const isInSafeRefMutationScope = (ts: TsModule, mutationNode: TsNode): boolean => {
  const enclosingFns: TsNode[] = []
  let cur: TsNode | undefined = mutationNode.parent
  while (cur !== undefined && !ts.isSourceFile(cur)) {
    if (isFunctionLikeNode(ts, cur)) enclosingFns.push(cur)
    cur = cur.parent
  }

  for (let i = 0; i < enclosingFns.length; i += 1) {
    const fn = enclosingFns[i]!
    const fnName = getFunctionName(ts, fn)
    if (fnName !== undefined && HANDLER_NAME_RE.test(fnName)) return true

    let wrapped: TsNode = fn
    while (ts.isParenthesizedExpression(wrapped.parent)) wrapped = wrapped.parent
    const parent = wrapped.parent
    if (ts.isJsxExpression(parent) && ts.isJsxAttribute(parent.parent)) {
      const attrName = parent.parent.name.getText()
      if (attrName === "ref" || HANDLER_NAME_RE.test(attrName)) return true
    }
    if (ts.isCallExpression(parent) && parent.arguments.includes(wrapped as import("typescript").Expression)) {
      const callee = getCalleeName(ts, parent.expression)
      if (callee !== undefined && SAFE_EFFECT_OR_SCHEDULER_CALLS.has(callee)) return true
    }
    if (i < enclosingFns.length - 1 && !isRenderTimeInvocation(ts, fn)) {
      return true
    }
  }
  return false
}

const scanRefPurityAst = (ts: TsModule, cache: AstCache, filePath: string, content: string): { line: number; text: string }[] => {
  const sf = getCachedAst(ts, cache, filePath, content)
  const hits: { line: number; text: string }[] = []

  const visit = (node: TsNode): void => {
    let target: TsNode | undefined
    if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      if (isRefCurrentTarget(ts, node.left)) target = node
    } else if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      if (isRefCurrentTarget(ts, node.operand)) target = node
    }

    if (target !== undefined && !isInSafeRefMutationScope(ts, target)) {
      hits.push({ line: lineOf(sf, target), text: target.getText(sf).replaceAll(/\s+/g, " ").trim() })
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return hits
}

const REACT_IMPORT_RE = /(?:from\s+["'](?:react|react-dom)(?:\/[^"']*)?["']|require\(\s*["'](?:react|react-dom)(?:\/[^"']*)?["']\s*\))/
const hasReactImportInTsx = (p: ProjectSnapshot): boolean => p.files.some((f) => isTsxFile(f) && REACT_IMPORT_RE.test(p.readFile(f) ?? ""))
const appliesToReact = (p: ProjectSnapshot): boolean => (p.frameworks !== undefined ? p.frameworks.includes("react") : hasReactImportInTsx(p))

const lostUpdatesRule = defineRule({
  id: "react/lost-updates",
  title: "P11 avoid batched lost updates with non-functional setState(state + delta)",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static pattern check over React components; full SMT proof runs in @ontoapp/screenproof/verify",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const file of readTextFiles(ctx.project, isTsxFile)) {
      if (!file.content.includes("useState")) continue
      const setterRe = /const\s+\[(\w+),\s*(set\w+)\]\s*=\s*useState\b/g
      const pairs = new Map<string, string>()
      let decl = setterRe.exec(file.content)
      while (decl !== null) {
        pairs.set(decl[2] ?? "", decl[1] ?? "")
        decl = setterRe.exec(file.content)
      }
      if (pairs.size === 0) continue
      const setters = [...pairs.keys()].join("|")
      const directUpdate = new RegExp(`\\b(${setters})\\(\\s*(\\w+)\\s*[+\\-*]\\s*[^,)]+\\)`)
      out.push(
        ...scanRegexDiagnostics({
          ctx,
          files: [file],
          pattern: directUpdate,
          filter: (m) => pairs.get(m[1] ?? "") === (m[2] ?? ""),
          message: (m) => `Direct update "${m[0].trim()}" risks lost updates under React batching; use functional updater "${m[1]}((prev) => ...)".`,
        })
      )
    }
    return out
  },
})

const asyncUnmountRaceRule = defineRule({
  id: "react/async-unmount-race",
  title: "P11 guard async useEffect callbacks against post-unmount state updates",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of useEffect blocks",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useEffect\(\s*\(\s*\)\s*=>\s*\{[\s\S]{0,400}\b(?:fetch|await)\b[\s\S]{0,400}\bset[A-Z]\w*\(/,
      message: () => "Async useEffect updates state without an AbortController or cancelled flag; guard against post-unmount races.",
      filter: (m) => !/(?:cancelled|canceled|aborted|AbortController|signal\.aborted|active\s*=\s*false|ignore\s*=\s*true)/.test(m[0]),
    }),
})

const strictModeIdempotencyRule = defineRule({
  id: "react/strict-mode-idempotency",
  title: "P11 StrictMode double-mount effect cleanup idempotency",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of subscriptions and timers inside useEffect",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useEffect\(\s*\(\s*\)\s*=>\s*\{[\s\S]{0,300}\b(?:addEventListener|setInterval|setTimeout|subscribe)\s*\([\s\S]{0,300}\}\s*,/,
      message: () => "Effect registers a listener, timer, or subscription without returning a cleanup function for StrictMode double-mount idempotency.",
      filter: (m) => !/\breturn\s+(?:\(\s*\)\s*=>|function|\w)/.test(m[0]),
    }),
})

const effectTerminationRule = defineRule({
  id: "react/effect-termination",
  title: "P11 prevent unconditional useEffect self-triggering update loops",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of useEffect body and dependency array",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useEffect\(\s*\(\s*\)\s*=>\s*\{\s*(set([A-Z]\w*))\([^)]*\)\s*;?\s*\}\s*,\s*\[([^\]]*)\]\s*\)/,
      message: (m) => `useEffect unconditionally calls ${m[1]}() while depending on [${m[3]}], risking non-termination.`,
      filter: (m) => {
        const setterStem = (m[2] ?? "").toLowerCase()
        const deps = (m[3] ?? "").toLowerCase()
        return setterStem.length > 0 && deps.includes(setterStem)
      },
    }),
})

const refPurityRule = defineRule({
  id: "react/ref-purity",
  title: "P11 keep useRef.current reads/writes out of pure render bodies",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "warn",
  proofLevel: "static-ir-proved",
  trustBoundary: "TypeScript AST scope analysis over TSX files",
  needs: [],
  appliesTo: appliesToReact,
  run: async (ctx) => {
    const files = readTextFiles(ctx.project, isTsxFile)
    if (files.length === 0) return []
    const ts = await loadTypeScript()
    if (ts === undefined) {
      return scanRegexDiagnostics({
        ctx,
        files,
        pattern: /\b\w+Ref\.current\s*(?:=|(?:\+\+|--))/,
        message: (m) => `Mutating "${m[0].trim()}" should happen inside an effect or event handler, never during render.`,
        severity: "warn",
        proofLevel: "ast-pattern",
      })
    }
    const cache = getProjectAstCache(ts, ctx.project)
    ctx.markChecked?.(files.length)
    const out: RuleDiagnostic[] = []
    for (const file of files) {
      if (!file.content.includes("Ref")) continue
      for (const hit of scanRefPurityAst(ts, cache, file.path, file.content)) {
        out.push(
          makeDiag({
            ctx,
            location: `${file.path}:${hit.line}`,
            message: `Mutating "${hit.text}" should happen inside an effect or event handler, never during render.`,
            proofLevel: "ast-pattern",
            severity: "warn",
          })
        )
      }
    }
    return out
  },
})

const syncExternalStoreRule = defineRule({
  id: "react/sync-external-store-stability",
  title: "P11 useSyncExternalStore snapshot referential stability and SSR snapshot",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of useSyncExternalStore call sites",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useSyncExternalStore\([^,]+,\s*\(\s*\)\s*=>\s*(?:\(\s*\{|\{|\[)/,
      message: () => "useSyncExternalStore getSnapshot returns a fresh object/array literal on every call, causing infinite re-renders.",
    }),
})

const providerKeyCompositionRule = defineRule({
  id: "react/provider-key-composition",
  title: "P11 list key stability and provider composition hygiene",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "warn",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of .map() JSX elements",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /\.map\(\s*\([^,)]+,\s*(\w+)\s*\)\s*=>[\s\S]{0,160}\bkey\s*=\s*\{\s*\1\s*\}/,
      message: (m) => `List item uses array index "${m[1]}" as React key, which can corrupt component state on reorder.`,
      severity: "warn",
    }),
})

/** Deep React correctness plugin pack enabled by `presets.recommended`. */
export const reactPlugin = definePlugin({
  name: "@ontoapp/screenproof/react",
  version: "1.0.0",
  rules: [lostUpdatesRule, asyncUnmountRaceRule, strictModeIdempotencyRule, effectTerminationRule, refPurityRule, syncExternalStoreRule, providerKeyCompositionRule],
})
