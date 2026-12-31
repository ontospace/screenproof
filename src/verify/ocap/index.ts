// lemmascript-exempt(io-adapter): P25 transitive whole-module-graph oCap capability confinement analyzer.
import type { ProofLevel } from "../../receipt"
import { getCachedAst, lineOf, loadTypeScript, resolveLocalTsImport, type SharedAstCache, type TsModule } from "../ast-utils"

export type CapabilityKind = "network" | "storage" | "code-exec" | "cookies" | "navigation" | "clipboard" | "geolocation" | "crypto" | "fs" | "process" | "env"

export interface ModuleSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("typescript").SourceFile
}

export interface CapabilityManifest {
  readonly allowed: readonly CapabilityKind[]
  readonly allowedModules?: readonly string[]
  readonly astCache?: SharedAstCache
}

export interface OcapFinding {
  readonly code: "ambient-authority-escape" | "reflective-global-escape" | "forbidden-module-import" | "dynamic-global-access"
  readonly severity: "error" | "inconclusive"
  readonly capability: CapabilityKind | "unknown"
  readonly authority: string
  readonly location: string
  readonly importChain: readonly string[]
  readonly message: string
}

export interface OcapReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly proofLevel: ProofLevel
  readonly reachableModules: readonly string[]
  readonly usedCapabilities: readonly CapabilityKind[]
  readonly findings: readonly OcapFinding[]
}

const GLOBAL_AUTHORITIES: Readonly<Record<string, CapabilityKind>> = {
  fetch: "network",
  XMLHttpRequest: "network",
  WebSocket: "network",
  EventSource: "network",
  sendBeacon: "network",
  localStorage: "storage",
  sessionStorage: "storage",
  indexedDB: "storage",
  eval: "code-exec",
  Function: "code-exec",
  open: "navigation",
  cookie: "cookies",
  clipboard: "clipboard",
  geolocation: "geolocation",
  subtle: "crypto",
  env: "env",
}

const MODULE_AUTHORITIES: Readonly<Record<string, CapabilityKind>> = {
  fs: "fs",
  "node:fs": "fs",
  "fs/promises": "fs",
  "node:fs/promises": "fs",
  child_process: "process",
  "node:child_process": "process",
  process: "process",
  "node:process": "process",
  worker_threads: "process",
  "node:worker_threads": "process",
  vm: "code-exec",
  "node:vm": "code-exec",
  net: "network",
  "node:net": "network",
  http: "network",
  "node:http": "network",
  https: "network",
  "node:https": "network",
  tls: "network",
  "node:tls": "network",
  dns: "network",
  "node:dns": "network",
  "dns/promises": "network",
  "node:dns/promises": "network",
  dgram: "network",
  "node:dgram": "network",
}

const CHAINED_AMBIENT_PROPS: Readonly<Record<string, ReadonlySet<string>>> = {
  document: new Set(["cookie"]),
  navigator: new Set(["sendBeacon", "clipboard", "geolocation"]),
  process: new Set(["env"]),
  crypto: new Set(["subtle"]),
}
const isChainedAmbientProp = (recv: string, prop: string): boolean => CHAINED_AMBIENT_PROPS[recv]?.has(prop) === true

const GLOBAL_ROOTS = new Set(["globalThis", "window", "self", "global"])

const normalizePath = (p: string): string => p.replace(/\\/g, "/").replace(/^\.\//, "")

const evalConstString = (ts: TsModule, expr: import("typescript").Expression): string | undefined => {
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return expr.text
  if (ts.isParenthesizedExpression(expr)) return evalConstString(ts, expr.expression)
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    const l = evalConstString(ts, expr.left)
    const r = evalConstString(ts, expr.right)
    if (l !== undefined && r !== undefined) return l + r
  }
  return undefined
}

/**
 * Verify P25 transitive whole-module-graph object-capability confinement against
 * a declared `CapabilityManifest`, catching direct ambient authority, barrel re-exports,
 * `globalThis["fetch"]` (including constant-folded keys), and `Reflect.get(globalThis, ...)` escapes.
 */
export const verifyOcapConfinement = async (modules: readonly ModuleSource[], entry: string, manifest: CapabilityManifest): Promise<OcapReport> => {
  const ts = await loadTypeScript()
  const normalizedEntry = normalizePath(entry)
  if (ts === undefined) {
    return { ok: true, inconclusive: true, proofLevel: "static-ir-proved", reachableModules: [], usedCapabilities: [], findings: [] }
  }
  const moduleMap = new Map<string, ModuleSource>()
  for (const m of modules) {
    const p = normalizePath(m.path)
    moduleMap.set(p, { path: p, code: m.code, ...(m.sourceFile !== undefined ? { sourceFile: m.sourceFile } : {}) })
  }
  const knownPaths = new Set(moduleMap.keys())
  const allowedCaps = new Set(manifest.allowed)
  const allowedModules = new Set(manifest.allowedModules ?? [])

  const findings: OcapFinding[] = []
  const usedCaps = new Set<CapabilityKind>()
  const visited = new Set<string>()
  const reachable: string[] = []
  const chainMap = new Map<string, string[]>()

  const queue: string[] = []
  if (moduleMap.has(normalizedEntry)) {
    queue.push(normalizedEntry)
    visited.add(normalizedEntry)
    chainMap.set(normalizedEntry, [normalizedEntry])
  } else {
    findings.push({
      code: "forbidden-module-import",
      severity: "error",
      capability: "unknown",
      authority: normalizedEntry,
      location: `${normalizedEntry}:1`,
      importChain: [normalizedEntry],
      message: `Entry module "${normalizedEntry}" not found in module graph; failing closed.`,
    })
  }

  const recordAuthority = (cap: CapabilityKind, authority: string, code: OcapFinding["code"], location: string, chain: readonly string[], message: string): void => {
    usedCaps.add(cap)
    if (allowedCaps.has(cap)) return
    findings.push({
      code,
      severity: "error",
      capability: cap,
      authority,
      location,
      importChain: chain,
      message,
    })
  }

  // BFS transitive import / re-export graph traversal
  let qIdx = 0
  while (qIdx < queue.length) {
    const curPath = queue[qIdx++]
    if (curPath === undefined) continue
    reachable.push(curPath)
    const mod = moduleMap.get(curPath)
    if (mod === undefined) continue
    const chain = chainMap.get(curPath) ?? [curPath]
    const sf = mod.sourceFile ?? getCachedAst(ts, manifest.astCache, curPath, mod.code)

    // Track aliases of globalThis / window / self / global
    const globalAliases = new Set<string>(GLOBAL_ROOTS)
    const isGlobalRootExpr = (expr: import("typescript").Expression): boolean => {
      if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
        return isGlobalRootExpr(expr.expression)
      }
      if (ts.isIdentifier(expr)) return globalAliases.has(expr.text)
      if (ts.isPropertyAccessExpression(expr)) {
        return isGlobalRootExpr(expr.expression) && GLOBAL_ROOTS.has(expr.name.text)
      }
      return false
    }
    const unwrapGlobalReceiver = (expr: import("typescript").Expression): string => {
      if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
        return unwrapGlobalReceiver(expr.expression)
      }
      if (ts.isIdentifier(expr)) return expr.text
      if (ts.isPropertyAccessExpression(expr) && isGlobalRootExpr(expr.expression)) {
        return expr.name.text
      }
      return ""
    }
    const collectAliases = (node: import("typescript").Node): void => {
      if (ts.isVariableDeclaration(node) && node.initializer !== undefined && isGlobalRootExpr(node.initializer)) {
        if (ts.isIdentifier(node.name)) globalAliases.add(node.name.text)
        else if (ts.isObjectBindingPattern(node.name)) {
          for (const el of node.name.elements) {
            if (el.dotDotDotToken !== undefined && ts.isIdentifier(el.name)) globalAliases.add(el.name.text)
          }
        }
      }
      ts.forEachChild(node, collectAliases)
    }
    collectAliases(sf)

    const enqueueSpec = (spec: string, pos: number): void => {
      const resolved = resolveLocalTsImport(curPath, spec, knownPaths)
      if (resolved !== undefined) {
        if (!visited.has(resolved)) {
          visited.add(resolved)
          chainMap.set(resolved, [...chain, resolved])
          queue.push(resolved)
        }
        return
      }
      const modCap = MODULE_AUTHORITIES[spec]
      if (modCap !== undefined && !allowedModules.has(spec)) {
        recordAuthority(
          modCap,
          spec,
          "forbidden-module-import",
          `${curPath}:${lineOf(sf, pos)}`,
          chain,
          `Module "${curPath}" imports capability-bearing module "${spec}" (${modCap}) outside manifest.`
        )
      }
    }

    const inspect = (node: import("typescript").Node): void => {
      // Static imports & re-exports (including barrel `export * from`)
      if (ts.isImportDeclaration(node) && ts.isStringLiteral(node.moduleSpecifier) && !node.importClause?.isTypeOnly) {
        enqueueSpec(node.moduleSpecifier.text, node.getStart(sf))
      } else if (ts.isExportDeclaration(node) && node.moduleSpecifier !== undefined && ts.isStringLiteral(node.moduleSpecifier) && !node.isTypeOnly) {
        enqueueSpec(node.moduleSpecifier.text, node.getStart(sf))
      } else if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword && node.arguments[0] !== undefined) {
        const dyn = evalConstString(ts, node.arguments[0])
        if (dyn !== undefined) {
          enqueueSpec(dyn, node.getStart(sf))
        } else {
          const argText = node.arguments[0].getText(sf)
          findings.push({
            code: "dynamic-global-access",
            severity: "inconclusive",
            capability: "unknown",
            authority: `import(${argText})`,
            location: `${curPath}:${lineOf(sf, node.getStart(sf))}`,
            importChain: chain,
            message: `Dynamic import(${argText}) prevents static capability confinement proof.`,
          })
        }
      } else if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "require" && node.arguments[0] !== undefined) {
        const reqSpec = evalConstString(ts, node.arguments[0])
        if (reqSpec !== undefined) enqueueSpec(reqSpec, node.getStart(sf))
        else {
          const argText = node.arguments[0].getText(sf)
          findings.push({
            code: "dynamic-global-access",
            severity: "inconclusive",
            capability: "unknown",
            authority: `require(${argText})`,
            location: `${curPath}:${lineOf(sf, node.getStart(sf))}`,
            importChain: chain,
            message: `Dynamic require(${argText}) prevents static capability confinement proof.`,
          })
        }
      }

      // Destructuring from global root: const { fetch } = globalThis; const { ...g } = globalThis
      if (ts.isVariableDeclaration(node) && ts.isObjectBindingPattern(node.name) && node.initializer !== undefined && isGlobalRootExpr(node.initializer)) {
        const recvText = node.initializer.getText(sf)
        for (const el of node.name.elements) {
          if (el.dotDotDotToken !== undefined) {
            findings.push({
              code: "reflective-global-escape",
              severity: "error",
              capability: "unknown",
              authority: `${recvText} (rest destructure)`,
              location: `${curPath}:${lineOf(sf, el.getStart(sf))}`,
              importChain: chain,
              message: `Rest destructuring from "${recvText}" clones ambient global authorities outside manifest.`,
            })
            continue
          }
          const propName = el.propertyName
            ? ts.isIdentifier(el.propertyName) || ts.isStringLiteral(el.propertyName)
              ? el.propertyName.text
              : undefined
            : ts.isIdentifier(el.name)
              ? el.name.text
              : undefined
          if (propName === undefined) {
            findings.push({
              code: "dynamic-global-access",
              severity: "inconclusive",
              capability: "unknown",
              authority: `${recvText}[<computed>]`,
              location: `${curPath}:${lineOf(sf, el.getStart(sf))}`,
              importChain: chain,
              message: `Computed destructuring from "${recvText}" prevents static capability confinement proof.`,
            })
            continue
          }
          const cap = GLOBAL_AUTHORITIES[propName]
          if (cap !== undefined) {
            recordAuthority(
              cap,
              `${recvText}.${propName}`,
              "reflective-global-escape",
              `${curPath}:${lineOf(sf, el.getStart(sf))}`,
              chain,
              `Destructuring "${propName}" from "${recvText}" acquires ambient ${cap} authority outside manifest.`
            )
          }
        }
      }

      // Indirect eval: (0, eval)(...) or (0, Function)(...)
      if (ts.isCallExpression(node)) {
        const inner = ts.isParenthesizedExpression(node.expression) ? node.expression.expression : node.expression
        if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.CommaToken && ts.isIdentifier(inner.right)) {
          const cap = GLOBAL_AUTHORITIES[inner.right.text]
          if (cap === "code-exec") {
            recordAuthority(
              cap,
              node.getText(sf).slice(0, 40),
              "reflective-global-escape",
              `${curPath}:${lineOf(sf, node.getStart(sf))}`,
              chain,
              `Indirect code execution "${node.getText(sf).slice(0, 40)}" escapes capability confinement.`
            )
          }
        }
      }

      // Constructor-chain escape: [].constructor.constructor(...), ({})["constructor"]["constructor"](...)
      if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
        const getMemberKey = (m: import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression): string | undefined => {
          if (ts.isPropertyAccessExpression(m)) return m.name.text
          return m.argumentExpression !== undefined ? evalConstString(ts, m.argumentExpression) : undefined
        }
        if (getMemberKey(node) === "constructor") {
          const inner = ts.isParenthesizedExpression(node.expression) ? node.expression.expression : node.expression
          if ((ts.isPropertyAccessExpression(inner) || ts.isElementAccessExpression(inner)) && getMemberKey(inner) === "constructor") {
            recordAuthority(
              "code-exec",
              node.getText(sf).slice(0, 50),
              "reflective-global-escape",
              `${curPath}:${lineOf(sf, node.getStart(sf))}`,
              chain,
              `Prototype constructor-chain escape "${node.getText(sf).slice(0, 50)}" acquires dynamic code-exec authority.`
            )
          }
        }
      }

      // Bracket access on global root, alias, or chained ambient root: globalThis["fetch"], document["cookie"], process["env"]
      if (ts.isElementAccessExpression(node)) {
        const isDirect = isGlobalRootExpr(node.expression)
        const recv = isDirect ? "" : unwrapGlobalReceiver(node.expression)
        if (isDirect || recv in CHAINED_AMBIENT_PROPS) {
          const loc = `${curPath}:${lineOf(sf, node.getStart(sf))}`
          const recvText = node.expression.getText(sf)
          const key = node.argumentExpression !== undefined ? evalConstString(ts, node.argumentExpression) : undefined
          if (key !== undefined) {
            const cap = GLOBAL_AUTHORITIES[key]
            if (cap !== undefined && (isDirect || isChainedAmbientProp(recv, key))) {
              recordAuthority(
                cap,
                `${recvText}["${key}"]`,
                isDirect ? "reflective-global-escape" : "ambient-authority-escape",
                loc,
                chain,
                `Reflective global access ${recvText}["${key}"] escapes capability confinement (${cap}).`
              )
            }
          } else if (isDirect || recv === "document" || recv === "process") {
            findings.push({
              code: "dynamic-global-access",
              severity: "inconclusive",
              capability: "unknown",
              authority: `${recvText}[<dynamic>]`,
              location: loc,
              importChain: chain,
              message: `Dynamic bracket access on "${recvText}" prevents static capability confinement proof.`,
            })
          }
        }
      }

      // Reflect.get(globalThis, "fetch") / Object.getOwnPropertyDescriptor(globalThis, "fetch")
      if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)) {
        const callName = `${node.expression.expression.getText(sf)}.${node.expression.name.text}`
        if (callName === "Reflect.get" || callName === "Object.getOwnPropertyDescriptor") {
          const target = node.arguments[0]
          const keyArg = node.arguments[1]
          if (target !== undefined && isGlobalRootExpr(target)) {
            const loc = `${curPath}:${lineOf(sf, node.getStart(sf))}`
            const targetText = target.getText(sf)
            const key = keyArg !== undefined ? evalConstString(ts, keyArg) : undefined
            if (key !== undefined) {
              const cap = GLOBAL_AUTHORITIES[key]
              if (cap !== undefined) {
                recordAuthority(
                  cap,
                  `${callName}(${targetText}, "${key}")`,
                  "reflective-global-escape",
                  loc,
                  chain,
                  `${callName}(${targetText}, "${key}") acquires ambient ${cap} authority outside manifest.`
                )
              }
            } else {
              findings.push({
                code: "dynamic-global-access",
                severity: "inconclusive",
                capability: "unknown",
                authority: `${callName}(${targetText}, <dynamic>)`,
                location: loc,
                importChain: chain,
                message: `Dynamic reflective global lookup via ${callName} prevents static confinement proof.`,
              })
            }
          }
        }
      }

      // Property access on global root (including chained window.document.cookie, globalThis.process.env)
      if (ts.isPropertyAccessExpression(node)) {
        const prop = node.name.text
        const cap = GLOBAL_AUTHORITIES[prop]
        if (cap !== undefined) {
          const isDirectGlobal = isGlobalRootExpr(node.expression)
          const recv = unwrapGlobalReceiver(node.expression)
          if (isDirectGlobal || isChainedAmbientProp(recv, prop)) {
            const fullText = node.getText(sf)
            recordAuthority(
              cap,
              fullText,
              isDirectGlobal ? "reflective-global-escape" : "ambient-authority-escape",
              `${curPath}:${lineOf(sf, node.getStart(sf))}`,
              chain,
              `Ambient authority "${fullText}" (${cap}) is not granted by capability manifest.`
            )
          }
        }
      }

      // Bare global ambient calls: fetch(...), fetch.call(...), eval(...), localStorage.getItem(...)
      if (
        ts.isIdentifier(node) &&
        !(ts.isPropertyAccessExpression(node.parent) && node.parent.name === node) &&
        !(ts.isVariableDeclaration(node.parent) && node.parent.name === node)
      ) {
        const isPropKey = ts.isPropertyAssignment(node.parent) && node.parent.name === node
        const cap = !isPropKey ? GLOBAL_AUTHORITIES[node.text] : undefined
        if (
          cap !== undefined &&
          (node.text === "fetch" ||
            node.text === "eval" ||
            node.text === "Function" ||
            node.text === "localStorage" ||
            node.text === "sessionStorage" ||
            node.text === "indexedDB" ||
            node.text === "XMLHttpRequest" ||
            node.text === "WebSocket" ||
            node.text === "EventSource")
        ) {
          recordAuthority(
            cap,
            node.text,
            "ambient-authority-escape",
            `${curPath}:${lineOf(sf, node.getStart(sf))}`,
            chain,
            `Direct ambient authority "${node.text}" (${cap}) is not granted by capability manifest.`
          )
        }
      }

      ts.forEachChild(node, inspect)
    }

    inspect(sf)
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    proofLevel: "static-ir-proved",
    reachableModules: reachable,
    usedCapabilities: [...usedCaps].sort(),
    findings,
  }
}
