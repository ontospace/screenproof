// Git behavioral diff helper comparing statechart, route, and exported API snapshots across refs.
import { execFileSync } from "node:child_process"
import { diffStatecharts } from "../check/statechart/diff"
import type { Statechart, StatechartDiff } from "../check/statechart/types"
import * as ts from "../lang/ts"

export interface RouteSnapshotEntry {
  readonly id: string
  readonly pattern: string
  readonly authRequired?: boolean
}

export interface BehavioralSnapshot {
  readonly statecharts?: Readonly<Record<string, Statechart>>
  readonly routes?: readonly RouteSnapshotEntry[]
  readonly exports?: readonly string[]
}

export interface RouteDiff {
  readonly added: readonly string[]
  readonly removed: readonly string[]
  readonly authChanged: readonly { readonly id: string; readonly before: boolean; readonly after: boolean }[]
}

export interface ApiExportDiff {
  readonly added: readonly string[]
  readonly removed: readonly string[]
}

export interface BehavioralDiffReport {
  readonly equivalent: boolean
  readonly statecharts: Readonly<Record<string, StatechartDiff>>
  readonly addedStatecharts: readonly string[]
  readonly removedStatecharts: readonly string[]
  readonly routes: RouteDiff
  readonly exports: ApiExportDiff
}

export interface GitBehavioralDiffOptions {
  readonly cwd: string
  readonly baseRef: string
  readonly headRef: string
  readonly snapshotPaths?: readonly string[]
  readonly apiEntryPaths?: readonly string[]
}

const isSafeGitRef = (ref: string): boolean => ref.length > 0 && !ref.startsWith("-") && !/[\0\r\n]/.test(ref)

const readFilesAtRef = (cwd: string, ref: string, relPaths: readonly string[]): Map<string, string> => {
  const out = new Map<string, string>()
  if (relPaths.length === 0) return out
  if (!isSafeGitRef(ref)) throw new Error(`Unsafe git ref: ${ref}`)
  for (const relPath of relPaths) {
    if (relPath.startsWith("-") || relPath.includes("\0") || relPath.includes("\n") || relPath.includes("\r")) {
      throw new Error(`Unsafe git ref or path: ${ref}:${relPath}`)
    }
  }
  let buf: Buffer
  try {
    buf = execFileSync("git", ["cat-file", "--batch"], {
      cwd,
      input: relPaths.map((p) => `${ref}:${p}\n`).join(""),
      maxBuffer: 64 * 1024 * 1024,
      stdio: ["pipe", "pipe", "pipe"],
    })
  } catch {
    return out
  }
  let offset = 0
  for (const relPath of relPaths) {
    if (offset >= buf.length) break
    const nl = buf.indexOf(0x0a, offset)
    if (nl === -1) break
    const header = buf.subarray(offset, nl).toString("utf8")
    offset = nl + 1
    if (header.endsWith(" missing")) continue
    const size = Number.parseInt(header.split(" ")[2] ?? "", 10)
    if (!Number.isFinite(size) || size < 0 || offset + size > buf.length) break
    out.set(relPath, buf.subarray(offset, offset + size).toString("utf8"))
    offset += size + 1
  }
  return out
}

const listFilesAtRef = (cwd: string, ref: string): readonly string[] => {
  if (!isSafeGitRef(ref)) throw new Error(`Unsafe git ref: ${ref}`)
  try {
    const out = execFileSync("git", ["ls-tree", "-r", "--name-only", ref], {
      cwd,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    })
    return out
      .split("\n")
      .map((line) => line.trim())
      .filter((line) => line.length > 0)
  } catch {
    return []
  }
}

const collectBindingNames = (name: ts.BindingName, out: Set<string>): void => {
  if (ts.isIdentifier(name)) {
    if (name.text.length > 0 && name.text !== "default") out.add(name.text)
    return
  }
  for (const element of name.elements) {
    if (ts.isBindingElement(element)) collectBindingNames(element.name, out)
  }
}

const hasModifier = (node: ts.Node, kind: ts.SyntaxKind): boolean => ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === kind) ?? false)

const extractExportedNames = async (source: string, filePath: string): Promise<readonly string[]> => {
  const sf = await ts.parseSource(filePath, source)
  const names = new Set<string>()
  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt)) {
      if (stmt.exportClause !== undefined && ts.isNamedExports(stmt.exportClause)) {
        for (const element of stmt.exportClause.elements) {
          if (element.name.text.length > 0 && element.name.text !== "default") names.add(element.name.text)
        }
      }
      continue
    }
    if (!hasModifier(stmt, ts.SyntaxKind.ExportKeyword) || hasModifier(stmt, ts.SyntaxKind.DefaultKeyword)) continue
    if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) collectBindingNames(decl.name, names)
    } else if (
      (ts.isFunctionDeclaration(stmt) ||
        ts.isClassDeclaration(stmt) ||
        ts.isInterfaceDeclaration(stmt) ||
        ts.isTypeAliasDeclaration(stmt) ||
        ts.isEnumDeclaration(stmt) ||
        ts.isModuleDeclaration(stmt)) &&
      stmt.name !== undefined &&
      ts.isIdentifier(stmt.name) &&
      stmt.name.text !== "default"
    ) {
      names.add(stmt.name.text)
    }
  }
  return [...names].sort()
}

const diffRoutes = (before: readonly RouteSnapshotEntry[], after: readonly RouteSnapshotEntry[]): RouteDiff => {
  const beforeMap = new Map<string, RouteSnapshotEntry>()
  const afterMap = new Map<string, RouteSnapshotEntry>()
  for (const r of before) beforeMap.set(`${r.id}:${r.pattern}`, r)
  for (const r of after) afterMap.set(`${r.id}:${r.pattern}`, r)
  const added = [...afterMap.keys()].filter((k) => !beforeMap.has(k)).sort()
  const removed = [...beforeMap.keys()].filter((k) => !afterMap.has(k)).sort()
  const authChanged: { readonly id: string; readonly before: boolean; readonly after: boolean }[] = []
  for (const [key, b] of beforeMap.entries()) {
    const a = afterMap.get(key)
    if (a === undefined) continue
    const bAuth = b.authRequired === true
    const aAuth = a.authRequired === true
    if (bAuth !== aAuth) authChanged.push({ id: b.id, before: bAuth, after: aAuth })
  }
  return { added, removed, authChanged }
}

const diffExports = (before: readonly string[], after: readonly string[]): ApiExportDiff => {
  const bSet = new Set(before)
  const aSet = new Set(after)
  return {
    added: [...aSet].filter((x) => !bSet.has(x)).sort(),
    removed: [...bSet].filter((x) => !aSet.has(x)).sort(),
  }
}

/** Pure behavioral snapshot diff across statecharts, routes, and exported API names. */
export const diffBehavioralSnapshots = (before: BehavioralSnapshot, after: BehavioralSnapshot): BehavioralDiffReport => {
  const bCharts = before.statecharts ?? {}
  const aCharts = after.statecharts ?? {}
  const addedStatecharts = Object.keys(aCharts)
    .filter((k) => !Object.hasOwn(bCharts, k))
    .sort()
  const removedStatecharts = Object.keys(bCharts)
    .filter((k) => !Object.hasOwn(aCharts, k))
    .sort()
  const statecharts: Record<string, StatechartDiff> = {}
  let chartsEquivalent = addedStatecharts.length === 0 && removedStatecharts.length === 0
  for (const key of Object.keys(bCharts)) {
    const bChart = bCharts[key]
    const aChart = aCharts[key]
    if (bChart === undefined || aChart === undefined) continue
    const d = diffStatecharts(bChart, aChart)
    statecharts[key] = d
    if (!d.equivalent) chartsEquivalent = false
  }
  const routes = diffRoutes(before.routes ?? [], after.routes ?? [])
  const exportsDiff = diffExports(before.exports ?? [], after.exports ?? [])
  const equivalent =
    chartsEquivalent &&
    routes.added.length === 0 &&
    routes.removed.length === 0 &&
    routes.authChanged.length === 0 &&
    exportsDiff.added.length === 0 &&
    exportsDiff.removed.length === 0
  return { equivalent, statecharts, addedStatecharts, removedStatecharts, routes, exports: exportsDiff }
}

const loadSnapshotAtRef = async (cwd: string, ref: string, files: readonly string[], apiEntryPaths: readonly string[]): Promise<BehavioralSnapshot> => {
  const statecharts: Record<string, Statechart> = {}
  const routes: RouteSnapshotEntry[] = []
  const exportSet = new Set<string>()
  const statechartFiles = files.filter((file) => /statechart\.json$/i.test(file))
  const routeFiles = files.filter((file) => !/statechart\.json$/i.test(file) && /routes\.json$/i.test(file))
  const wantedPaths = [...new Set([...statechartFiles, ...routeFiles, ...apiEntryPaths])]
  const contents = readFilesAtRef(cwd, ref, wantedPaths)

  for (const file of statechartFiles) {
    const raw = contents.get(file)
    if (raw === undefined) continue
    try {
      statecharts[file] = JSON.parse(raw) as Statechart
    } catch {
      // Ignore unparseable snapshot files.
    }
  }
  for (const file of routeFiles) {
    const raw = contents.get(file)
    if (raw === undefined) continue
    try {
      const parsed = JSON.parse(raw) as { readonly routes?: readonly RouteSnapshotEntry[] }
      if (Array.isArray(parsed.routes)) routes.push(...parsed.routes)
    } catch {
      // Ignore unparseable route files.
    }
  }
  for (const entry of apiEntryPaths) {
    const raw = contents.get(entry)
    if (raw === undefined) continue
    for (const name of await extractExportedNames(raw, entry)) exportSet.add(name)
  }

  return { statecharts, routes, exports: [...exportSet].sort() }
}

/** Compare behavioral statechart, route table, and API export snapshots between two git refs. */
export const diffGitBehavior = async (options: GitBehavioralDiffOptions): Promise<BehavioralDiffReport> => {
  if (!isSafeGitRef(options.baseRef) || !isSafeGitRef(options.headRef)) {
    throw new Error("git refs must be non-empty and must not start with '-'")
  }
  const baseFiles = options.snapshotPaths ?? listFilesAtRef(options.cwd, options.baseRef)
  const headFiles = options.snapshotPaths ?? listFilesAtRef(options.cwd, options.headRef)
  const apiEntries = options.apiEntryPaths ?? ["src/index.ts"]
  const before = await loadSnapshotAtRef(options.cwd, options.baseRef, baseFiles, apiEntries)
  const after = await loadSnapshotAtRef(options.cwd, options.headRef, headFiles, apiEntries)
  return diffBehavioralSnapshots(before, after)
}
