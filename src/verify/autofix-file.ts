// Read and replace a regular source file within the selected workspace.
import { randomUUID } from "node:crypto"
import {
  closeSync,
  constants,
  fchmodSync,
  fchownSync,
  fstatSync,
  lstatSync,
  openSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmSync,
  writeFileSync,
  type BigIntStats,
} from "node:fs"
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path"

export interface SourceSnapshot {
  readonly source: string
  readonly stat: BigIntStats
}

const missing = (error: unknown): boolean => {
  const code = (error as NodeJS.ErrnoException).code
  return code === "ENOENT" || code === "ELOOP" || code === "ENOTDIR"
}

export const canonicalDirectory = (path: string): string | undefined => {
  try {
    const canonical = realpathSync.native(path)
    return lstatSync(canonical).isDirectory() ? canonical : undefined
  } catch (error) {
    if (missing(error)) return undefined
    throw error
  }
}

export const sourcePathInBase = (base: string, file: string): string | undefined => {
  // The receipt may also contain URL or entity locations. Only edit supported source extensions.
  if (!/\.(?:[cm]?[jt]s|[jt]sx)$/i.test(file) || /^[a-z][a-z0-9+.-]*:\/\//i.test(file)) return undefined
  if (Array.from(file).some((char) => char.charCodeAt(0) < 32 || char.charCodeAt(0) === 127) || file.split(sep).includes("..")) return undefined
  const path = relative(base, resolve(base, file))
  return path === "" || path === ".." || path.startsWith(`..${sep}`) || isAbsolute(path) ? undefined : path
}

const sameFile = (a: BigIntStats, b: BigIntStats): boolean =>
  a.dev === b.dev &&
  a.ino === b.ino &&
  a.mode === b.mode &&
  a.uid === b.uid &&
  a.gid === b.gid &&
  a.nlink === b.nlink &&
  a.size === b.size &&
  a.mtimeNs === b.mtimeNs &&
  a.ctimeNs === b.ctimeNs

const isRegularAtPath = (path: string, stat: BigIntStats): boolean => {
  const owner = process.geteuid?.()
  return (owner === undefined || stat.uid === BigInt(owner)) && (stat.mode & 0o7000n) === 0n && stat.nlink === 1n && stat.isFile() && realpathSync.native(path) === path
}

export const readSourceSnapshot = (path: string): SourceSnapshot | undefined => {
  try {
    const initial = lstatSync(path, { bigint: true })
    if (!isRegularAtPath(path, initial)) return undefined
    const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK)
    try {
      const stat = fstatSync(fd, { bigint: true })
      if (!sameFile(initial, stat)) return undefined
      const bytes = readFileSync(fd)
      const source = bytes.toString("utf8")
      if (
        !Buffer.from(source).equals(bytes) ||
        !sameFile(stat, lstatSync(path, { bigint: true })) ||
        !sameFile(stat, fstatSync(fd, { bigint: true })) ||
        realpathSync.native(path) !== path
      )
        return undefined
      return { source, stat }
    } finally {
      closeSync(fd)
    }
  } catch (error) {
    if (missing(error)) return undefined
    throw error
  }
}

/** Replace only the file and bytes read for this repair, preserving its permissions. */
export const replaceSource = (path: string, snapshot: SourceSnapshot, next: string): boolean => {
  const parent = dirname(path)
  if (canonicalDirectory(parent) !== parent) return false
  const tmpPath = join(parent, `.screenproof-fix-${randomUUID()}.tmp`)
  const fd = openSync(tmpPath, "wx", 0o600)
  let committed = false
  try {
    try {
      writeFileSync(fd, next, "utf8")
      const tmpStat = fstatSync(fd, { bigint: true })
      if (tmpStat.uid !== snapshot.stat.uid || tmpStat.gid !== snapshot.stat.gid) fchownSync(fd, Number(snapshot.stat.uid), Number(snapshot.stat.gid))
      fchmodSync(fd, Number(snapshot.stat.mode & 0o777n))
    } finally {
      closeSync(fd)
    }
    const current = readSourceSnapshot(path)
    if (current?.source !== snapshot.source || !sameFile(current.stat, snapshot.stat)) return false
    renameSync(tmpPath, path)
    committed = true
    return true
  } finally {
    if (!committed) rmSync(tmpPath, { force: true })
  }
}
