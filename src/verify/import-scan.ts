// O(N) linear import/export specifier scanner with zero catastrophic regex backtracking.

/**
 * O(N) linear import/export specifier scanner with zero catastrophic regex backtracking.
 * Extracts `import ... from "..."`, `import "..."`, `export ... from "..."`, and `import("...")`.
 */
export const scanImportSpecifiersLinear = (source: string): string[] => {
  const specs: string[] = []
  const n = source.length
  let i = 0

  const skipWsAndComments = (): void => {
    while (i < n) {
      const ch = source.charCodeAt(i)
      if (ch === 32 || ch === 9 || ch === 10 || ch === 13) i += 1
      else if (ch === 47 && source.charCodeAt(i + 1) === 47) {
        i += 2
        while (i < n && source.charCodeAt(i) !== 10) i += 1
      } else if (ch === 47 && source.charCodeAt(i + 1) === 42) {
        i += 2
        while (i < n && !(source.charCodeAt(i) === 42 && source.charCodeAt(i + 1) === 47)) i += 1
        i += 2
      } else break
    }
  }

  const readQuoted = (): string | undefined => {
    const q = source.charCodeAt(i)
    if (q !== 34 && q !== 39) return undefined
    i += 1
    const start = i
    while (i < n) {
      const c = source.charCodeAt(i)
      if (c === 92) {
        i += 2
        continue
      }
      if (c === q) {
        const val = source.slice(start, i)
        i += 1
        return val
      }
      if (c === 10 || c === 13) return undefined
      i += 1
    }
    return undefined
  }

  const isIdentChar = (c: number): boolean => (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c === 95 || c === 36

  while (i < n) {
    skipWsAndComments()
    if (i >= n) break
    const c = source.charCodeAt(i)
    if (c === 34 || c === 39) {
      readQuoted()
      continue
    }
    if (c === 96) {
      i += 1
      while (i < n && source.charCodeAt(i) !== 96) {
        if (source.charCodeAt(i) === 92) i += 1
        i += 1
      }
      i += 1
      continue
    }
    if (isIdentChar(c)) {
      const start = i
      while (i < n && isIdentChar(source.charCodeAt(i))) i += 1
      const word = source.slice(start, i)
      const prev = start > 0 ? source.charCodeAt(start - 1) : 0
      if ((word === "import" || word === "export") && prev !== 46) {
        skipWsAndComments()
        if (word === "import" && source.charCodeAt(i) === 40) {
          i += 1
          skipWsAndComments()
          const dyn = readQuoted()
          if (dyn) specs.push(dyn)
          continue
        }
        const direct = word === "import" ? readQuoted() : undefined
        if (direct) {
          specs.push(direct)
          continue
        }
        let braceDepth = 0
        while (i < n) {
          skipWsAndComments()
          const ch = source.charCodeAt(i)
          if (ch === 59) break
          if (ch === 123) {
            braceDepth += 1
            i += 1
            continue
          }
          if (ch === 125) {
            if (braceDepth === 0) break
            braceDepth -= 1
            i += 1
            continue
          }
          if (ch === 34 || ch === 39) {
            readQuoted()
            continue
          }
          if (braceDepth === 0 && (ch === 61 || ch === 40)) break
          if (braceDepth === 0 && isIdentChar(ch)) {
            const ws = i
            while (i < n && isIdentChar(source.charCodeAt(i))) i += 1
            const kw = source.slice(ws, i)
            if (kw === "from") {
              skipWsAndComments()
              const fromSpec = readQuoted()
              if (fromSpec) specs.push(fromSpec)
              break
            }
            if (
              word === "export" &&
              (kw === "const" || kw === "let" || kw === "var" || kw === "function" || kw === "class" || kw === "interface" || kw === "enum" || kw === "default")
            )
              break
            continue
          }
          i += 1
        }
      }
      continue
    }
    i += 1
  }
  return specs
}
