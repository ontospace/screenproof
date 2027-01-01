/** Strip Dafny line/block comments, regular strings, verbatim @"..." strings, and '...' char literals while keeping newlines. */
export const stripDafnyComments = (dfy: string): string => {
  const len = dfy.length
  let out = ""
  let i = 0
  while (i < len) {
    const ch = dfy[i]
    const next = i + 1 < len ? dfy[i + 1] : ""
    if (ch === "/" && next === "/") {
      while (i < len && dfy[i] !== "\n") i += 1
      continue
    }
    if (ch === "/" && next === "*") {
      i += 2
      let depth = 1
      while (i < len && depth > 0) {
        if (dfy[i] === "/" && dfy[i + 1] === "*") {
          depth++
          i += 2
        } else if (dfy[i] === "*" && dfy[i + 1] === "/") {
          depth--
          i += 2
        } else {
          if (dfy[i] === "\n") out += "\n"
          i++
        }
      }
      out += " "
      continue
    }
    if (ch === "@" && next === '"') {
      out += '""'
      i += 2
      while (i < len) {
        if (dfy[i] === '"' && i + 1 < len && dfy[i + 1] === '"') {
          i += 2
          continue
        }
        if (dfy[i] === '"') {
          i += 1
          break
        }
        if (dfy[i] === "\n") out += "\n"
        i += 1
      }
      continue
    }
    if (ch === '"') {
      out += '""'
      i += 1
      while (i < len) {
        if (dfy[i] === "\\") {
          i += 2
          continue
        }
        if (dfy[i] === '"') {
          i += 1
          break
        }
        if (dfy[i] === "\n") out += "\n"
        i += 1
      }
      continue
    }
    if (ch === "'" && (i === 0 || !/[A-Za-z0-9_?']/.test(dfy[i - 1] ?? ""))) {
      out += "''"
      i += 1
      while (i < len) {
        if (dfy[i] === "\\") {
          i += 2
          continue
        }
        if (dfy[i] === "'") {
          i += 1
          break
        }
        if (dfy[i] === "\n") {
          out += "\n"
          i += 1
          break
        }
        i += 1
      }
      continue
    }
    out += ch ?? ""
    i += 1
  }
  return out
}
