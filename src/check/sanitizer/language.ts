// Interned regular-language derivatives over UTF-16 code units. The empty
// word belongs to a residual precisely when the current output is accepted.
type WordNode = { readonly id: number; readonly nullable: boolean } & (
  | { readonly kind: "empty" | "unit" }
  | { readonly kind: "letter"; readonly test: (c: string) => boolean }
  | { readonly kind: "union" | "meet" | "concat"; readonly parts: readonly WordNode[] }
  | { readonly kind: "star" | "negative"; readonly base: WordNode }
)

export type Language = WordNode
export class LanguageLimit extends Error {}

export class Derivatives {
  private nodes = new Map<string, Language>()
  private edges = new Map<Language, Map<string, Language>>()
  private intern(key: string, create: (id: number) => Language): Language {
    const old = this.nodes.get(key)
    if (old) return old
    if (this.nodes.size >= 100000) throw new LanguageLimit("Regular language node budget reached.")
    const item = create(this.nodes.size)
    this.nodes.set(key, item)
    return item
  }
  readonly empty = this.intern("empty", (id) => ({ id, kind: "empty", nullable: false }))
  readonly unit = this.intern("unit", (id) => ({ id, kind: "unit", nullable: true }))
  readonly classes: ((letter: string) => boolean)[] = []
  letter(key: string, test: (letter: string) => boolean): Language {
    return this.intern("letter/" + key, (id) => {
      this.classes.push(test)
      return { kind: "letter", id, nullable: false, test }
    })
  }
  readonly any = this.letter("ANY", () => true)
  readonly all = this.star(this.any)

  concat(...items: Language[]): Language {
    if (items.includes(this.empty)) return this.empty
    const parts = items.flatMap((item) => (item.kind === "concat" ? item.parts : item === this.unit ? [] : [item]))
    if (parts.length <= 1) return parts[0] ?? this.unit
    if (parts.length > 8192) throw new LanguageLimit("Regular language concatenation budget reached.")
    return this.intern("concat/" + parts.map((item) => item.id).join(","), (id) => ({ id, kind: "concat", nullable: parts.every((item) => item.nullable), parts }))
  }
  private boolean(kind: "union" | "meet", items: readonly Language[]): Language {
    const absorbing = kind === "union" ? this.all : this.empty
    const identity = kind === "union" ? this.empty : this.all
    if (items.includes(absorbing)) return absorbing
    const parts = [...new Set(items.flatMap((item) => (item.kind === kind ? item.parts : item === identity ? [] : [item])))].sort((a, b) => a.id - b.id)
    if (parts.length <= 1) return parts[0] ?? identity
    const nullable = kind === "union" ? parts.some((item) => item.nullable) : parts.every((item) => item.nullable)
    return this.intern(kind + "/" + parts.map((item) => item.id).join(","), (id) => ({ id, kind, nullable, parts }))
  }
  union(items: readonly Language[]): Language {
    return this.boolean("union", items)
  }
  meet(a: Language, b: Language): Language {
    return this.boolean("meet", [a, b])
  }
  star(base: Language): Language {
    if (base === this.unit || base === this.empty) return this.unit
    if (base.kind === "star") return base
    return this.intern("star/" + base.id, (id) => ({ kind: "star", base, nullable: true, id }))
  }
  negative(base: Language): Language {
    if (base === this.empty) return this.all
    if (base === this.all) return this.empty
    if (base.kind === "negative") return base.base
    return this.intern("negative/" + base.id, (id) => ({ kind: "negative", base, nullable: !base.nullable, id }))
  }
  step(item: Language, c: string): Language {
    const edges = this.edges.get(item) ?? new Map<string, Language>()
    const old = edges.get(c)
    if (old) return old
    const result = this.derive(item, c)
    edges.set(c, result)
    this.edges.set(item, edges)
    return result
  }
  private derive(item: Language, c: string): Language {
    switch (item.kind) {
      case "unit":
      case "empty":
        return this.empty
      case "letter":
        return item.test(c) ? this.unit : this.empty
      case "star":
        return this.concat(this.step(item.base, c), item)
      case "negative":
        return this.negative(this.step(item.base, c))
      case "union":
      case "meet":
        return this.boolean(
          item.kind,
          item.parts.map((p) => this.step(p, c))
        )
      case "concat": {
        const choices: Language[] = []
        for (let i = 0; i < item.parts.length; i++) {
          const head = item.parts[i]!
          choices.push(this.concat(this.step(head, c), ...item.parts.slice(i + 1)))
          if (!head.nullable) break
        }
        return this.union(choices)
      }
    }
  }
  read(node: Language, word: string): Language {
    let residual = node
    for (let i = 0; i < word.length; i++) residual = this.step(residual, word[i]!)
    return residual
  }
}
