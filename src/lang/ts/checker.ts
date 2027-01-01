// Checker facade over the async tsrs API. Each query resolves the declarations of the symbols it returns,
// so callers read symbols and types as plain data and await only the query itself.
import type * as ast from "tsrs/ast"
import type {
  Checker as RemoteChecker,
  IndexInfo as RemoteIndexInfo,
  NodeHandle,
  Project as RemoteProject,
  Signature as RemoteSignature,
  Symbol as RemoteSymbol,
  Type as RemoteType,
} from "tsrs/async"
import { ElementFlags, IndexKind, SignatureKind, SymbolFlags, TypeFlags } from "./compat"

export interface Symbol {
  readonly id: number
  readonly name: string
  readonly escapedName: string
  readonly flags: SymbolFlags
  readonly declarations: readonly ast.Declaration[] | undefined
  readonly valueDeclaration: ast.Declaration | undefined
  getName(): string
  getFlags(): SymbolFlags
  getDeclarations(): readonly ast.Declaration[] | undefined
  getParent(): Promise<Symbol | undefined>
  getExports(): Promise<ReadonlyMap<string, Symbol>>
  getMembers(): Promise<ReadonlyMap<string, Symbol>>
}

export interface Signature {
  readonly declaration: ast.Node | undefined
  readonly parameters: readonly Symbol[]
  getParameters(): readonly Symbol[]
  getDeclaration(): ast.Node | undefined
  getReturnType(): Promise<Type>
}

export interface IndexInfo {
  readonly keyType: Type
  readonly type: Type
  readonly isReadonly: boolean
}

export interface TupleShape {
  readonly readonly: boolean
  /** Elements before the first rest or variadic element. */
  readonly fixedLength: number
  readonly minLength: number
  readonly hasRestElement: boolean
  readonly elementFlags: readonly number[]
}

export interface Type {
  readonly id: number
  readonly flags: TypeFlags
  readonly symbol: Symbol | undefined
  readonly aliasSymbol: Symbol | undefined
  /** Members of a union or an intersection. */
  readonly types: readonly Type[]
  /** Value of a literal type. */
  readonly value: string | number | boolean | bigint | undefined
  readonly intrinsicName: string | undefined
  /** Set for tuple types only. */
  readonly tuple: TupleShape | undefined
  getSymbol(): Symbol | undefined
  getFlags(): TypeFlags
  isUnion(): boolean
  isIntersection(): boolean
  isUnionOrIntersection(): boolean
  isLiteral(): boolean
  isStringLiteral(): this is Type & { readonly value: string }
  isNumberLiteral(): this is Type & { readonly value: number }
  isTypeParameter(): boolean
  isClassOrInterface(): boolean
  getProperties(): Promise<readonly Symbol[]>
  getProperty(name: string): Promise<Symbol | undefined>
  getCallSignatures(): Promise<readonly Signature[]>
  getConstructSignatures(): Promise<readonly Signature[]>
  getNonNullableType(): Promise<Type>
  getNumberIndexType(): Promise<Type | undefined>
  getStringIndexType(): Promise<Type | undefined>
  getConstraint(): Promise<Type | undefined>
  getBaseTypes(): Promise<readonly Type[] | undefined>
}

const remoteSymbols = new WeakMap<Symbol, RemoteSymbol>()
const remoteTypes = new WeakMap<Type, RemoteType>()
const remoteSignatures = new WeakMap<Signature, RemoteSignature>()
const remoteSymbol = (symbol: Symbol): RemoteSymbol => remoteSymbols.get(symbol)!
const remoteType = (type: Type): RemoteType => remoteTypes.get(type)!

type Maybe<T> = T | undefined

const childrenOf = (node: ast.Node): ast.Node[] => {
  const out: ast.Node[] = [...(node.jsDoc ?? [])]
  node.forEachChild((child) => void out.push(child))
  return out
}
const pairNodes = (from: ast.Node, to: ast.Node, pairs: WeakMap<ast.Node, ast.Node>): void => {
  const queue: (readonly [ast.Node, ast.Node])[] = [[from, to]]
  for (const [left, right] of queue) {
    if (left.kind !== right.kind || left.pos !== right.pos || left.end !== right.end) throw new Error("Two trees of one text have different shapes")
    pairs.set(left, right)
    const others = childrenOf(right)
    for (const [index, child] of childrenOf(left).entries()) queue.push([child, others[index]!])
  }
}

/** Mirrors the checker methods that the verifiers use. */
const tupleShape = ({ readonly, fixedLength, elementFlags }: Omit<TupleShape, "minLength" | "hasRestElement">): TupleShape => ({
  readonly,
  fixedLength,
  elementFlags,
  minLength: elementFlags.filter((flag) => (flag & (ElementFlags.Required | ElementFlags.Variadic)) !== 0).length,
  hasRestElement: elementFlags.some((flag) => (flag & ElementFlags.Variable) !== 0),
})

/** Keep each answer. A program never changes, and a request to the compiler process costs far more than a lookup. */
const remember = <K extends WeakKey, V>(ask: (key: K) => Promise<V>): ((key: K) => Promise<V>) => {
  const answers = new WeakMap<K, Promise<V>>()
  return (key) => {
    const known = answers.get(key)
    if (known !== undefined) return known
    const answer = ask(key)
    answers.set(key, answer)
    answer.catch(() => answers.delete(key))
    return answer
  }
}

export class TypeChecker {
  private readonly symbols = new WeakMap<RemoteSymbol, Promise<Symbol>>()
  private readonly types = new Map<number, Promise<Type>>()
  private readonly signatures = new WeakMap<RemoteSignature, Promise<Signature>>()
  private readonly translated = new WeakMap<ast.SourceFile, WeakMap<ast.Node, ast.Node>>()

  constructor(
    private readonly remote: RemoteChecker,
    private readonly project: RemoteProject,
    private readonly files: ReadonlyMap<string, ast.SourceFile>,
    /** Replace server paths in text with the paths of the caller. */
    private readonly text: (text: string) => string
  ) {}

  /** The node of this program that matches `node`. Another tree of the same path and text has the same shape. */
  private own<T extends ast.Node>(node: T): T {
    const from = node.getSourceFile()
    const to = this.files.get(String(from.fileName))
    if (to === from) return node
    if (to === undefined || to.text !== from.text) throw new Error(`The program does not contain this version of ${from.fileName}`)
    let pairs = this.translated.get(from)
    if (pairs === undefined) {
      pairs = new WeakMap()
      pairNodes(from, to, pairs)
      this.translated.set(from, pairs)
    }
    const match = pairs.get(node)
    if (match === undefined) throw new Error(`No matching node at ${from.fileName}:${node.pos}`)
    return match as T
  }

  private async node(handle: Maybe<NodeHandle>): Promise<Maybe<ast.Node>> {
    return handle === undefined ? undefined : await handle.resolve(this.project)
  }

  private symbol(raw: RemoteSymbol): Promise<Symbol> {
    const hit = this.symbols.get(raw)
    if (hit !== undefined) return hit
    const made = this.makeSymbol(raw)
    this.symbols.set(raw, made)
    return made
  }

  private async makeSymbol(raw: RemoteSymbol): Promise<Symbol> {
    const found = (await Promise.all(raw.declarations.map((handle) => this.node(handle)))).filter((node): node is ast.Declaration => node !== undefined)
    const value = (await this.node(raw.valueDeclaration)) as Maybe<ast.Declaration>
    // As in TypeScript, only the global `undefined` has an empty list, and other symbols without a declaration have none.
    const declarations = found.length === 0 && raw.name !== "undefined" ? undefined : found
    const table = async (entries: ReadonlyMap<unknown, RemoteSymbol>): Promise<ReadonlyMap<string, Symbol>> =>
      new Map(await Promise.all([...entries].map(async ([name, symbol]) => [String(name), await this.symbol(symbol)] as const)))
    const name = this.text(raw.name)
    const symbol: Symbol = {
      id: raw.id,
      name,
      escapedName: this.text(String(raw.escapedName)),
      flags: raw.flags,
      declarations,
      valueDeclaration: value,
      getName: () => name,
      getFlags: () => raw.flags,
      getDeclarations: () => declarations,
      getParent: async () => this.maybeSymbol(await raw.getParent()),
      getExports: async () => table(await raw.getExports()),
      getMembers: async () => table(await raw.getMembers()),
    }
    remoteSymbols.set(symbol, raw)
    return symbol
  }

  private async maybeSymbol(raw: Maybe<RemoteSymbol>): Promise<Maybe<Symbol>> {
    return raw === undefined ? undefined : await this.symbol(raw)
  }
  private allSymbols(raw: readonly RemoteSymbol[]): Promise<Symbol[]> {
    return Promise.all(raw.map((symbol) => this.symbol(symbol)))
  }

  private type(raw: RemoteType): Promise<Type> {
    const hit = this.types.get(raw.id)
    if (hit !== undefined) return hit
    const made = this.makeType(raw)
    this.types.set(raw.id, made)
    return made
  }

  private async makeType(raw: RemoteType): Promise<Type> {
    const union = raw.isUnionType()
    const intersection = raw.isIntersectionType()
    const [symbol, aliasSymbol, members, target] = await Promise.all([
      raw.getSymbol().then((found) => this.maybeSymbol(found)),
      raw.getAliasSymbol().then((found) => this.maybeSymbol(found)),
      // A union or intersection never contains itself directly, so this recursion ends at its leaves.
      raw.isUnionType() || raw.isIntersectionType() ? raw.getTypes().then((found) => Promise.all(found.map((member) => this.type(member)))) : [],
      raw.isTupleType() ? raw.getTarget() : undefined,
    ])
    const is = (flag: TypeFlags): boolean => (raw.flags & flag) !== 0
    const type: Type = {
      id: raw.id,
      flags: raw.flags,
      symbol,
      aliasSymbol,
      types: members,
      value: raw.isLiteralType() && !is(TypeFlags.BooleanLiteral) ? raw.value : undefined,
      // tsrs gives a boolean literal a value. TypeScript gives it an intrinsic name.
      intrinsicName: raw.isIntrinsicType() ? raw.intrinsicName : is(TypeFlags.BooleanLiteral) ? String((raw as { readonly value?: unknown }).value) : undefined,
      tuple: target === undefined ? undefined : tupleShape(target),
      getSymbol: () => symbol,
      getFlags: () => raw.flags,
      isUnion: () => union,
      isIntersection: () => intersection,
      isUnionOrIntersection: () => union || intersection,
      isLiteral: () => raw.isLiteralType(),
      isStringLiteral: (): this is Type & { readonly value: string } => is(TypeFlags.StringLiteral),
      isNumberLiteral: (): this is Type & { readonly value: number } => is(TypeFlags.NumberLiteral),
      isTypeParameter: () => is(TypeFlags.TypeParameter),
      isClassOrInterface: () => raw.isClassOrInterface(),
      getProperties: async () => this.allSymbols(await raw.getProperties()),
      getProperty: async (name) => this.maybeSymbol(await raw.getProperty(name)),
      getCallSignatures: async () => this.allSignatures(await raw.getCallSignatures()),
      getConstructSignatures: async () => this.allSignatures(await raw.getConstructSignatures()),
      getNonNullableType: async () => this.type(await raw.getNonNullableType()),
      getNumberIndexType: async () => this.maybeType(await raw.getNumberIndexType()),
      getStringIndexType: async () => this.maybeType(await raw.getStringIndexType()),
      getConstraint: async () => (raw.isTypeParameter() ? this.maybeType(await raw.getConstraint()) : undefined),
      getBaseTypes: async () => {
        const bases = await raw.getBaseTypes()
        return bases === undefined ? undefined : await this.allTypes(bases)
      },
    }
    remoteTypes.set(type, raw)
    return type
  }

  private async maybeType(raw: Maybe<RemoteType>): Promise<Maybe<Type>> {
    return raw === undefined ? undefined : await this.type(raw)
  }
  private allTypes(raw: readonly RemoteType[]): Promise<Type[]> {
    return Promise.all(raw.map((type) => this.type(type)))
  }

  private signature(raw: RemoteSignature): Promise<Signature> {
    const hit = this.signatures.get(raw)
    if (hit !== undefined) return hit
    const made = (async (): Promise<Signature> => {
      const [declaration, parameters] = await Promise.all([this.node(raw.declaration), raw.getParameters().then((found) => this.allSymbols(found))])
      const signature: Signature = {
        declaration,
        parameters,
        getParameters: () => parameters,
        getDeclaration: () => declaration,
        getReturnType: async () => this.type(await this.remote.getReturnTypeOfSignature(raw)),
      }
      remoteSignatures.set(signature, raw)
      return signature
    })()
    this.signatures.set(raw, made)
    return made
  }
  private allSignatures(raw: readonly RemoteSignature[]): Promise<Signature[]> {
    return Promise.all(raw.map((signature) => this.signature(signature)))
  }
  private async maybeSignature(raw: Maybe<RemoteSignature>): Promise<Maybe<Signature>> {
    return raw === undefined ? undefined : await this.signature(raw)
  }

  readonly getSymbolAtLocation = remember(async (node: ast.Node): Promise<Maybe<Symbol>> => {
    return this.maybeSymbol(await this.remote.getSymbolAtLocation(this.own(node)))
  })
  readonly getTypeAtLocation = remember(async (node: ast.Node): Promise<Type> => {
    return this.type(await this.remote.getTypeAtLocation(this.own(node)))
  })
  readonly getShorthandAssignmentValueSymbol = remember(async (node: ast.Node): Promise<Maybe<Symbol>> => {
    return this.maybeSymbol(await this.remote.getShorthandAssignmentValueSymbol(this.own(node)))
  })
  readonly getExportSpecifierLocalTargetSymbol = remember(async (node: ast.ExportSpecifier | ast.Identifier): Promise<Maybe<Symbol>> => {
    return this.maybeSymbol(await this.remote.getExportSpecifierLocalTargetSymbol(this.own(node)))
  })
  readonly getAliasedSymbol = remember(async (symbol: Symbol): Promise<Symbol> => {
    return this.symbol(await this.remote.getAliasedSymbol(remoteSymbol(symbol)))
  })
  readonly getImmediateAliasedSymbol = remember(async (symbol: Symbol): Promise<Maybe<Symbol>> => {
    return this.maybeSymbol(await this.remote.getImmediateAliasedSymbol(remoteSymbol(symbol)))
  })
  readonly getExportsOfModule = remember(async (symbol: Symbol): Promise<readonly Symbol[]> => {
    return this.allSymbols(await this.remote.getExportsOfModule(remoteSymbol(symbol)))
  })
  readonly getTypeOfSymbol = remember(async (symbol: Symbol): Promise<Type> => {
    return this.type(await this.remote.getTypeOfSymbol(remoteSymbol(symbol)))
  })
  async getTypeOfSymbolAtLocation(symbol: Symbol, node: ast.Node): Promise<Type> {
    return this.type(await this.remote.getTypeOfSymbolAtLocation(remoteSymbol(symbol), this.own(node)))
  }
  readonly getTypeFromTypeNode = remember(async (node: ast.TypeNode): Promise<Type> => {
    return this.type(await this.remote.getTypeFromTypeNode(this.own(node)))
  })
  async typeToString(type: Type, enclosing?: ast.Node): Promise<string> {
    return this.text(await this.remote.typeToString(remoteType(type), enclosing && this.own(enclosing)))
  }
  async isArrayType(type: Type): Promise<boolean> {
    return this.remote.isArrayType(remoteType(type))
  }
  async isTupleType(type: Type): Promise<boolean> {
    return this.remote.isTupleType(remoteType(type))
  }
  async isTypeAssignableTo(source: Type, target: Type): Promise<boolean> {
    return this.remote.isTypeAssignableTo(remoteType(source), remoteType(target))
  }
  getPropertiesOfType(type: Type): Promise<readonly Symbol[]> {
    return type.getProperties()
  }
  getPropertyOfType(type: Type, name: string): Promise<Maybe<Symbol>> {
    return type.getProperty(name)
  }
  readonly getIndexInfosOfType = remember(async (type: Type): Promise<readonly IndexInfo[]> => {
    const infos: readonly RemoteIndexInfo[] = await this.remote.getIndexInfosOfType(remoteType(type))
    return Promise.all(
      infos.map(async (info) => {
        const [keyType, valueType] = await Promise.all([this.type(info.keyType), this.type(info.valueType)])
        return { keyType, type: valueType, isReadonly: info.isReadonly }
      })
    )
  })
  getIndexTypeOfType(type: Type, kind: number): Promise<Maybe<Type>> {
    return kind === IndexKind.Number ? type.getNumberIndexType() : type.getStringIndexType()
  }
  readonly getTypeArguments = remember(async (type: Type): Promise<readonly Type[]> => {
    const raw = remoteType(type)
    return raw.isTypeReference() ? this.allTypes(await this.remote.getTypeArguments(raw)) : []
  })
  readonly getAwaitedType = remember(async (type: Type): Promise<Maybe<Type>> => {
    return this.maybeType(await this.remote.getAwaitedType(remoteType(type)))
  })
  readonly getNonNullableType = remember(async (type: Type): Promise<Type> => {
    return type.getNonNullableType()
  })
  readonly getResolvedSignature = remember(async (node: ast.CallLikeExpression): Promise<Maybe<Signature>> => {
    return this.maybeSignature(await this.remote.getResolvedSignature(this.own(node)))
  })
  readonly getSignatureFromDeclaration = remember(async (node: ast.SignatureDeclaration): Promise<Maybe<Signature>> => {
    return this.maybeSignature(await this.remote.getSignatureFromDeclaration(this.own(node)))
  })
  getSignaturesOfType(type: Type, kind: number): Promise<readonly Signature[]> {
    return kind === SignatureKind.Call ? type.getCallSignatures() : type.getConstructSignatures()
  }
  getReturnTypeOfSignature(signature: Signature): Promise<Type> {
    return signature.getReturnType()
  }
  async resolveName(name: string, location: ast.Node | undefined, meaning: SymbolFlags, excludeGlobals: boolean): Promise<Maybe<Symbol>> {
    return this.maybeSymbol(await this.remote.resolveName(name, meaning, location && this.own(location), excludeGlobals))
  }
  readonly getConstantValue = remember(async (node: ast.EnumMember | ast.PropertyAccessExpression | ast.ElementAccessExpression): Promise<string | number | undefined> => {
    return this.remote.getConstantValue(this.own(node))
  })
  async getStringType(): Promise<Type> {
    return this.type(await this.remote.getStringType())
  }
  async getNumberType(): Promise<Type> {
    return this.type(await this.remote.getNumberType())
  }
  async getBigIntType(): Promise<Type> {
    return this.type(await this.remote.getBigIntType())
  }
  readonly getBaseConstraintOfType = remember(async (type: Type): Promise<Maybe<Type>> => {
    return this.maybeType(await this.remote.getBaseConstraintOfType(remoteType(type)))
  })
  async getUndefinedType(): Promise<Type> {
    return this.type(await this.remote.getUndefinedType())
  }
}
