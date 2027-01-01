// Compact synthetic ambient lib definitions so standalone single files resolve core JS/Web types with zero node_modules.
export const SYNTHETIC_LIB_PATH = "/__sp_dataflow_lib/lib.sp-dataflow.d.ts"

export const SYNTHETIC_LIB = `
type PropertyKey = string | number | symbol
type Partial<T> = { [P in keyof T]?: T[P] }
type Required<T> = { [P in keyof T]-?: T[P] }
type Readonly<T> = { readonly [P in keyof T]: T[P] }
type Pick<T, K extends keyof T> = { [P in K]: T[P] }
type Exclude<T, U> = T extends U ? never : T
type Extract<T, U> = T extends U ? T : never
type Omit<T, K extends keyof any> = Pick<T, Exclude<keyof T, K>>
type NonNullable<T> = T & {}
type Record<K extends keyof any, T> = { [P in K]: T }
type ReturnType<T extends (...args: any) => any> = T extends (...args: any) => infer R ? R : any
type Awaited<T> = T extends null | undefined ? T : T extends object & { then(onfulfilled: infer F, ...args: infer _): any } ? (F extends (value: infer V, ...args: infer _) => any ? Awaited<V> : never) : T

interface Boolean { valueOf(): boolean }
interface Function { apply(this: Function, thisArg: any, argArray?: any): any; call(this: Function, thisArg: any, ...argArray: any[]): any; bind(this: Function, thisArg: any, ...argArray: any[]): any; readonly length: number; readonly name: string }
interface CallableFunction extends Function {}
interface NewableFunction extends Function {}
interface IArguments { [index: number]: any; length: number; callee: Function }
interface Object { constructor: Function; toString(): string; valueOf(): Object; hasOwnProperty(v: PropertyKey): boolean }
interface ObjectConstructor {
  keys(o: object): string[]
  values<T>(o: { [s: string]: T } | ArrayLike<T>): T[]
  entries<T>(o: { [s: string]: T } | ArrayLike<T>): [string, T][]
  assign<T extends {}, U>(target: T, source: U): T & U
  assign<T extends {}, U, V>(target: T, source1: U, source2: V): T & U & V
  assign(target: object, ...sources: any[]): any
  freeze<T>(o: T): Readonly<T>
  hasOwn(o: object, v: PropertyKey): boolean
  fromEntries<T = any>(entries: Iterable<readonly [PropertyKey, T]>): { [k: string]: T }
}
declare var Object: ObjectConstructor

interface Number { toString(radix?: number): string; valueOf(): number; toFixed(digits?: number): string }
interface NumberConstructor { (value?: any): number; isFinite(number: unknown): boolean; isNaN(number: unknown): boolean; isInteger(number: unknown): boolean; parseInt(string: string, radix?: number): number; parseFloat(string: string): number; readonly NaN: number; readonly POSITIVE_INFINITY: number; readonly NEGATIVE_INFINITY: number; readonly MAX_SAFE_INTEGER: number; readonly MIN_SAFE_INTEGER: number }
declare var Number: NumberConstructor

interface String { readonly length: number; toString(): string; valueOf(): string; charAt(pos: number): string; slice(start?: number, end?: number): string; substring(start: number, end?: number): string; trim(): string; toLowerCase(): string; toUpperCase(): string; includes(search: string, pos?: number): boolean; startsWith(search: string, pos?: number): boolean; endsWith(search: string, end?: number): boolean; indexOf(search: string, pos?: number): number; split(sep: string | RegExp, limit?: number): string[]; replace(search: string | RegExp, value: string): string; match(regexp: string | RegExp): string[] | null; [index: number]: string }
interface StringConstructor { (value?: any): string }
declare var String: StringConstructor

interface BooleanConstructor { <T>(value?: T): boolean }
declare var Boolean: BooleanConstructor

interface Symbol { readonly description: string | undefined; toString(): string; valueOf(): symbol }
interface SymbolConstructor { readonly iterator: unique symbol; readonly asyncIterator: unique symbol; readonly toStringTag: unique symbol; (description?: string | number): symbol }
declare var Symbol: SymbolConstructor

interface RegExp { test(string: string): boolean; exec(string: string): string[] | null; readonly source: string; readonly flags: string }
interface ArrayLike<T> { readonly length: number; readonly [n: number]: T }
interface TemplateStringsArray extends ReadonlyArray<string> { readonly raw: readonly string[] }

interface IteratorYieldResult<TYield> { done?: false; value: TYield }
interface IteratorReturnResult<TReturn> { done: true; value: TReturn }
type IteratorResult<T, TReturn = any> = IteratorYieldResult<T> | IteratorReturnResult<TReturn>
interface Iterator<T, TReturn = any, TNext = any> { next(...[value]: [] | [TNext]): IteratorResult<T, TReturn> }
interface Iterable<T> { [Symbol.iterator](): Iterator<T> }
interface IterableIterator<T> extends Iterator<T> { [Symbol.iterator](): IterableIterator<T> }
interface AsyncIterator<T, TReturn = any, TNext = any> { next(...[value]: [] | [TNext]): Promise<IteratorResult<T, TReturn>> }
interface AsyncIterable<T> { [Symbol.asyncIterator](): AsyncIterator<T> }
interface AsyncIterableIterator<T> extends AsyncIterator<T> { [Symbol.asyncIterator](): AsyncIterableIterator<T> }

interface ReadonlyArray<T> extends Iterable<T> {
  readonly length: number
  readonly [n: number]: T
  at(index: number): T | undefined
  concat(...items: (T | ReadonlyArray<T>)[]): T[]
  includes(searchElement: T, fromIndex?: number): boolean
  indexOf(searchElement: T, fromIndex?: number): number
  join(separator?: string): string
  slice(start?: number, end?: number): T[]
  map<U>(cb: (value: T, index: number, array: readonly T[]) => U): U[]
  filter(cb: (value: T, index: number, array: readonly T[]) => unknown): T[]
  reduce<U>(cb: (acc: U, value: T, index: number, array: readonly T[]) => U, init: U): U
  some(cb: (value: T, index: number, array: readonly T[]) => unknown): boolean
  every(cb: (value: T, index: number, array: readonly T[]) => unknown): boolean
  find(cb: (value: T, index: number, array: readonly T[]) => unknown): T | undefined
  findIndex(cb: (value: T, index: number, array: readonly T[]) => unknown): number
  lastIndexOf(searchElement: T, fromIndex?: number): number
  forEach(cb: (value: T, index: number, array: readonly T[]) => void): void
  keys(): IterableIterator<number>
  values(): IterableIterator<T>
  entries(): IterableIterator<[number, T]>
}

interface Array<T> extends Iterable<T> {
  length: number
  [n: number]: T
  at(index: number): T | undefined
  push(...items: T[]): number
  pop(): T | undefined
  shift(): T | undefined
  unshift(...items: T[]): number
  splice(start: number, deleteCount?: number, ...items: T[]): T[]
  sort(compareFn?: (a: T, b: T) => number): this
  reverse(): this
  concat(...items: (T | ReadonlyArray<T>)[]): T[]
  includes(searchElement: T, fromIndex?: number): boolean
  indexOf(searchElement: T, fromIndex?: number): number
  join(separator?: string): string
  slice(start?: number, end?: number): T[]
  map<U>(cb: (value: T, index: number, array: T[]) => U): U[]
  filter(cb: (value: T, index: number, array: T[]) => unknown): T[]
  reduce<U>(cb: (acc: U, value: T, index: number, array: T[]) => U, init: U): U
  some(cb: (value: T, index: number, array: T[]) => unknown): boolean
  every(cb: (value: T, index: number, array: T[]) => unknown): boolean
  find(cb: (value: T, index: number, array: T[]) => unknown): T | undefined
  findIndex(cb: (value: T, index: number, array: T[]) => unknown): number
  lastIndexOf(searchElement: T, fromIndex?: number): number
  forEach(cb: (value: T, index: number, array: T[]) => void): void
  keys(): IterableIterator<number>
  values(): IterableIterator<T>
  entries(): IterableIterator<[number, T]>
}
interface ArrayConstructor { isArray(arg: any): arg is any[]; from<T>(iterable: Iterable<T> | ArrayLike<T>): T[] }
declare var Array: ArrayConstructor

interface PromiseLike<T> {
  then<TResult1 = T, TResult2 = never>(
    onfulfilled?: ((value: T) => TResult1 | PromiseLike<TResult1>) | undefined | null,
    onrejected?: ((reason: any) => TResult2 | PromiseLike<TResult2>) | undefined | null
  ): PromiseLike<TResult1 | TResult2>
}

interface PromiseFulfilledResult<T> { status: "fulfilled"; value: T }
interface PromiseRejectedResult { status: "rejected"; reason: any }
type PromiseSettledResult<T> = PromiseFulfilledResult<T> | PromiseRejectedResult

interface Promise<T> {
  then<TResult1 = T, TResult2 = never>(
    onfulfilled?: ((value: T) => TResult1 | PromiseLike<TResult1>) | undefined | null,
    onrejected?: ((reason: any) => TResult2 | PromiseLike<TResult2>) | undefined | null
  ): Promise<TResult1 | TResult2>
  catch<TResult = never>(onrejected?: ((reason: any) => TResult | PromiseLike<TResult>) | undefined | null): Promise<T | TResult>
  finally(onfinally?: (() => void) | undefined | null): Promise<T>
  readonly [Symbol.toStringTag]: string
}

interface PromiseConstructor {
  new <T>(executor: (resolve: (value: T | PromiseLike<T>) => void, reject: (reason?: any) => void) => void): Promise<T>
  all<T extends readonly unknown[] | []>(values: T): Promise<{ -readonly [P in keyof T]: Awaited<T[P]> }>
  all<T>(values: Iterable<T | PromiseLike<T>>): Promise<Awaited<T>[]>
  allSettled<T extends readonly unknown[] | []>(values: T): Promise<{ -readonly [P in keyof T]: PromiseSettledResult<Awaited<T[P]>> }>
  allSettled<T>(values: Iterable<T | PromiseLike<T>>): Promise<PromiseSettledResult<Awaited<T>>[]>
  race<T extends readonly unknown[] | []>(values: T): Promise<Awaited<T[number]>>
  race<T>(values: Iterable<T | PromiseLike<T>>): Promise<Awaited<T>>
  any<T extends readonly unknown[] | []>(values: T): Promise<Awaited<T[number]>>
  any<T>(values: Iterable<T | PromiseLike<T>>): Promise<Awaited<T>>
  resolve(): Promise<void>
  resolve<T>(value: T): Promise<Awaited<T>>
  resolve<T>(value: T | PromiseLike<T>): Promise<Awaited<T>>
  reject<T = never>(reason?: any): Promise<T>
}
declare var Promise: PromiseConstructor

interface ReadonlySet<T> extends Iterable<T> {
  readonly size: number
  has(value: T): boolean
  forEach(cb: (value: T, value2: T, set: ReadonlySet<T>) => void): void
  keys(): IterableIterator<T>
  values(): IterableIterator<T>
  entries(): IterableIterator<[T, T]>
}
interface Set<T> extends Iterable<T> {
  readonly size: number
  add(value: T): this
  clear(): void
  delete(value: T): boolean
  has(value: T): boolean
  forEach(cb: (value: T, value2: T, set: Set<T>) => void): void
  keys(): IterableIterator<T>
  values(): IterableIterator<T>
  entries(): IterableIterator<[T, T]>
}
interface SetConstructor { new <T = any>(values?: readonly T[] | Iterable<T> | null): Set<T> }
declare var Set: SetConstructor

interface ReadonlyMap<K, V> extends Iterable<[K, V]> {
  readonly size: number
  get(key: K): V | undefined
  has(key: K): boolean
  forEach(cb: (value: V, key: K, map: ReadonlyMap<K, V>) => void): void
  keys(): IterableIterator<K>
  values(): IterableIterator<V>
  entries(): IterableIterator<[K, V]>
}
interface Map<K, V> extends Iterable<[K, V]> {
  readonly size: number
  clear(): void
  delete(key: K): boolean
  get(key: K): V | undefined
  has(key: K): boolean
  set(key: K, value: V): this
  forEach(cb: (value: V, key: K, map: Map<K, V>) => void): void
  keys(): IterableIterator<K>
  values(): IterableIterator<V>
  entries(): IterableIterator<[K, V]>
}
interface MapConstructor { new <K = any, V = any>(entries?: readonly (readonly [K, V])[] | Iterable<readonly [K, V]> | null): Map<K, V> }
declare var Map: MapConstructor

interface Math {
  readonly PI: number; readonly E: number
  abs(x: number): number; ceil(x: number): number; floor(x: number): number; round(x: number): number; trunc(x: number): number
  max(...values: number[]): number; min(...values: number[]): number; pow(x: number, y: number): number; sqrt(x: number): number; random(): number
}
declare var Math: Math

interface Error { name: string; message: string; stack?: string }
interface ErrorConstructor { new (message?: string): Error; (message?: string): Error }
declare var Error: ErrorConstructor

interface URLSearchParams { get(name: string): string | null; set(name: string, value: string): void; append(name: string, value: string): void; delete(name: string): void; has(name: string): boolean; toString(): string }
interface URL {
  href: string; origin: string; protocol: string; host: string; hostname: string; port: string; pathname: string; search: string; hash: string
  readonly searchParams: URLSearchParams
  toString(): string; toJSON(): string
}
interface URLConstructor { new (url: string | URL, base?: string | URL): URL; canParse?(url: string | URL, base?: string | URL): boolean }
declare var URL: URLConstructor

interface AbortSignal { readonly aborted: boolean; readonly reason: any; throwIfAborted(): void }
interface Headers { append(name: string, value: string): void; delete(name: string): void; get(name: string): string | null; has(name: string): boolean; set(name: string, value: string): void }
interface HeadersConstructor { new (init?: Headers | [string, string][] | Record<string, string>): Headers }
declare var Headers: HeadersConstructor

interface Request { readonly url: string; readonly method: string; readonly headers: Headers; readonly signal: AbortSignal; json(): Promise<any>; text(): Promise<string> }
interface RequestConstructor { new (input: string | URL | Request, init?: { method?: string; headers?: Headers | Record<string, string>; body?: any; signal?: AbortSignal }): Request }
declare var Request: RequestConstructor

interface Response { readonly ok: boolean; readonly status: number; readonly statusText: string; readonly url: string; readonly headers: Headers; json(): Promise<any>; text(): Promise<string> }
interface ResponseConstructor { new (body?: any, init?: { status?: number; statusText?: string; headers?: Headers | Record<string, string> }): Response; json(data: any, init?: { status?: number; headers?: Record<string, string> }): Response; redirect(url: string | URL, status?: number): Response }
declare var Response: ResponseConstructor

declare function fetch(input: string | URL | Request, init?: { method?: string; headers?: Headers | Record<string, string>; body?: any; signal?: AbortSignal }): Promise<Response>
`
