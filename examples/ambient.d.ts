// Minimal ambient declarations so `examples/**/*.ts(x)` typechecks without installing upstream framework packages.
// These stubs cover only the API surface referenced by the example fixtures; they are not full package types.

declare module "react" {
  export type DependencyList = readonly unknown[]
  export type EffectCallback = () => void | (() => void)
  export type SetStateAction<S> = S | ((prevState: S) => S)
  export type Dispatch<A> = (value: A) => void
  export type RefObject<T> = { current: T }
  export type ReactNode = string | number | boolean | null | undefined | ReactElement | readonly ReactNode[]
  export interface ReactElement {
    readonly type: unknown
    readonly props: Record<string, unknown>
    readonly key: string | number | null
  }
  export function useState<S>(initialState: S | (() => S)): [S, Dispatch<SetStateAction<S>>]
  export function useEffect(effect: EffectCallback, deps?: DependencyList): void
  export function useRef<T>(initialValue: T): RefObject<T>
  export function useReducer<S, A>(reducer: (prevState: S, action: A) => S, initialState: S): [S, Dispatch<A>]
  export function useOptimistic<State, Action>(passthrough: State, reducer: (state: State, action: Action) => State): [State, (action: Action) => void]
  export function useSyncExternalStore<Snapshot>(subscribe: (onStoreChange: () => void) => () => void, getSnapshot: () => Snapshot, getServerSnapshot?: () => Snapshot): Snapshot
  export function startTransition(scope: () => void | Promise<void>): void
  const React: {
    readonly createElement: (...args: readonly unknown[]) => ReactElement
  }
  export default React
}

declare module "react/jsx-runtime" {
  import type { ReactElement } from "react"
  export interface IntrinsicAttrs {
    readonly key?: string | number | null
    readonly className?: string
    readonly type?: string
    readonly value?: string | number
    readonly ref?: { current: HTMLElement | null }
    readonly onClick?: (event: Event) => void
    readonly onInput?: (event: { readonly currentTarget: HTMLInputElement }) => void
    readonly children?: unknown
    readonly [key: string]: unknown
  }
  export namespace JSX {
    type Element = ReactElement
    interface IntrinsicElements {
      readonly [elemName: string]: IntrinsicAttrs
    }
  }
  export function jsx(type: unknown, props: Record<string, unknown>, key?: string | number): ReactElement
  export function jsxs(type: unknown, props: Record<string, unknown>, key?: string | number): ReactElement
  export const Fragment: unique symbol
}

declare module "solid-js" {
  export type Accessor<T> = () => T
  export type Setter<T> = (value: T | ((prev: T) => T)) => T
  export function createSignal<T>(value: T): [Accessor<T>, Setter<T>]
  export function createMemo<T>(fn: () => T): Accessor<T>
  export function createEffect(fn: () => void | Promise<void>): void
  export function onCleanup(fn: () => void): void
}

declare module "@angular/core" {
  export const ChangeDetectionStrategy: {
    readonly OnPush: 0
    readonly Default: 1
  }
  export interface ComponentMetadata {
    readonly selector?: string
    readonly template?: string
    readonly changeDetection?: number
  }
  export function Component(metadata: ComponentMetadata): ClassDecorator
  export interface OnInit {
    ngOnInit(): void
  }
  export interface WritableSignal<T> {
    (): T
    set(value: T): void
  }
  export function signal<T>(initialValue: T): WritableSignal<T>
  export function computed<T>(computation: () => T): () => T
  export function effect(effectFn: () => void): void
}

declare module "rxjs" {
  export interface Subscription {
    unsubscribe(): void
  }
  export interface Observable<T> {
    subscribe(next: (value: T) => void): Subscription
  }
}

declare module "effect" {
  export namespace Effect {
    export interface Effect<out A, out E = never, out R = never> {
      readonly _A: A
      readonly _E: E
      readonly _R: R
      [Symbol.iterator](): Generator<Effect<A, E, R>, A, unknown>
    }
    const empty: Effect<void>
    export { empty as void }
    export function gen<Eff extends Effect<unknown, unknown, unknown>, A>(fn: () => Generator<Eff, A, unknown>): Effect<A, Eff["_E"], Eff["_R"]>
    export function runPromise<A, E>(effect: Effect<A, E>): Promise<A>
    export function provideService<A, E, R, S>(effect: Effect<A, E, R>, key: Context.Service<S>, value: NoInfer<S>): Effect<A, E, Exclude<R, S>>
    export function sync<A>(run: () => A): Effect<A>
    export function succeed<A>(value: A): Effect<A>
    export function delay<A>(effect: Effect<A>, ms: number): Effect<A>
    export function acquireRelease<A>(acquire: Effect<A>, release: (value: A) => Effect<void>): Effect<A>
  }
  export namespace Context {
    interface Service<S> extends Effect.Effect<S, never, S> {
      readonly key: string
    }
    export function Service<S>(id: string): Service<S>
  }
  export namespace Schema {
    export interface Codec<A> {
      readonly Type: A
    }
    export type Fields = Readonly<Record<string, Codec<unknown>>>
    export type StructType<F extends Fields> = { readonly [P in keyof F]: F[P]["Type"] }
    const stringCodec: Codec<string>
    const numberCodec: Codec<number>
    function arrayCodec<A>(item: Codec<A>): Codec<readonly A[]>
    export { stringCodec as String, numberCodec as Number, arrayCodec as Array }
    export function NullOr<A>(item: Codec<A>): Codec<A | null>
    export function optional<A>(item: Codec<A>): Codec<A | undefined>
    export function Struct<F extends Fields>(fields: F): Codec<StructType<F>>
    export function Union<const Members extends readonly Codec<unknown>[]>(members: Members): Codec<Members[number]["Type"]>
    export function TaggedError<Self>(): <Tag extends string>(tag: Tag, fields: Record<string, never>) => Codec<Self> & (new () => { readonly _tag: Tag })
  }
  export namespace Option {
    type Option<A> = { readonly _tag: "None" } | { readonly _tag: "Some"; readonly value: A }
    function none(): Option<never>
    function some<A>(value: A): Option<A>
  }
  export namespace Schedule {
    interface Schedule {
      readonly interval: string
    }
    function spaced(interval: string): Schedule
  }
  export namespace Stream {
    interface Stream<A, E = never> {
      readonly _A: A
      readonly _E: E
      pipe<B>(first: (input: Stream<A, E>) => B): B
      pipe<B, C>(first: (input: Stream<A, E>) => B, second: (value: B) => C): C
    }
    function callback<A>(setup: () => Effect.Effect<void>): Stream<A>
    function runDrain<A, E>(stream: Stream<A, E>): Effect.Effect<void, E>
    function fromReadableStream<A, E>(options: { evaluate: () => ReadableStream<A>; onError: (error: unknown) => E }): Stream<A, E>
    function tapErrorTag<Tag extends string>(tag: Tag, observe: () => Effect.Effect<void>): <A, E>(source: Stream<A, E>) => Stream<A, E>
    function retry(schedule: Schedule.Schedule): <A, E>(source: Stream<A, E>) => Stream<A, E>
  }
}

declare module "effect/ui" {
  import type { Effect, Option, Schema, Stream } from "effect"
  export namespace Command {
    function make<Args extends Schema.Fields, Msg>(
      name: string,
      options: { args: Args; mode?: "switch" | "queue" | "concurrent" },
      run: (args: Schema.StructType<Args>) => Effect.Effect<Msg>
    ): { make(args: Schema.StructType<Args>): unknown }
  }
  export namespace Query {
    function InfiniteService<Self>(): <Page, Item, Cursor>(
      name: string,
      options: {
        args: Schema.Fields
        page: Schema.Codec<Page>
        items(page: Page): readonly Item[]
        key(item: Item): string
        cursor: Schema.Codec<Cursor>
        next(page: Page): Option.Option<Cursor>
        staleTime: number
      }
    ) => new () => { readonly _Self: Self }
    function StreamService<Self>(): <A, E>(
      name: string,
      options: { success: Schema.Codec<A>; error: Schema.Codec<E> }
    ) => {
      new (): { readonly _Self: Self }
      toLayer(make: () => Stream.Stream<A, E>): unknown
    }
  }
}

declare module "express" {
  export interface Request {
    readonly params: Readonly<Record<string, string | undefined>>
    readonly query: Readonly<Record<string, unknown>>
    readonly body: { readonly name: string; readonly [key: string]: unknown }
  }
  export interface Response {
    status(code: number): Response
    json(body: unknown): Response
    send(body: unknown): Response
  }
  export type RequestHandler = (req: Request, res: Response) => unknown
  export interface Application {
    get(path: string, ...handlers: readonly RequestHandler[]): void
    post(path: string, ...handlers: readonly RequestHandler[]): void
  }
  export default function express(): Application
}

declare module "next/navigation" {
  export function redirect(url: string): never
}

declare module "next/cache" {
  export interface CacheOptions {
    readonly revalidate?: number | false
    readonly tags?: readonly string[]
  }
  export function unstable_cache<T extends (...args: readonly never[]) => Promise<unknown>>(cb: T, keyParts?: readonly string[], options?: CacheOptions): T
}

declare module "@prisma/client" {
  export interface WalletRecord {
    readonly id: string
    readonly balance: number
  }
  export interface UserRecord {
    readonly id: string
    readonly email: string
    readonly name: string
    readonly passwordHash: string
    readonly refreshToken: string | null
  }
  export interface PrismaTxClient {
    readonly wallet: {
      readonly findUnique: (args: { readonly where: { readonly id: string } }) => Promise<WalletRecord | null>
      readonly update: (args: { readonly where: { readonly id: string }; readonly data: Record<string, unknown> }) => Promise<WalletRecord>
    }
    readonly order: {
      readonly create: (args: { readonly data: Record<string, unknown> }) => Promise<Record<string, unknown>>
    }
    readonly invoice: {
      readonly create: (args: { readonly data: Record<string, unknown> }) => Promise<Record<string, unknown>>
      readonly delete: (args: { readonly where: Record<string, unknown> }) => Promise<Record<string, unknown>>
    }
    readonly user: {
      readonly findUnique: (args: { readonly where: Record<string, unknown> }) => Promise<UserRecord | null>
      readonly create: (args: { readonly data: Record<string, unknown> }) => Promise<UserRecord>
      readonly update: (args: { readonly where: Record<string, unknown>; readonly data: Record<string, unknown> }) => Promise<UserRecord>
    }
  }
  export interface PrismaClient extends PrismaTxClient {
    readonly $transaction: <T>(fn: (tx: PrismaTxClient) => Promise<T>) => Promise<T>
  }
}

declare module "stripe" {
  export interface StripeEvent {
    readonly id: string
    readonly type: string
  }
  export default class Stripe {
    readonly webhooks: {
      readonly constructEvent: (payload: string, header: string, secret: string) => StripeEvent
    }
  }
}

declare module "pg" {
  export interface PoolClient {
    query(text: string, values?: readonly unknown[]): Promise<unknown>
    release(): void
  }
  export interface Pool {
    connect(): Promise<PoolClient>
  }
}

declare module "ioredis" {
  export interface Redis {
    set(...args: readonly (string | number)[]): Promise<string | null>
    del(key: string): Promise<number>
  }
}
