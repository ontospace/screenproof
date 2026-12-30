// Minimal ambient declarations so this isolated fixture stays self-contained without npm install.
declare function useState<T>(initial: T): [T, (next: T | ((prev: T) => T)) => void]
declare function useEffect(effect: () => void | (() => void), deps?: readonly unknown[]): void
declare function useRef<T>(initial: T): { current: T }
declare function useContext<T>(context: { Provider: (props: { value: T; children?: unknown }) => unknown }): T
declare function useSyncExternalStore<T>(subscribe: (onStoreChange: () => void) => () => void, getSnapshot: () => T, getServerSnapshot?: () => T): T
declare const ThemeContext: { Provider: (props: { value: string; children?: unknown }) => unknown }
declare const subscribeStatus: (onStoreChange: () => void) => () => void
declare function fetchThemeToken(seed: number): string

declare namespace JSX {
  type Element = unknown
  interface IntrinsicElements {
    [elemName: string]: Record<string, unknown>
  }
}
