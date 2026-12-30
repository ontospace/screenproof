export type MobileAppLifecycle = "active" | "background" | "inactive" | "unknown" | "extension"

export interface MobileScreenState {
  readonly status: "foreground" | "paused" | "saving"
  readonly draftText: string
  readonly backgroundTransitions: number
}

export type MobileScreenMessage =
  | { readonly type: "app_foreground" }
  | { readonly type: "app_background" }
  | { readonly type: "app_inactive" }
  | { readonly type: "edit_draft"; readonly text: string }
  | { readonly type: "save" }

export const mobileScreenMachine = {
  init: (): MobileScreenState => ({
    status: "foreground",
    draftText: "",
    backgroundTransitions: 0,
  }),
  update: (state: MobileScreenState, msg: MobileScreenMessage): { readonly state: MobileScreenState } => {
    switch (msg.type) {
      case "app_background":
        return {
          state: {
            ...state,
            status: "paused",
            backgroundTransitions: state.backgroundTransitions + 1,
          },
        }
      case "app_inactive":
        return { state: { ...state, status: "paused" } }
      case "app_foreground":
        return { state: { ...state, status: "foreground" } }
      case "edit_draft":
        return { state: { ...state, draftText: msg.text } }
      case "save":
        return { state: { ...state, status: state.status === "paused" ? "paused" : "saving" } }
    }
  },
  invariant: (state: MobileScreenState): boolean => state.backgroundTransitions >= 0,
}

export interface FakeAppStateController {
  readonly appState: {
    readonly currentState: MobileAppLifecycle
    readonly addEventListener: (type: "change", listener: (next: MobileAppLifecycle) => void) => { readonly remove: () => void }
  }
  readonly transition: (next: MobileAppLifecycle) => void
  readonly getRemovedCount: () => number
}

export const createFakeExpoAppState = (initial: MobileAppLifecycle = "active"): FakeAppStateController => {
  let current: MobileAppLifecycle = initial
  let removed = 0
  const listeners = new Set<(next: MobileAppLifecycle) => void>()

  return {
    appState: {
      get currentState() {
        return current
      },
      addEventListener: (_type, listener) => {
        listeners.add(listener)
        return {
          remove: () => {
            removed += 1
            listeners.delete(listener)
          },
        }
      },
    },
    transition: (next) => {
      current = next
      for (const listener of listeners) listener(next)
    },
    getRemovedCount: () => removed,
  }
}
