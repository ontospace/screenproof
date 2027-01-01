import { EventEmitter } from "node:events"

/** Retain the listener identity so cleanup detaches exactly the registered callback. */
export const observe = (events: EventEmitter, onChange: (value: string) => void) => {
  events.on("change", onChange)
  return () => events.off("change", onChange)
}
