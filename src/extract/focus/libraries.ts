import type { PackageValue } from "./runtime"

export interface FocusLibraryPart {
  readonly family: "radix" | "alert" | "headless" | "native" | "react" | "icon"
  readonly part: string
}
const RADIX_PARTS = new Map([
  ["Dialog", "Root"],
  ["AlertDialog", "Root"],
  ["DialogTrigger", "Trigger"],
  ["AlertDialogTrigger", "Trigger"],
  ["DialogContent", "Content"],
  ["AlertDialogContent", "Content"],
  ["DialogClose", "Close"],
  ["AlertDialogAction", "Action"],
  ["AlertDialogCancel", "Cancel"],
  ["DialogTitle", "Title"],
  ["AlertDialogTitle", "Title"],
  ["DialogDescription", "Description"],
  ["AlertDialogDescription", "Description"],
  ["DialogOverlay", "Overlay"],
  ["AlertDialogOverlay", "Overlay"],
  ["DialogPortal", "Portal"],
  ["AlertDialogPortal", "Portal"],
])

export const libraryPart = (value: PackageValue): FocusLibraryPart | undefined => {
  const base = value.names.filter((name) => name !== "default")
  let [first, part] = base
  if (value.from === "react" && base.join(".") === "Fragment") return { family: "react", part: "Fragment" }
  if (value.from === "react-native" && first && base.length === 1) return { family: "native", part: first }
  if ((value.from === "lucide-react" || value.from === "@radix-ui/react-icons") && first && base.length === 1) return { family: "icon", part: first }
  if (value.from === "@headlessui/react") {
    if (first === "Dialog" && part === undefined) return { family: "headless", part: "Root" }
    if (first === "Dialog" && part) first = `Dialog${part}`
    if (first === "DialogPanel" || first === "DialogTitle" || first === "DialogBackdrop" || first === "Description") return { family: "headless", part: first }
    if (first === "CloseButton") return { family: "headless", part: "Close" }
    return undefined
  }
  if (value.from === "radix-ui") {
    if ((first === "Dialog" || first === "AlertDialog") && part && base.length === 2) return { family: first === "Dialog" ? "radix" : "alert", part }
    return undefined
  }
  if (value.from !== "@radix-ui/react-dialog" && value.from !== "@radix-ui/react-alert-dialog") return undefined
  const family = value.from === "@radix-ui/react-dialog" ? "radix" : "alert"
  if (first && part === undefined) return { family, part: RADIX_PARTS.get(first) ?? first }
  return undefined
}
