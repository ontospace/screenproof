import type { PackageValue } from "./runtime"

export interface FocusLibraryPart {
  readonly family: "radix" | "alert" | "headless" | "native" | "react" | "icon" | "popover"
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

const BASE_PARTS = new Map([
  ["Root", "Root"],
  ["Trigger", "Trigger"],
  ["Portal", "Portal"],
  ["Backdrop", "Overlay"],
  ["Popup", "Content"],
  ["Title", "Title"],
  ["Description", "Description"],
  ["Close", "Close"],
  ["Action", "Action"],
  ["Cancel", "Cancel"],
  ["Positioner", "Positioner"],
])

const isBaseUiPackage = (from: string): "radix" | "alert" | "popover" | undefined => {
  if (from === "@base-ui/react/alert-dialog" || from === "@base-ui-components/react/alert-dialog") return "alert"
  if (from === "@base-ui/react/dialog" || from === "@base-ui-components/react/dialog") return "radix"
  if (from === "@base-ui/react/popover" || from === "@base-ui-components/react/popover") return "popover"
  if (from === "@base-ui/react" || from === "@base-ui-components/react") return "radix"
  return undefined
}

const normalizeBasePart = (raw: string): string => BASE_PARTS.get(raw) ?? raw

export const libraryPart = (value: PackageValue): FocusLibraryPart | undefined => {
  const base = value.names.filter((name) => name !== "default")
  let [first, part] = base
  if (value.from === "react" && base.join(".") === "Fragment") return { family: "react", part: "Fragment" }
  if (value.from === "react-native" && first && base.length === 1) return { family: "native", part: first }
  if ((value.from === "lucide-react" || value.from === "@radix-ui/react-icons") && first && base.length === 1) return { family: "icon", part: first }
  if (value.from === "@headlessui/react") {
    if (first === "Popover" || first === "PopoverPanel" || first === "PopoverButton") return { family: "popover", part: first }
    if (first === "Dialog" && part === undefined) return { family: "headless", part: "Root" }
    if (first === "Dialog" && part) first = `Dialog${part}`
    if (first === "DialogPanel" || first === "DialogTitle" || first === "DialogBackdrop" || first === "Description") return { family: "headless", part: first }
    if (first === "CloseButton") return { family: "headless", part: "Close" }
    return undefined
  }
  if (value.from === "@radix-ui/react-popover") return { family: "popover", part: first ?? "Root" }
  if (value.from === "radix-ui") {
    if (first === "Popover") return { family: "popover", part: part ?? "Root" }
    if ((first === "Dialog" || first === "AlertDialog") && part && base.length === 2) return { family: first === "Dialog" ? "radix" : "alert", part }
    return undefined
  }
  const baseFamily = isBaseUiPackage(value.from)
  if (baseFamily !== undefined && first) {
    if ((value.from === "@base-ui/react" || value.from === "@base-ui-components/react") && part) {
      if (first === "AlertDialog") return { family: "alert", part: normalizeBasePart(part) }
      if (first === "Dialog") return { family: "radix", part: normalizeBasePart(part) }
      if (first === "Popover") return { family: "popover", part: normalizeBasePart(part) }
      return undefined
    }
    return { family: baseFamily, part: normalizeBasePart(part ?? first) }
  }
  if (value.from === "react-aria-components" || value.from === "@react-aria/overlays") {
    if (first === "Popover") return { family: "popover", part: part ?? "Popover" }
    if (first === "DialogTrigger" || first === "ModalOverlay" || first === "Modal" || first === "Dialog") {
      return { family: "radix", part: first === "DialogTrigger" ? "Root" : "Content" }
    }
    return undefined
  }
  if (value.from !== "@radix-ui/react-dialog" && value.from !== "@radix-ui/react-alert-dialog") return undefined
  const family = value.from === "@radix-ui/react-dialog" ? "radix" : "alert"
  if (first && part === undefined) return { family, part: RADIX_PARTS.get(first) ?? first }
  return undefined
}
