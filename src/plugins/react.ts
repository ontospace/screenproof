// lemmascript-exempt(io-adapter): Built-in reactPlugin pack (category correctness, preset recommended) covering P11 Deep React rules.
import { definePlugin, defineRule } from "../kernel/define"
import type { ProjectSnapshot, RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, isTsxFile, readTextFiles, scanRegexDiagnostics } from "./shared"

const appliesToReact = (p: ProjectSnapshot): boolean => p.hasReact === true || hasAnyFile(p, isTsxFile)

const lostUpdatesRule = defineRule({
  id: "react/lost-updates",
  title: "P11 avoid batched lost updates with non-functional setState(state + delta)",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static pattern check over React components; full SMT proof runs in @ontoapp/screenproof/verify",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const file of readTextFiles(ctx.project, isTsxFile)) {
      const setterRe = /const\s+\[(\w+),\s*(set\w+)\]\s*=\s*useState\b/g
      let decl = setterRe.exec(file.content)
      while (decl !== null) {
        const stateName = decl[1] ?? ""
        const setterName = decl[2] ?? ""
        const directUpdate = new RegExp(`\\b${setterName}\\(\\s*${stateName}\\s*[+\\-*]\\s*[^,)]+\\)`)
        out.push(
          ...scanRegexDiagnostics({
            ctx,
            files: [file],
            pattern: directUpdate,
            message: () => `Direct update "${setterName}(${stateName} ...)" risks lost updates under React batching; use functional updater "${setterName}((prev) => ...)".`,
          })
        )
        decl = setterRe.exec(file.content)
      }
    }
    return out
  },
})

const asyncUnmountRaceRule = defineRule({
  id: "react/async-unmount-race",
  title: "P11 guard async useEffect callbacks against post-unmount state updates",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of useEffect blocks",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useEffect\(\s*\(\s*\)\s*=>\s*\{[\s\S]{0,400}\b(?:fetch|await)\b[\s\S]{0,400}\bset[A-Z]\w*\(/,
      message: () => "Async useEffect updates state without an AbortController or cancelled flag; guard against post-unmount races.",
      filter: (m) => !/(?:cancelled|canceled|aborted|AbortController|signal\.aborted|active\s*=\s*false|ignore\s*=\s*true)/.test(m[0]),
    }),
})

const strictModeIdempotencyRule = defineRule({
  id: "react/strict-mode-idempotency",
  title: "P11 StrictMode double-mount effect cleanup idempotency",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of subscriptions and timers inside useEffect",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useEffect\(\s*\(\s*\)\s*=>\s*\{[\s\S]{0,300}\b(?:addEventListener|setInterval|setTimeout|subscribe)\s*\([\s\S]{0,300}\}\s*,/,
      message: () => "Effect registers a listener, timer, or subscription without returning a cleanup function for StrictMode double-mount idempotency.",
      filter: (m) => !/\breturn\s+(?:\(\s*\)\s*=>|function|\w)/.test(m[0]),
    }),
})

const effectTerminationRule = defineRule({
  id: "react/effect-termination",
  title: "P11 prevent unconditional useEffect self-triggering update loops",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of useEffect body and dependency array",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useEffect\(\s*\(\s*\)\s*=>\s*\{\s*(set([A-Z]\w*))\([^)]*\)\s*;?\s*\}\s*,\s*\[([^\]]*)\]\s*\)/,
      message: (m) => `useEffect unconditionally calls ${m[1]}() while depending on [${m[3]}], risking non-termination.`,
      filter: (m) => {
        const setterStem = (m[2] ?? "").toLowerCase()
        const deps = (m[3] ?? "").toLowerCase()
        return setterStem.length > 0 && deps.includes(setterStem)
      },
    }),
})

const refPurityRule = defineRule({
  id: "react/ref-purity",
  title: "P11 keep useRef.current reads/writes out of pure render bodies",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "warn",
  proofLevel: "static-ir-proved",
  trustBoundary: "static pattern scan over TSX files",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /\b\w+Ref\.current\s*(?:=|(?:\+\+|--))/,
      message: (m) => `Mutating "${m[0].trim()}" should happen inside an effect or event handler, never during render.`,
      severity: "warn",
      filter: (_, __, line) => !line.includes("useEffect") && !line.includes("onClick") && !line.includes("onChange") && !line.includes("=>"),
    }),
})

const syncExternalStoreRule = defineRule({
  id: "react/sync-external-store-stability",
  title: "P11 useSyncExternalStore snapshot referential stability and SSR snapshot",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of useSyncExternalStore call sites",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /useSyncExternalStore\([^,]+,\s*\(\s*\)\s*=>\s*(?:\(\s*\{|\{|\[)/,
      message: () => "useSyncExternalStore getSnapshot returns a fresh object/array literal on every call, causing infinite re-renders.",
    }),
})

const providerKeyCompositionRule = defineRule({
  id: "react/provider-key-composition",
  title: "P11 list key stability and provider composition hygiene",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static inspection of .map() JSX elements",
  needs: [],
  appliesTo: appliesToReact,
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isTsxFile),
      pattern: /\.map\(\s*\([^,)]+,\s*(\w+)\s*\)\s*=>[\s\S]{0,160}\bkey\s*=\s*\{\s*\1\s*\}/,
      message: (m) => `List item uses array index "${m[1]}" as React key, which can corrupt component state on reorder.`,
      severity: "warn",
    }),
})

/** Deep React correctness plugin pack enabled by `presets.recommended`. */
export const reactPlugin = definePlugin({
  name: "@ontoapp/screenproof/react",
  version: "1.0.0",
  rules: [lostUpdatesRule, asyncUnmountRaceRule, strictModeIdempotencyRule, effectTerminationRule, refPurityRule, syncExternalStoreRule, providerKeyCompositionRule],
})
