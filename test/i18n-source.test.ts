import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { corePlugin, runPlugin } from "../src/authoring/index"
import { verifyI18nCatalogs } from "../src/check/i18n/index"
import { lowerI18nProgram } from "../src/extract/i18n"

const rule = "core/i18n-cldr"
const config = { extends: [], rules: { [rule]: "error" } } as const
const verify = async (files: Readonly<Record<string, string>>, maxStates?: number) =>
  runPlugin(corePlugin, files, { config: { ...config, ...(maxStates ? { engines: { maxStates } } : {}) } })

const findingOf = (report: Awaited<ReturnType<typeof verify>>) => report.findings.filter((finding) => finding.code === rule)
const claimsOf = (report: Awaited<ReturnType<typeof verify>>) => report.proved.filter((claim) => claim.ruleId === rule)

describe("translation call lowering", () => {
  test("checks hook aliases and re-exported lookup helpers across files and namespaces", async () => {
    const files = {
      "src/adapter.ts": 'export { useTranslation as useWords } from "react-i18next"',
      "src/lookup.ts": `
        const labels = { green: "permit", red: "deny" } as const;
        export function selectLabel(color: keyof typeof labels) { return labels[color]; }
      `,
      "src/View.tsx": `
        import { useWords as getWords } from "./adapter.js";
        import { selectLabel } from "./lookup";
        export function Screen({ color }: { color: "green" | "red" }) {
          const { t: translate } = getWords("common", { keyPrefix: "status" });
          const snapshots = { translate };
          const message = selectLabel(color);
          return <p>{snapshots.translate(message)}</p>;
        }
      `,
      "locales/en/common.json": '{"status":{"permit":"Permit"}}',
      "locales/de/common.json": '{"status":{"permit":"Erlauben"}}',
    }
    const bad = await verify(files)
    expect(claimsOf(bad)).toHaveLength(0)
    expect(findingOf(bad).map((entry) => [entry.severity, entry.level])).toEqual([
      ["error", "model-checked"],
      ["error", "model-checked"],
    ])
    for (const failure of findingOf(bad)) {
      expect(failure.location).toStartWith("src/View.tsx:")
      expect(JSON.parse(failure.counterexample!)).toMatchObject({ keys: ["common.status.deny"], inputs: { "parameter1.color": "red" } })
    }
    const safe = await verify({
      ...files,
      "src/View.tsx": files["src/View.tsx"].replace("const message = selectLabel(color);", 'if (color === "red") return null; const message = selectLabel(color);'),
    })
    expect(findingOf(safe)).toEqual([])
    expect(claimsOf(safe)).toEqual([
      expect.objectContaining({ subject: "Source locale catalogs and translation calls", level: "model-checked", property: expect.stringContaining("1 call path") }),
    ])
  })

  test("updates shared object slots through aliases and replays the refuting input against JavaScript", async () => {
    const functionCode = `
      function render(kind: "idle" | "done") {
        const state = { key: "notice.idle" };
        const alias = state;
        if (kind !== "idle") alias.key = \`notice.\${kind}\`;
        const t = (key: string) => key.toUpperCase();
        t("irrelevant");
        return translate(state.key);
      }
    `
    const application = `import {t as translate} from "i18next"; export ${functionCode}`
    const files = { "notice.ts": application, "locales/en.json": '{"notice":{"idle":"Waiting"}}' }
    const bad = await verify(files)
    const [failure] = findingOf(bad)
    expect(findingOf(bad)).toHaveLength(1)
    expect(failure).toMatchObject({ code: rule, level: "model-checked", severity: "error" })
    expect(claimsOf(bad)).toEqual([])
    const witness = JSON.parse(failure!.counterexample!) as { keys: string[]; inputs: { kind: string }; path: string[] }
    expect(witness).toMatchObject({ keys: ["notice.done"], inputs: { kind: "done" } })
    expect(witness.path.some((branch) => branch.endsWith("true"))).toBe(true)
    const js = await ts.transpileModule(functionCode + "\nreturn render;", "sample.ts", { target: ts.ScriptTarget.ES2022 })
    const run = new Function("translate", js)((key: string) => key) as (kind: string) => string
    expect(run(witness.inputs.kind)).toBe(witness.keys[0]!)
    const heldOut = await verify({ ...files, "notice.ts": application.replace("alias.key = `notice.${kind}`", "alias.key = ['notice', kind].join('.')") })
    expect(JSON.parse(findingOf(heldOut)[0]!.counterexample!).keys).toEqual(witness.keys)
    const safe = await verify({ ...files, "notice.ts": application.replace("if (kind !==", "if (kind ===") })
    expect(findingOf(safe)).toEqual([])
    expect(claimsOf(safe)).toHaveLength(1)
  })

  test("refines free strings through membership, early return, switch, and helpers", async () => {
    const code = `
      import { useTranslations } from "next-intl";
      export function label(name: string) {
        if (!["red", "green"].includes(name)) return;
        const text = useTranslations("button");
        let key = "";
        switch (name) {
          case "red": key = "stop"; break;
          case "green": key = "go"; break;
          default: throw new Error("unreachable");
        }
        return text(key);
      }
    `
    const files = { "app.ts": code, "messages/en.json": '{"button":{"stop":"Stop","go":"Go"}}' }
    const ok = await verify(files)
    expect(findingOf(ok)).toEqual([])
    expect(claimsOf(ok)).toHaveLength(1)
    const bad = await verify({ ...files, "app.ts": code.replace('key = "go"', 'key += "proceed"') })
    expect(findingOf(bad)).toHaveLength(1)
    expect(JSON.parse(findingOf(bad)[0]!.counterexample!)).toMatchObject({ keys: ["button.proceed"], inputs: { name: "green" } })
  })

  test("constructs a missing string witness with all exclusions, and accepts a real fallback", async () => {
    const code = `
      import {t} from "i18next";
      export function row(state: string) {
        if (state === "x" || state === "xx") return;
        return t([\`panel.\${state}\`, "fallback"]);
      }
    `
    const incomplete = await verify({ "App.ts": code, "locales/en.json": '{"panel":{"ready":"Ready"}}' })
    const [finding] = findingOf(incomplete)
    expect(finding).toMatchObject({ severity: "error", level: "model-checked" })
    const witness = JSON.parse(finding!.counterexample!)
    expect(witness.inputs.state).not.toBe("x")
    expect(witness.inputs.state).not.toBe("xx")
    expect(witness.keys).toContain(`panel.${witness.inputs.state}`)
    const model = await lowerI18nProgram({ ts, files: [{ path: "App.ts", code }] })
    expect(model.uses[0]?.symbolicKeys).toEqual([["panel.", { input: "state", excludes: ["x", "xx"] }]])
    const complete = await verify({ "App.ts": code, "locales/en.json": '{"fallback":"Fallback"}' })
    expect(findingOf(complete)).toEqual([])
    expect(claimsOf(complete)).toHaveLength(1)
  })

  test("walks finite loops and filter/map callbacks while observing early exits", async () => {
    const code = `
      import { useIntl as useMessage, defineMessage as describe } from "react-intl";
      const messages = [
        describe({id: "left"}),
        describe({id: "right"}),
        describe({id: "hidden"}),
      ];
      export function print() {
        const {formatMessage: render} = useMessage();
        const picked = messages.filter(({id}) => id !== "hidden");
        for (const message of picked) {
          if (message.id === "right") continue;
          render(message);
        }
        picked.map((message) => render(message));
      }
    `
    const report = await verify({ "view.ts": code, "messages/en.json": '{"left":"Left","right":"Right"}' })
    expect(findingOf(report)).toEqual([])
    expect(claimsOf(report)).toHaveLength(1)
    const model = await lowerI18nProgram({ ts, files: [{ path: "view.ts", code }] })
    expect(model.uses.map((use) => use.keys[0])).toEqual(["left", "left", "right"])
  })

  test("reports opacity and limits even beside a checked literal key", async () => {
    const code = `
      import { t as say } from "i18next";
      export function panel(locale: "a" | "b", code: string) {
        say("safe");
        if (locale === "a") return;
        return say(JSON.parse(code));
      }
    `
    const files = { "panel.ts": code, "locales/en.json": '{"safe":"Safe"}' }
    const unsupported = await verify(files)
    expect(findingOf(unsupported)).toEqual([
      expect.objectContaining({
        severity: "inconclusive",
        level: "unverified",
        location: expect.stringMatching(/^panel\.ts:/),
        message: expect.stringContaining("outside the modeled language"),
      }),
    ])
    expect(claimsOf(unsupported)).toEqual([])
    const capped = await verify(files, 1)
    expect(findingOf(capped).some((finding) => finding.severity === "inconclusive" && finding.message.includes("execution paths"))).toBe(true)
    expect(claimsOf(capped)).toEqual([])
    const alreadyCancelled = new AbortController()
    alreadyCancelled.abort()
    const cancelled = await lowerI18nProgram({ ts, files: [{ path: "panel.ts", code }], signal: alreadyCancelled.signal })
    expect(cancelled.uses).toEqual([])
    expect(cancelled.open.map((open) => open.reason)).toEqual(["Translation analysis was cancelled."])
  })

  test("does not accept catalog prototype properties as translation keys", () => {
    const report = verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { safe: "Safe" } }, dynamicKeys: [{ prefix: "", states: ["constructor", "__proto__"] }] })
    expect(report.findings.map((finding) => finding.key)).toEqual(["constructor", "__proto__"])
    expect(report.findings.every((finding) => finding.ruleId === rule)).toBe(true)
  })
})

test("public entry transitions reach translations after a separate export mutates module state", async () => {
  const code = `
    import { t } from "i18next";
    let current = "first";
    export function choose(n: "first" | "second") {
      current = n;
    }
    export function render() {
      return t(current);
    }
  `
  const files = { "panel.ts": code, "locales/en.json": '{"first":"First"}' }
  const unsafe = await verify(files)
  expect(findingOf(unsafe)).toHaveLength(1)
  expect(JSON.parse(findingOf(unsafe)[0]!.counterexample!)).toMatchObject({ keys: ["second"], inputs: { n: "second" } })
  const safe = await verify({ ...files, "panel.ts": code.replace("current = n;", 'if (n === "first") current = n;') })
  expect(findingOf(safe)).toEqual([])
  expect(claimsOf(safe)).toHaveLength(1)
})

test("i18next selectors evaluate bound resource paths including dynamic object keys", async () => {
  const code = `
    import { useTranslation as token } from "react-i18next";
    export function actions(action: "accept" | "cancel") {
      const { t: words } = token("dialog");
      return words(($) => $.buttons[action]);
    }
  `
  const files = { "app.ts": code, "locales/en/dialog.json": '{"buttons":{"accept":"Accept","cancel":"Cancel"}}' }
  const safe = await verify(files)
  expect(findingOf(safe)).toEqual([])
  expect(claimsOf(safe)).toHaveLength(1)
  const bad = await verify({ ...files, "app.ts": code.replace("$.buttons[action]", '$.buttons[action === "cancel" ? "abort" : action]') })
  expect(findingOf(bad)).toHaveLength(1)
  expect(JSON.parse(findingOf(bad)[0]!.counterexample!)).toMatchObject({ keys: ["dialog.buttons.abort"], inputs: { action: "cancel" } })
})

test("catalog guards check membership on the same path as the translation key", async () => {
  const code = `
    import { useTranslations } from "next-intl";
    export function action(group: string, name: string) {
      const t = useTranslations("actions");
      const key = group + "." + name;
      if (t.has(key)) return t(key);
      return t("fallback");
    }
  `
  const files = { "action.ts": code, "messages/en.json": '{"actions":{"status":{"ready":"Ready"},"fallback":"Fallback"}}' }
  const safe = await verify(files)
  expect(findingOf(safe)).toEqual([])
  expect(claimsOf(safe)).toHaveLength(1)
  const unsafe = await verify({ ...files, "action.ts": code.replace("return t(key);", 'return t(group + ".wrong");') })
  expect(findingOf(unsafe).some((finding) => finding.severity === "error")).toBe(true)
  const witness = JSON.parse(findingOf(unsafe).find((finding) => finding.message.includes("status.wrong"))!.counterexample!)
  expect(witness).toMatchObject({ keys: ["actions.status.wrong"], inputs: { group: "status", name: "ready" } })
  const wrongGuard = await verify({ ...files, "action.ts": code.replace("if (t.has(key))", "if (!t.has(key))") })
  expect(findingOf(wrongGuard)).toEqual([expect.objectContaining({ severity: "error", level: "model-checked" })])
})

test("i18next native cardinal and ordinal groups use their runtime category profile", async () => {
  const files = {
    "ordinal.ts": `
      import { t } from "i18next";
      export function ordinal(n: number) {
        return [t("rank", {count:n, ordinal:true}), t("rank_ordinal_one"), t("pack", {count:n})];
      }
    `,
    "locales/en.json": '{"rank_ordinal_one":"First","rank_ordinal_two":"Second","rank_ordinal_few":"Third","rank_ordinal_other":"Rank","pack_one":"One pack","pack_other":"Packs"}',
  }
  const safe = await verify(files)
  expect(findingOf(safe)).toEqual([])
  expect(claimsOf(safe)).toHaveLength(1)
  const bad = await verify({ ...files, "locales/en.json": files["locales/en.json"].replace('"rank_ordinal_few":"Third",', "") })
  expect(claimsOf(bad)).toEqual([])
  const missing = findingOf(bad).find((finding) => finding.message.includes("CLDR plural category"))
  expect(JSON.parse(missing!.counterexample!)).toMatchObject({ key: "rank_ordinal", category: "few", type: "ordinal", resolvedLocale: "en" })
})

test("runtime type and Set membership guards narrow an unknown public input", async () => {
  const code = `
    import i18next from "i18next";
    const known = new Set(["ready", "waiting"]);
    export function row(value: unknown) {
      if (typeof value !== "string" || !known.has(value)) return;
      const words = i18next.getFixedT(null, "common");
      return words("status." + value);
    }
  `
  const files = { "app.ts": code, "locales/en/common.json": '{"status":{"ready":"Ready","waiting":"Waiting"}}' }
  const good = await verify(files)
  expect(findingOf(good)).toEqual([])
  expect(claimsOf(good)).toHaveLength(1)
  const bad = await verify({ ...files, "app.ts": code.replace('new Set(["ready", "waiting"])', 'new Set(["ready", "waiting", "expired"])') })
  expect(findingOf(bad)).toHaveLength(1)
  expect(JSON.parse(findingOf(bad)[0]!.counterexample!)).toMatchObject({ keys: ["common.status.expired"], inputs: { value: "expired" } })
})

test("async helpers can refine independent keys and preserve the pre-suspension state of calls without await", async () => {
  const safeCode = `
    import {t} from "i18next";
    async function keyOf(value: string) {
      await Promise.resolve();
      if (value === "waiting") return value;
      return "ready";
    }
    export async function accept(value: string) {
      const key = await keyOf(value);
      return t(key);
    }
  `
  const catalogs = { "locales/en.json": '{"ready":"Ready","waiting":"Waiting"}' }
  const good = await verify({ ...catalogs, "app.ts": safeCode })
  expect(findingOf(good)).toEqual([])
  expect(claimsOf(good)).toHaveLength(1)

  const sideEffect = `
    import { t } from "i18next";
    let key = "before";
    async function refresh() {
      await Promise.resolve();
      key = "after";
    }
    export function render() {
      void refresh();
      return t(key);
    }
  `
  const bad = await verify({ "locales/en.json": '{"after":"After"}', "app.ts": sideEffect })
  const missing = findingOf(bad).find((finding) => finding.severity === "error")
  expect(JSON.parse(missing!.counterexample!)).toMatchObject({ keys: ["before"] })
  expect(findingOf(bad).some((finding) => finding.severity === "inconclusive" && finding.message.includes("changes shared translation state after suspension"))).toBe(true)
  expect(claimsOf(bad)).toEqual([])
})

test("array language preserves sparse slots and optional chains during translation lookup", async () => {
  const code = `
    import { t } from "i18next";
    export function banner(useAlias: boolean) {
      const keys = [, "ready", "waiting"];
      const selected = keys.map((entry) => entry.toUpperCase());
      const alias = useAlias ? { t } : null;
      return alias?.t(selected.slice(1)[0]);
    }
  `
  const files = { "view.ts": code, "locales/en.json": '{"READY":"Ready"}' }
  const good = await verify(files)
  expect(findingOf(good)).toEqual([])
  expect(claimsOf(good)).toHaveLength(1)
  const bad = await verify({ ...files, "view.ts": code.replace("selected.slice(1)[0]", "selected.slice(1)[1]") })
  expect(findingOf(bad)).toHaveLength(1)
  expect(JSON.parse(findingOf(bad)[0]!.counterexample!)).toMatchObject({ keys: ["WAITING"], inputs: { useAlias: "true" } })
})

test("a source proof binds the input snapshot even when a rename preserves its translation language", async () => {
  const original = 'import {t} from "i18next"; export function label() { const key = "greet"; return t(key) }'
  const files = { "label.ts": original, "locales/en.json": '{"greet":"Hello"}' }
  const renamed = await verify({ ...files, "label.ts": original.replaceAll("key", "id") })
  const base = await verify(files)
  expect(findingOf(base)).toEqual([])
  expect(findingOf(renamed)).toEqual([])
  const evidence = (report: Awaited<ReturnType<typeof verify>>) => /Evidence (sp1-[a-f0-9]+)/.exec(claimsOf(report)[0]!.detail)?.[1]
  expect(evidence(base)).toHaveLength(68)
  expect(evidence(renamed)).toHaveLength(68)
  expect(evidence(base)).not.toBe(evidence(renamed))
})
