import { checkIframeSandbox } from "../check/postmessage"
import type { SourceBatch } from "../kernel/source-batch"
import { lowerHtml } from "../verify/jsx-audit/html"
import { checkCspTrustedTypes } from "../verify/sanitizer/csp"

type DocumentRule = "core/postmessage-sandbox" | "security/trusted-types"
export const documentPolicies = (ctx: SourceBatch, code: DocumentRule): void => {
  if (!ctx.opts.enabledRuleIds.has(code)) return
  const project = ctx.opts.project
  for (const file of project.files) {
    if (!/\.html?$/i.test(file) || (ctx.opts.onlyFiles && !ctx.opts.onlyFiles.has(file))) continue
    const content = project.readFile(file)
    const unknown = (message: string) => ctx.findings.push({ code, location: file, level: "unverified", severity: "inconclusive", message })
    if (content === undefined) {
      unknown("The HTML document is unavailable.")
      continue
    }
    const model = lowerHtml(content)
    const location = (offset: number) => file + ":" + content.slice(0, offset).split("\n").length
    const policies: string[] = []
    let policyOffset = 0
    if (model.gap) unknown(model.gap.reason)
    for (const node of model.elements) {
      if (node.namespace !== "html") continue
      if (code === "core/postmessage-sandbox" && node.tag === "iframe") {
        const sandbox = node.attributes.get("sandbox")
        if (!sandbox) continue
        if (sandbox.unresolvedAt !== undefined) {
          unknown("The frame's sandbox token list is unresolved.")
          continue
        }
        const id = location(node.offset)
        const tokens = sandbox.value.split(/[\t\n\f\r ]+/).filter(Boolean)
        const report = checkIframeSandbox([{ id, trustedOrigin: false, sandbox: tokens }])
        ctx.coveredRuleIds.add(code)
        for (const f of report.findings)
          ctx.findings.push({
            code,
            location: id,
            severity: f.severity === "error" ? "error" : "warning",
            level: "static-ir-proved",
            message: f.message,
            counterexample: JSON.stringify({ sandbox: tokens, assumption: "untrusted frame" }),
          })
        if (!model.gap && report.ok)
          ctx.proved.push({
            ruleId: code,
            file,
            subject: id,
            property: "The declared sandbox token set satisfies the untrusted-frame policy.",
            level: "static-ir-proved",
            detail: JSON.stringify({ sandbox: tokens }),
          })
      }
      if (code === "security/trusted-types" && node.tag === "meta" && node.inHead) {
        const header = node.attributes.get("http-equiv")
        if (header?.unresolvedAt !== undefined) {
          unknown("Cannot resolve the metadata directive.")
          continue
        }
        if (header?.value.toLowerCase() !== "content-security-policy") continue
        const value = node.attributes.get("content")
        if (value?.unresolvedAt !== undefined) {
          unknown("Cannot resolve all characters in this policy.")
          continue
        }
        if (!value) continue
        policies.push(value.value)
        policyOffset = node.offset
      }
    }
    if (policies.length) {
      const result = checkCspTrustedTypes(policies, [])
      ctx.coveredRuleIds.add(code)
      for (const f of result) ctx.findings.push({ code, severity: "warning", location: location(policyOffset), level: "static-ir-proved", message: f.message })
      if (!result.length && !model.gap && !ctx.findings.some((f) => f.code === code && f.location === file))
        ctx.proved.push({
          ruleId: code,
          file,
          subject: file,
          property: "The declared document policies require Trusted Types for script sinks.",
          level: "static-ir-proved",
          detail: `Checked ${policies.length} in-head meta policies after HTML character reference decoding. Runtime and response-header policies are outside the document model.`,
        })
    }
  }
}
