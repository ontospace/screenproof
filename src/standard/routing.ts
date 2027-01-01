import { mapAsync } from "../lang/ts/async"
import { extractRoutes } from "../extract/routes"
import type { SourceBatch } from "./define"

/** Share the route extractor between framework and standalone checks. */
export const routesOf = async (ctx: Pick<SourceBatch, "ts" | "opts" | "codeFiles" | "getAst">) =>
  extractRoutes({
    filePaths: ctx.opts.project.files,
    ts: ctx.ts,
    files: await mapAsync(ctx.codeFiles, async (f) => ({ source: f.code, filePath: f.path, sourceFile: await ctx.getAst(f.path, f.code) })),
  })
