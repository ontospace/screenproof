import { extractRoutes } from "../extract/routes"
import type { SourceBatch } from "./define"

/** Share the route extractor between framework and standalone checks. */
export const routesOf = (ctx: Pick<SourceBatch, "ts" | "opts" | "codeFiles" | "getAst">) =>
  extractRoutes({ filePaths: ctx.opts.project.files, ts: ctx.ts, files: ctx.codeFiles.map((f) => ({ source: f.code, filePath: f.path, sourceFile: ctx.getAst(f.path, f.code) })) })
