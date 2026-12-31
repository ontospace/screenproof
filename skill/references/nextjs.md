# Next.js Server and App Router Reference

Screenproof checks Next.js App Router layouts, pages, route handlers, Server Actions (`"use server"`), and `next/cache` usage against `specs/frameworks/nextjs/ServerKernel.dfy`.

## Rules (`nextjs/*`)

| Rule ID                         | Default   | What it catches                                                                              |
| ------------------------------- | --------- | -------------------------------------------------------------------------------------------- |
| `nextjs/server-action-auth`     | `error`   | Server Action mutates persistent state without auth check before the write                   |
| `nextjs/cache-tenant-isolation` | `error`   | Cached function (`unstable_cache`) reads tenant-scoped data without tenant key in `keyParts` |
| `nextjs/redirect-swallowed`     | `error`   | `redirect()`, `notFound()`, `forbidden()`, or `unauthorized()` swallowed by `try/catch`      |
| `nextjs/route-handler-auth`     | `warning` | Mutating `route.ts` handler (`POST`/`PUT`/`PATCH`/`DELETE`) lacks in-handler auth check      |

## Common fixes

- Call `auth()`, `getSession()`, or `requireUser()` before every mutation in `"use server"` actions and Route Handlers rather than relying only on `middleware.ts`.
- Pass `tenantId` / `userId` as a function parameter or include it in the `unstable_cache` `keyParts` array.
- Move `redirect()`, `notFound()`, `forbidden()`, and `unauthorized()` outside `try/catch`, or call `unstable_rethrow(err)` in the `catch` block.

## Agent checklist

1. Run `screenproof check app/ --rule 'nextjs/*' --rule 'deep/security/*'` when editing App Router routes, actions, or caches.
2. Check every `try/catch` that calls Next.js control-flow helpers.
3. Audit every `"use server"` export as a public HTTP endpoint.
4. Keep `specs/frameworks/nextjs/ServerKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework nextjs`.
5. Note external CDN or Redis tenant-keying policies in `trustBoundary`.
