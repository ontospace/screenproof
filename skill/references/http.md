# HTTP Servers and API Routes Reference

Screenproof checks `express`, `fastify`, `hono`, `koa`, and `@trpc/server` handlers against `specs/frameworks/http/MiddlewareAuthKernel.dfy` with AST checks, Z3 `QF_S` guard synthesis, and Dafny verification.

## Rules (`http/*`)

| Rule ID                         | Default | What it catches                                                                |
| ------------------------------- | ------- | ------------------------------------------------------------------------------ |
| `http/double-response`          | `error` | Handler may invoke a response-terminating write twice on one path              |
| `http/unauthenticated-mutation` | `error` | Mutating HTTP route or tRPC mutation writes data without auth middleware/check |
| `http/ssrf-url-bypass`          | `error` | Weak string URL allowlist allows SSRF host bypass                              |
| `http/path-traversal-bypass`    | `error` | Weak path prefix or traversal check allows directory escape                    |

## Common fixes

- `return` immediately after sending an error or redirect response (`return res.status(400).json(...)`).
- Protect `POST`/`PUT`/`PATCH`/`DELETE` routes and tRPC mutations with auth middleware or a dominating in-handler session check.
- Parse outbound URLs with `new URL(input)` and enforce exact `parsed.origin === ALLOWED_ORIGIN` before calling `fetch`, `axios`, or `got`.
- Resolve file paths with `path.resolve(baseDir, input)` and check `resolved.startsWith(baseDir + path.sep)`.

## Agent checklist

1. Run `screenproof check src/ --rule 'http/*' --rule 'deep/security/*'` when editing API routes, middleware, or webhook handlers.
2. Confirm every response branch terminates cleanly with `return` (or throws before headers are sent).
3. Keep `specs/frameworks/http/MiddlewareAuthKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework http`.
4. Note reverse-proxy header termination and network egress firewalls in `trustBoundary`.
