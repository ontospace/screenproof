# Prisma

Model and kernel: [`specs/frameworks/prisma/PrismaKernel.dfy`](https://github.com/ontospace/screenproof/blob/main/specs/frameworks/prisma/PrismaKernel.dfy) (`PrismaKernel`).

## Schema-aware rules

Screenproof parses `schema.prisma` (including multi-file `prisma/schema/*.prisma`) directly from the project snapshot and checks:

- `prisma/tx-client-escape` (`error`, `smt-proved`): Inside `prisma.$transaction(async (tx) => ...)`, calling the outer `prisma.<model>.*` client escapes the transaction and breaks rollback atomicity.
- `prisma/tenant-scope-missing` (`error`, `smt-proved`): On models declaring a tenant field (`tenantId`, `organizationId`, `orgId`, `workspaceId`), mutations must include that tenant predicate (or a composite unique key containing it) in `where`. Skipped when no schema declares a tenant field on the model.
- `prisma/find-then-create-race` (`error`, `smt-proved`): `findUnique`/`findFirst` followed by `if (!existing) create(...)` without `upsert`, `$transaction`, or `P2002` handling races under concurrency.
- `prisma/sensitive-field-leak` (`warning`, `smt-proved`): Directly returning `prisma.<model>.find*` on a model declaring sensitive fields (`passwordHash`, `password`, `secret`, `apiKey`, `refreshToken`, `mfaSecret`, `ssn`) without `select`/`omit` excluding them.

## Fixtures

- `examples/prisma/schema.prisma`
- `examples/prisma/TxClientEscape.ts`
- `examples/prisma/UnscopedTenantDelete.ts`
- `examples/prisma/UserSignupRace.ts`

## Verification command

```sh
screenproof check src/ --rule 'prisma/*' --agent
```
