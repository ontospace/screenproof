# Database, Transactions, and Queues Reference

Screenproof checks `drizzle-orm`, `@prisma/client`, `pg`, `mysql2`, `ioredis`, `stripe`, and `bullmq` code against `specs/frameworks/db/TransactionKernel.dfy`.

## Rules (`db/*`)

| Rule ID                     | Default | What it catches                                                                              |
| --------------------------- | ------- | -------------------------------------------------------------------------------------------- |
| `db/transaction-leak`       | `error` | Manual transaction leaks on throw or queries after terminal `COMMIT`/`ROLLBACK`              |
| `db/toctou-double-spend`    | `error` | Check-then-act balance, quota, or stock update outside a transaction or atomic `WHERE` guard |
| `db/webhook-non-idempotent` | `error` | Webhook or job consumer performs stateful write without idempotency/event ID tracking        |
| `db/lock-unreleased`        | `error` | Distributed lock acquired without release in a `finally` block                               |

## Common fixes

- Roll back manual transactions inside `catch`/`finally` on every error path, or prefer callback-scoped `db.transaction(async (tx) => ...)`.
- Wrap read-check-write updates in a transaction with `FOR UPDATE` / serializable isolation, or use an atomic conditional update (`WHERE balance >= amount`).
- Record webhook or job event IDs in a unique-constrained table (or `ON CONFLICT DO NOTHING`) before applying stateful effects.
- Release distributed locks (`redis.del(...)` / unlock) inside a `finally` block.

## Agent checklist

1. Run `screenproof check src/ --rule 'db/*' --rule 'deep/systems/*'` when editing repositories, checkout paths, webhooks, or queue workers.
2. Treat every balance, stock, seat, or coupon read-then-write as a concurrency hazard until proved atomic.
3. Verify every manual transaction and lock releases cleanly on both normal return and exception paths.
4. Keep `specs/frameworks/db/TransactionKernel.dfy` checks green with `bun scripts/verify-framework-specs.ts --framework db`.
5. Document database isolation levels, triggers, and external lock managers in `trustBoundary`.
