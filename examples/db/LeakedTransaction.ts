// Example bug: Manual BEGIN transaction missing ROLLBACK on error + unreleased distributed lock.
import type { Pool } from "pg"
import type { Redis } from "ioredis"

export async function transferFunds(pool: Pool, fromId: string, toId: string, amount: number): Promise<void> {
  const client = await pool.connect()
  await client.query("BEGIN")
  try {
    await client.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2", [amount, fromId])
    await client.query("UPDATE accounts SET balance = balance + $1 WHERE id = $2", [amount, toId])
    await client.query("COMMIT")
  } catch (err) {
    console.error("Transfer failed:", err)
    throw err
  } finally {
    client.release()
  }
}

export async function runLockedJob(redis: Redis, jobKey: string, work: () => Promise<void>): Promise<void> {
  const ok = await redis.set(`lock:${jobKey}`, "1", "EX", 30, "NX")
  if (!ok) return
  await work()
  await redis.del(`lock:${jobKey}`)
}
