export { calleeName, isStrLit } from "./toctou-sql"

export const WRITE_SQL_RE = /\b(?:UPDATE\s+[\w."]+\s+SET|INSERT\s+INTO|DELETE\s+FROM)\b/i
export const MUTATION_METHODS = new Set([
  "create",
  "createMany",
  "update",
  "updateMany",
  "upsert",
  "delete",
  "deleteMany",
  "insert",
  "save",
  "charge",
  "refund",
  "grantCredits",
  "creditAccount",
  "sendEmail",
  "enqueue",
  "fulfillOrder",
  "provision",
])
