export const COST_RULE_ID = "performance/dom-cardinality"
export const IDENTITY_RULE_ID = "performance/render-identity"

export const validCount = (value: number): boolean => Number.isSafeInteger(value) && value >= 0
