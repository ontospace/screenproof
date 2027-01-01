// The shared reader for Content Security Policy text. The first of two equal directives applies.
import parseContentSecurityPolicy from "content-security-policy-parser"

/** Lowercase directive names with their values. */
export type CspPolicy = ReadonlyMap<string, readonly string[]>

/** A meta element holds one policy. A comma in it is part of a value. */
export const metaPolicy = (content: string): CspPolicy => parseContentSecurityPolicy(content)

/** A comma separates policies in a header, and every policy applies. */
export const splitHeaderPolicies = (header: string): readonly string[] => header.split(",")
export const headerPolicies = (header: string): readonly CspPolicy[] => splitHeaderPolicies(header).map(metaPolicy)

/** Lowercase values of a directive, for keywords and hosts that ignore case. */
export const cspValues = (policy: CspPolicy, name: string): readonly string[] | undefined => policy.get(name)?.map((value) => value.toLowerCase())
