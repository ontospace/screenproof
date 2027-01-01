// Extra Dafny helper definitions emitted into the same proof as the translated module.
import { PRELUDE_SNIPPETS } from "./prelude-snippets"

const SEQ_TO_SET_CODE =
  "function SeqToSet<T(==)>(s: seq<T>): set<T> ensures forall x | x in s :: x in SeqToSet(s) ensures forall x | x in SeqToSet(s) :: x in s ensures |s| == 0 ==> SeqToSet(s) == {} && |SeqToSet(s)| == 0 ensures |s| == 1 ==> SeqToSet(s) == {s[0]} && |SeqToSet(s)| == 1 ensures |s| == 2 ==> (|SeqToSet(s)| == 2 <==> s[0] != s[1]) ensures |SeqToSet(s)| <= |s| decreases |s| { if |s| == 0 then {} else if |s| == 1 then {s[0]} else var pre := s[..|s| - 1]; var last := s[|s| - 1]; assert s == pre + [last]; SeqToSet(pre) + {last} }"

/** Append prelude snippets and on-demand verified helpers (such as `SeqToSet`) to emitted module lines. */
export const appendEmitHelpers = (lines: string[], usedPrelude: readonly string[], bodyJoined: string): void => {
  const needsSeqToSet = /\bSeqToSet\(/.test(bodyJoined)
  if (usedPrelude.length === 0 && !needsSeqToSet) return
  lines.push("  // --- TypeScript model helpers ---")
  for (const h of usedPrelude) lines.push(`  ${PRELUDE_SNIPPETS[h]!.code}`)
  if (needsSeqToSet) lines.push(`  ${SEQ_TO_SET_CODE}`)
  lines.push("")
}
