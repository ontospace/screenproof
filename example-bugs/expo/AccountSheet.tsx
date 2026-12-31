import React, { useState } from "react"

/**
 * Cross-component identity stale-state leak:
 * Switching `selectedUserId` updates `AccountSheet -> MemberTabs -> NotesDraft`,
 * but `NotesDraft` seeds `useState(initialNote)` with no `key={userId}` boundary,
 * leaking the previous user's unsaved draft into the next user's profile.
 */
export const AccountSheet = ({ selectedUserId }: { readonly selectedUserId: string }) => {
  return <MemberTabs userId={selectedUserId} />
}

const MemberTabs = ({ userId }: { readonly userId: string }) => {
  return <NotesDraft initialNote={userId} />
}

const NotesDraft = ({ initialNote }: { readonly initialNote: string }) => {
  const [draft] = useState(initialNote)
  return <div>{draft}</div>
}
