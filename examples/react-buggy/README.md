# React Buggy Example

Small demo components with real UI bugs that Screenproof catches statically.

| File                                   | Bug                                                                                                                 | Rule                                                                                             |
| -------------------------------------- | ------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------ |
| [`CartButton.tsx`](./CartButton.tsx)   | Batched lost state update (`setCount(count + 1)` twice, auto-fixable)                                               | `react/lost-updates`                                                                             |
| [`ProfileCard.tsx`](./ProfileCard.tsx) | Async `useEffect` calling `setProfile` without cleanup/abort                                                        | `react/async-unmount-race`, `react/strict-mode-idempotency`                                      |
| [`EmbedBridge.tsx`](./EmbedBridge.tsx) | Wildcard `postMessage(payload, "*")` target origin                                                                  | `core/postmessage-sandbox`                                                                       |
| [`ScrollFeed.tsx`](./ScrollFeed.tsx)   | Non-passive `scroll` listener (auto-fixable) + unthrottled `setOffset` + unshadowed `document.documentElement` read | `deep/jank/non-passive-scroll-listener`, `deep/jank/sync-blocker-hot-path`, `core/proto-clobber` |

## Run Screenproof

```sh
# Report findings in pretty terminal format
bunx screenproof check examples/react-buggy

# Preview safe auto-fixes without modifying files (fixes CartButton.tsx and ScrollFeed.tsx)
bunx screenproof check examples/react-buggy --fix --dry-run

# Emit SARIF for GitHub Code Scanning
bunx screenproof check examples/react-buggy --format sarif > screenproof.sarif
```
