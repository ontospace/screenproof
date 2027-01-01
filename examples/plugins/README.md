# Example plugins

Each plugin has a rule with an engine verdict, a fixture with a finding, and a safe fixture. [Authoring plugins](../../docs/authoring.md) explains the API.

| Plugin                                             | Languages                   | Engine          | Property                                                                |
| -------------------------------------------------- | --------------------------- | --------------- | ----------------------------------------------------------------------- |
| [`js-timer-delay`](./js-timer-delay/plugin.ts)     | JavaScript                  | Z3 (integers)   | A `setTimeout` delay fits in 32 bits                                    |
| [`css-clamp-bounds`](./css-clamp-bounds/plugin.ts) | CSS                         | Interval solver | The maximum of `clamp()` is not below its minimum at any viewport width |
| [`undefined-class`](./undefined-class/plugin.ts)   | JavaScript, TypeScript, CSS | Z3 (strings)    | Each class that `classList` adds occurs in a selector                   |

`test/plugin-languages.test.ts` runs each plugin on its fixtures.
