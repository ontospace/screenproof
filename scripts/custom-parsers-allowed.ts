// Code that reads a string by index and is not a parser to replace. Each entry needs a reason.
// Do not add a tokenizer, a scanner or a grammar here. Use an adapter in src/lang/ or a library.
import type { AllowedScanner } from "./check-custom-parsers"

const group = (...entries: readonly (readonly [file: string, name: string, reason: string])[]): readonly AllowedScanner[] =>
  entries.map(([file, name, reason]) => ({ file, name, reason }))

export const ALLOWED_SCANNERS: readonly AllowedScanner[] = [
  // Permitted by the v3 plan.
  ...group(
    ["src/verify/ts-dafny/contract-expr.ts", "tokenizeContract", "the `//@` contract grammar, which is the one custom grammar of the project"],
    ["src/verify/ts-dafny/contract-expr.ts", "unescapeChar", "the `//@` contract grammar"],
    ["src/verify/ts-dafny/contracts.ts", "parseJsdocComment", "the `@screenproof-*` directives of the contract grammar"],
    ["src/verify/smt-output.ts", "scanSmtTokens", "the one reader for SMT-LIB solver output"],
    [
      "src/verify/dafny-strip-comments.ts",
      "stripDafnyComments",
      "strips Dafny comments and literals for the synchronous vacuity pre-check; @ontoapp/bayleaf exports no Dafny lexer or AST",
    ],
    [
      "src/verify/vacuity-dafny.ts",
      "isClosingGenericAngle",
      "checks Dafny generic angle brackets in the synchronous vacuity pre-check; @ontoapp/bayleaf exports no Dafny lexer or AST",
    ],
    ["src/verify/vacuity-dafny.ts", "isNonBodyOpenBrace", "distinguishes Dafny attribute/collection braces from body braces; @ontoapp/bayleaf exports no Dafny lexer or AST"],
    [
      "src/verify/vacuity-dafny.ts",
      "skipBalancedBraces",
      "skips balanced Dafny attribute/collection braces in the synchronous vacuity pre-check; @ontoapp/bayleaf exports no Dafny lexer or AST",
    ],
    ["src/verify/vacuity-dafny.ts", "extractDeclHeader", "extracts Dafny declaration/loop headers before the body brace; @ontoapp/bayleaf exports no Dafny lexer or AST"],
    ["src/verify/vacuity-dafny.ts", "findBodylessLemmaOrMethod", "detects bodyless Dafny lemmas/methods/ensures declarations; @ontoapp/bayleaf exports no Dafny lexer or AST"],
    ["src/verify/vacuity-dafny.ts", "unwrapParens", "strips balanced outer parentheses in Dafny vacuity expressions; @ontoapp/bayleaf exports no Dafny lexer or AST"],
    ["src/verify/vacuity-dafny.ts", "splitTopOp", "splits top-level Dafny boolean/comparison operators in vacuity expressions; @ontoapp/bayleaf exports no Dafny lexer or AST"],
    [
      "src/verify/vacuity-dafny.ts",
      "checkMemberVacuity",
      "checks Dafny member headers for contradictory requires or tautological ensures; @ontoapp/bayleaf exports no Dafny lexer or AST",
    ],
    [
      "src/verify/vacuity-dafny.ts",
      "loopObligations",
      "counts substantive Dafny loop invariants in the synchronous vacuity pre-check; @ontoapp/bayleaf exports no Dafny lexer or AST",
    ],
    [
      "src/verify/vacuity-dafny.ts",
      "checkDafnyVacuity",
      "counts Dafny ensures/assert/invariant obligations in the synchronous vacuity pre-check; @ontoapp/bayleaf exports no Dafny lexer or AST",
    ],
    ["src/verify/jsx-audit/languages.ts", "javascriptSchemePrefix", "the automaton for the javascript: URL scheme, which also builds the SMT language"],
    ["src/check/sanitizer/alphabet.ts", "alphabetPartition", "the character alphabet of the sanitizer automata"]
  ),
  // Automata and models that run on characters.
  ...group(
    ["src/check/postmessage/dfa.ts", "dfaAccepts", "runs a compiled automaton on a witness"],
    ["src/check/postmessage/regex-nfa.ts", "literalFrag", "builds one automaton edge for each character of a literal"],
    ["src/check/sanitizer/language.ts", "Derivatives.read", "runs an automaton on a string"],
    ["src/check/sanitizer/product.ts", "advance", "runs an automaton on a string"],
    ["src/check/sanitizer/transducer.ts", "compileRewrite", "builds and runs the replacement transducer"],
    ["src/frameworks/web/js/text.ts", "executeRegular", "runs the modeled RegExp on a string"],
    ["src/verify/auto-proof/float-regexp-match.ts", "concreteMatch", "runs the modeled RegExp on a string"],
    ["src/verify/auto-proof/float-string-code.ts", "unitAt", "the model of charCodeAt"],
    ["src/verify/auto-proof/float-records.ts", "spread", "object spread of a string copies each character"],
    ["src/extract/i18n-objects.ts", "objectLiteral", "object spread of a string copies each character"],
    ["src/verify/symbolic-reactive-runtime.ts", "record", "object spread of a string copies each character"],
    ["src/frameworks/web/js/exact-integer.ts", "digits", "the exact value of Number, parseInt and parseFloat, which BigInt does not accept as text"],
    ["src/check/i18n/message-constraints.ts", "bidiViolation", "the isolate balance of the Unicode Bidirectional Algorithm"],
    ["src/extract/css/reflow/text.ts", "TextGeometry.segments", "line breaks and white space of rendered text, after the HTML parser"]
  ),
  // Encoders, hashes and distances.
  ...group(
    ["src/bin/cli-args.ts", "levenshtein", "edit distance for a suggestion"],
    ["src/config/load.ts", "levenshtein", "edit distance for a suggestion"],
    ["src/check/agent/index.ts", "computeCanonicalArgsDigest", "a hash"],
    ["src/verify/deep/react-tree/bayleaf-lower.ts", "uniqueModuleName", "a hash"],
    ["src/receipt.ts", "utf8Bytes", "a UTF-8 encoder for code that also runs in a browser"],
    ["src/browser/crawler.ts", "escapeCssAttrValue", "writes a CSS string"],
    ["src/extract/css/visual-order/jsx-dom.ts", "hostName", "writes a CSS property name from a React style name"],
    ["src/frameworks/web/loop/model.ts", "dfyString", "writes a Dafny string"],
    ["src/verify/ts-dafny/case-conversion.ts", "escapeDafnyUtf16", "writes a Dafny string"],
    ["src/verify/deep/react-tree/ping-pong-smt.ts", "smtStr", "writes an SMT-LIB string"],
    ["src/verify/hydration/terms.ts", "encodeString", "writes an SMT-LIB string"],
    ["src/frameworks/web/storage/html-scripts.ts", "atDocumentOffset", "writes blanks that keep the line numbers of a script"]
  ),
  // Positions, one delimiter or one value.
  ...group(
    ["src/verify/bundle.ts", "findLine", "counts line ends"],
    ["src/verify/jsx-audit/findings.ts", "assetLocator", "counts line ends"],
    ["src/verify/jsx-audit/css-urls.ts", "lineStarts", "counts line ends"],
    ["src/verify/autofix-rules-dom.ts", "removeAttribute", "extends an edit over the blanks before a parsed node"],
    ["src/verify/autofix-rules-dom.ts", "fixPlainTextHtml", "extends an edit over the blanks before a parsed node"],
    ["src/verify/bayleaf-selection.ts", "solverSelection", "finds the common prefix of names"],
    ["src/check/i18n/keys.ts", "catalogPaths", "splits a message key on dots"],
    ["src/kernel/analysis.ts", "isSelected", "splits a rule name on slashes"],
    ["src/verify/ts-dafny/lower-soundness.ts", "isPathAliased", "splits a property path on dots"],
    ["src/verify/ts-dafny/fp-terms.ts", "FpTerms.script.visit", "finds the variable names that this module generates"],
    ["src/extract/css/visual-order/reading.ts", "htmlInteger", "reads one integer with the HTML rules"],
    ["src/frameworks/web/policy/sandbox.ts", "booleanFeature", "reads one integer with the HTML rules"],
    ["src/frameworks/web/policy/cookies.ts", "trimWhitespace", "removes blanks at the ends of a value"],
    ["src/verify/hydration/mount.ts", "attrValue.sanitize", "removes control characters before a URL scheme"],
    ["src/frameworks/http/witness-replay.ts", "hasCtrlOrSpace", "tests each character against one range"],
    ["src/frameworks/web/fetch/status.ts", "statusJsonPrefix", "skips the blanks before a JSON body"]
  ),
]
