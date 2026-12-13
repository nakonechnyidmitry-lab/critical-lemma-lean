# Critical HLS & Stein–Weiss Inequalities · Lean 4 Verification Summary

- **Author:** Dmitry Nakonechnyi (Faculty of Computational Mathematics and Cybernetics, Lomonosov Moscow State University)
- **Date:** 2026-12-13
- **Toolchain:** `leanprover/lean4:v4.34.0-rc2` · **Mathlib4:** `v4.34.0-rc2`
- **Codebase:** `84` Lean source files (`190,812` lines), `0` custom axioms, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `unsafe`/`implemented_by`/`extern`/`partial`

## From-Scratch Verification Gates (Clean Directory, Zero Prebuilt Project `.olean`s)

| Gate | Check | Result | Time |
|---|---|---|---:|
| **Gate 1A** | Clean from-scratch `lake build HlsLean` (`0` cached project `.olean`s) | **PASS (`exit 0`)** | `1014.1 s` |
| **Gate 1B** | `lake env lean -DautoImplicit=false -DwarningAsError=true` on `PureBareDefinitions`, `PureBareThm5Defs`, `Main`, `AxiomAuditAll` | **PASS (`4/4 exit 0`, `0` warnings)** | `39.9 s` |
| **Gate 2A** | Official bare C++ kernel replay: `lake env leanchecker --fresh HlsLean.Main` | **PASS (`exit 0`)** | `647.9 s` |
| **Gate 2B** | Official bare C++ kernel replay: `lake env leanchecker --fresh HlsLean.AxiomAuditAll` | **PASS (`exit 0`)** | `842.2 s` |
| **Gate 3A** | Independent `HlsLean/Verify.lean` (`#print axioms` on all **85/85** public theorems of `HlsLean.Main`) | **PASS (`85/85 ⊆ {propext, Classical.choice, Quot.sound}`)** | `23.1 s` |
| **Gate 3B** | Lexical scan of all `84` `.lean` files for forbidden tokens | **PASS (`0` hits)** | `< 1 s` |

## Recursive Type-Purity & Axiom Audit (`HlsLean/AxiomAuditAll.lean`)

```text
PASS Main theorems=85 exactCopies=67 conformalMatches=5 thm5=5 typeLeaks=0
baseImports=4537 thm5Imports=4538 baseProjectImports=0 thm5ProjectImports=1
headers=77 mainImports=5454 legacyEquiv=0
typeSymbols=1211 dictionaryUsed=209 fullSymbols=1996 dictionarySize=327
loadedHLS=58 otherProjectModules=19 importedDecls=17342 auditDecls=52
localAxioms=0 forbiddenAxioms=0 placeholders=0 allowedPostulates=[propext, Classical.choice, Quot.sound]
```

## SHA-256 Digests of Audited Entry Files

- `HlsLean/Main.lean`: `373acb0422199957a0ab44665a70278b1063f3bee5616489a53e1a19ee5f6ddb`
- `HlsLean/AxiomAuditAll.lean`: `fd71336057109e662abdb41c93cc89cbfb15f4ebb48255ea370b29aab286d14c`
- `HlsLean/Verify.lean`: `c6c24baf51841eacbb28ab2fbbff1a604f9b010d668176948b29e8402421aedf`
- `HlsLean/PureBareDefinitions.lean`: `04b81ec88f1947fd5559f08494482d960d722fbe39c134bb165051850fc79c3e`
- `HlsLean/PureBareThm5Defs.lean`: `942a827a8d4e2120bc2c1100206d58c5749b3a45121214d45d56b231bcaf2bed`
