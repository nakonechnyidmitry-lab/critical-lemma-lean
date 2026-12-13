# Critical Mathematical Proofs in Lean 4

Public Lean 4 + Mathlib4 formalizations accompanying research preprints by **Dmitry Nakonechnyi** (Faculty of Computational Mathematics and Cybernetics, Lomonosov Moscow State University).

## Subprojects

- **[`hls/`](hls/README.md)** — Complete first-principles Lean 4 (`v4.34.0-rc2`) formalization of *Global uniqueness, nondegeneracy, quantitative stability, and weighted extensions for the critical Hardy–Littlewood–Sobolev inequality* (Concept DOI: [`10.5281/zenodo.25136079`](https://doi.org/10.5281/zenodo.25136079)).
  - **Single top-level entry point:** [`hls/HlsLean/Main.lean`](hls/HlsLean/Main.lean) exporting **85 public theorems** covering Theorems 0–6, Remark 1, Remark 2, Proposition 15, Proposition 16 (four-squares conformal Hessian and diagonal curvature), Appendix A (`TP_2`), and explicit non-vacuity witnesses, stated solely in the Mathlib-only dictionary [`hls/HlsLean/PureBareDefinitions.lean`](hls/HlsLean/PureBareDefinitions.lean) + [`hls/HlsLean/PureBareThm5Defs.lean`](hls/HlsLean/PureBareThm5Defs.lean).
  - **Verification:** `84` Lean source files (`190,812` lines), `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, **100% verified from scratch** via `lake build HlsLean`, official C++ kernel replay `lake env leanchecker --fresh HlsLean.Main`, and independent `#print axioms` audit (`HlsLean/Verify.lean`: `85/85 ⊆ {propext, Classical.choice, Quot.sound}`).
