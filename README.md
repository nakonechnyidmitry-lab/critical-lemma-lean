# Critical Mathematical Proofs in Lean 4

Public Lean 4 + Mathlib4 formalizations accompanying research preprints by **Dmitry Nakonechnyi** (Faculty of Computational Mathematics and Cybernetics, Lomonosov Moscow State University).

## Subprojects

- **[`hls/`](hls/README.md)** — Unconditional Lean 4 (`v4.34.0-rc2`) formalization of *Uniqueness and stability for the Hardy–Littlewood–Sobolev and Stein–Weiss inequalities* (Concept DOI: [`10.5281/zenodo.25136079`](https://doi.org/10.5281/zenodo.25136079)).
  - **Main result:** Global orbit uniqueness of extremizers for all $n \ge 1$, $0 < \alpha < n$, and admissible exponents (including $p \ne r$ and $\alpha < 2$, where $\mathrm{TP}_2$ fails), together with nondegeneracy, classification, two-slot stability, small-weight limits, and curvature of the sharp constant. Start with [`hls/HlsLean/Main.lean`](hls/HlsLean/Main.lean#L88-L101), [`hls/HlsLean/PureBareDefinitions.lean`](hls/HlsLean/PureBareDefinitions.lean), and the concrete off-diagonal example [`hls/examples/UnequalPair.lean`](hls/examples/UnequalPair.lean).
  - **Verification:** `HlsLean.Main` exports **85 public theorem declarations** (`18` direct theorems and `67` checked re-exports) covering Theorems 1–6, Remarks 1.1 and 6.5, Propositions 7.1–7.2 and 8.1, and Appendix A, with a full statement index in [`hls/README.md`](hls/README.md). Verified on top of Mathlib4 (`0` `sorry`, `0` custom axioms; only `propext`, `Classical.choice`, `Quot.sound`) via `lake build HlsLean`, `HlsLean/SpecCheck.lean` (kernel reference-type guard), `HlsLean/Verify.lean` (independent raw kernel dependency walk), `HlsLean/AxiomAuditAll.lean`, and `lake env leanchecker --fresh`. Third-party helper adaptations are credited with licenses in [`hls/notices/`](hls/notices/).
