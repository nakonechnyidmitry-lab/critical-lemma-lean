# Critical Mathematical Proofs in Lean 4

Public Lean 4 + Mathlib4 formalizations accompanying research preprints by **Dmitry Nakonechnyi**.

## Subprojects

- **[`hls/`](hls/README.md)** — Lean 4 (`v4.34.0-rc2`) formalization of *Global uniqueness, nondegeneracy, quantitative stability, and weighted extensions for the critical Hardy–Littlewood–Sobolev inequality* (Zenodo DOI: [`10.5281/zenodo.25136080`](https://doi.org/10.5281/zenodo.25136080), Concept DOI: [`10.5281/zenodo.25136079`](https://doi.org/10.5281/zenodo.25136079)).
  - **Core suite status:** 8 Lean source files, **303 explicit theorems**, **649 audited public declarations**, **0 errors**, **0 warnings**, **0 `sorry`**, **0 custom axioms** (strictly `propext`, `Classical.choice`, `Quot.sound`).
  - **Foundations program (`hls/HlsLean/Foundations/`):** systematically discharging classical 1958–2007 analytic prerequisites from Mathlib4 first principles.

- **[`interesting-notes/`](interesting-notes/README.md)** — *Interesting Notes (Интересные заметки)*: 5 working mathematical notes and preprints (orthonormal Fourier restriction, signed fractional NLS bubbles, conformal Weyl/CLR, Wasserstein barycenters $N \ge 3$, and 3D McCann optimal transport).

## License

MIT License (see [`LICENSE`](LICENSE)).
