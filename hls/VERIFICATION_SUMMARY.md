# Critical HLS & Stein-Weiss Inequalities · Lean 4 Verification Summary

Date: 2026-12-13 · Toolchain: `leanprover/lean4:v4.34.0-rc2` · Mathlib4 `v4.34.0-rc2`

## Core Suite Audit (`HlsLean`)

All eight Lean source files in `HlsLean` (`HardyIsometry.lean`, `RieszSubharmonic.lean`, `OddReflection.lean`, `SecantTheoremB.lean`, `StabilityAndSW.lean`, `GlobalUniqueness.lean`, `HlsLean.lean`, `AxiomCheck.lean`) built cleanly under `lake build HlsLean` with warnings treated as errors (`0` errors, `0` warnings, `0` `sorry`).

The axiom audit (`HlsLean/AxiomCheck.lean`) checked `#print axioms` across **649 public theorem declarations** (covering **303 explicit public theorems**, plus aliases, projections, and generated lemmas) and verified the transitive dependencies of all **1,430 declarations** in the mathematical modules, including private proofs. No custom axioms or placeholders were found; every verified theorem depends strictly on Lean 4 standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

## Scope of Verified Results

- **Spectral rigidity and global uniqueness:** strict radial spectral gap via Hardy co-isometry conjugation, odd-reflection comparison and full nonradial kernel dimensions (unweighted and weighted), weighted Schur transfer for $2 \le \alpha < n$, sliding and self-secants, branch counting, uniqueness of normalized fibers, and physical orbit reduction.
- **Sublinear regime:** maximum bound, row splitting, cut inequality with $\gamma_0$, and first-contact valley arguments.
- **Stability and curvature:** two-sided Mazur comparison with separately optimal exponents $\max(2,p)$ and $\max(2,r)$, exact local block constants, quantitative phase alignment, Schur-complement Hessian positivity for $\log C_\sharp$, and the conformal-diagonal overlap ODE dimension dichotomy ($n \ge 3$ vs $n = 1, 2$).
- **Foundations libraries (`Scout1`–`Scout4`):** compiled Mathlib4 support modules (`0` `sorry`, `0` custom axioms) covering Marcinkiewicz/Hedberg/HLS bounds, symmetric decreasing rearrangement, Lieb existence / concentration-compactness tools, compact operators / ordered SVD / Fredholm IFT bridges, and Clarkson / fractional Fourier estimates (upstream attributions in `notices/`).

## Conditional Interface Boundary

The core `HlsLean` suite is a conditional formalization of the theorem architecture: classical 1958–2007 analytic prerequisites (concrete integral-operator realizations, score and chamber identities, spectral separation at infinity, crossing-flux convergence, compactness, local continuation charts, and attainment) are passed explicitly as typed Lean `structure` interfaces (`Path`, `Anchor`, `Representatives`, `SecantOperators`, `SecantMode`, `RadialSector`, `Chamber.of_potential`, `ScoreData`, `InverseData`) rather than hidden axioms. Systematic first-principles discharge of these interfaces into `HlsLean/Foundations/` is ongoing.
