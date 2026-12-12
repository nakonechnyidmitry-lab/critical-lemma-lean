# Critical HLS & Stein–Weiss Inequalities in Lean 4

Formal verification in **Lean 4 + Mathlib4** (`leanprover/lean4:v4.34.0-rc2`) of the paper:

> **Dmitry Nakonechnyi**, *Global uniqueness, nondegeneracy, quantitative stability, and weighted extensions for the critical Hardy–Littlewood–Sobolev inequality*, Zenodo preprint (2026), DOI: [`10.5281/zenodo.25136080`](https://doi.org/10.5281/zenodo.25136080) (Concept DOI: [`10.5281/zenodo.25136079`](https://doi.org/10.5281/zenodo.25136079)).

## Verification Standard

- **0 `sorry`** across the entire codebase.
- **0 custom `axiom`s** — every exported theorem is checked via `#print axioms` to depend strictly on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
- Classical 1958–2007 analytic prerequisites that are not yet in Mathlib4 are passed explicitly as typed Lean `structure` interfaces rather than hidden axioms, and are being systematically discharged from Mathlib4 first principles under `HlsLean/Foundations/`.

## Architecture

### Core Proof Suite (`HlsLean/`) — Compiled, 0 `sorry`, 0 custom axioms
- `HlsLean/HardyIsometry.lean` — Hardy co-isometry $D_\mu = I - H_\mu$, adjoint $D_\mu^*$, marginal cancellation, `primitive` monotonicity & vanishing, `secant_contradiction`, and weighted $\mathrm{TP}_2$ transfer.
- `HlsLean/RieszSubharmonic.lean` — Direct polar-angle integral differentiation (`angular_deriv`, `angular_normalized`) for $0 < \alpha \le 2$, strict positivity of the conjugated kernel $L = D_\mu^{(r)} D_\nu^{(s)} K > 0$, operator conjugation $D_\mu \circ C \circ D_\nu^*$, and unconditional simplicity of the second radial singular value (`second_radial`, `radial_simplicity`, `radial_gap`).
- `HlsLean/OddReflection.lean` — Pointwise positivity of the odd-reflected Riesz kernel on half-spaces, full $(n+1)$-dimensional nonradial nondegeneracy for unweighted HLS, and 1-dimensional kernel for doubly weighted Stein–Weiss ($\beta + \gamma > 0$).
- `HlsLean/SecantTheoremB.lean` — Sliding secants all-solutions classification for $P, Q \ge 1$ and sublinear secant splitting.
- `HlsLean/StabilityAndSW.lean` — Two-sided Mazur comparison with separately optimal exponents $\max(2,p)$ and $\max(2,r)$, exact local stability constant minimization, quantitative phase alignment, strict positive-definiteness of the $\log C_\sharp$ Hessian, and the small-weight dimension dichotomy ($n \ge 3$ vs $n = 1, 2$).
- `HlsLean/GlobalUniqueness.lean` & `HlsLean.lean` — Top-level global uniqueness, nondegeneracy, classification, and stability assembly, plus `HlsLean/AxiomCheck.lean`.

### Full First-Principles Foundations Program (`HlsLean/Foundations/`) — In Progress
10 modular first-principles tracks systematically discharging every remaining `structure` hypothesis down to Mathlib4:
1. `HLSBound.lean` — Classical HLS & Stein–Weiss $L^p \times L^r$ boundedness.
2. `RieszRearrangement.lean` — Symmetric decreasing rearrangement $f^*$ and Riesz–Sobolev layer-cake monotonicity.
3. `LiebExistence.lean` — Lieb (1983) existence of radial-decreasing extremizers.
4. `MovingPlanesReg.lean` — Moving planes symmetry, strict radial decrease, and $C^1$/$C^\infty$ off-origin regularity.
5. `OperatorCompactness.lean` — Compactness & norm continuity of the cylindrical conditional operator $C : L^2(\nu) \to L^2(\mu)$.
6. `TailsAndChart.lean` — Uniform two-ended tails and the two-function continuation chart in $C([-\infty,\infty])^2$.
7. `MorseCompactness.lean` — Compactness of the radial Morse-index-1 family graph, second variation, and dilation score.
8. `SecantSpectrum.lean` — Discharging `Secant.Spectrum` and `SlidingInput` from `OperatorCompactness` + `Riesz.second_radial`.
9. `LeftEdgeGap.lean` — Machine-verified Section 5 (positive cut inequality, left-edge uniform radial spectral gap, sublinear strip, and bounded-index compactness).
10. `StabilityFull.lean` — Constructing `Stability.Overlap` and `Stability.Response` directly from integrals and global-to-local Bianchi–Egnell passage.

## Reproducing the Verification

```bash
lake build HlsLean
lake env lean HlsLean/AxiomCheck.lean
```

## License

MIT License.
