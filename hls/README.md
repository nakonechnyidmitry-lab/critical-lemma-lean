# Critical HLS & Stein–Weiss Inequalities in Lean 4

Complete first-principles formal verification in **Lean 4 + Mathlib4** (`leanprover/lean4:v4.34.0-rc2`) of:

> **Dmitry Nakonechnyi** (Faculty of Computational Mathematics and Cybernetics, Lomonosov Moscow State University), *Global uniqueness, nondegeneracy, quantitative stability, and weighted extensions for the critical Hardy–Littlewood–Sobolev inequality*, Zenodo preprint (2026), Concept DOI: [`10.5281/zenodo.25136079`](https://doi.org/10.5281/zenodo.25136079).

## What Is Verified

The single top-level entry file [`HlsLean/Main.lean`](HlsLean/Main.lean) exports **85 public theorems** stated purely in terms of the Mathlib-only definitions in [`HlsLean/PureBareDefinitions.lean`](HlsLean/PureBareDefinitions.lean) (`0` project imports) and [`HlsLean/PureBareThm5Defs.lean`](HlsLean/PureBareThm5Defs.lean) (imports only `PureBareDefinitions`):

- **Theorem 0 & Remark 1:** Stein–Weiss boundedness, Lieb existence, and necessity of admissibility ($A, B > 0$, $\delta > 0$, finite unattained $\delta = 0$, divergence $\delta < 0$).
- **Theorem 1:** Global uniqueness for all $n \ge 1$, $0 < \alpha < n$ (including $2 \le \alpha < n$ and $\alpha = 2$), all three scalar classes ($[0,\infty), \mathbb{R}, \mathbb{C}$), and full two-sided orbit / Morse-index characterizations.
- **Theorem 2(i)–(ii):** Complete radial/angular linearized spectrum, exact geometric kernel ($\dim = 1$ weighted, $\dim = n+1$ unweighted), uniform radial gap, and full two-sided endpoint convergence ($W^P \to f_*$, $s_2(M_{f_*})^2 < 1$).
- **Theorem 3(i)–(iii):** Full classification for $(P, Q \ge 1) \lor (2 \le \alpha)$, open sublinear strip $1 - \varepsilon < \min(P, Q) < 1$ with uniform $\varepsilon$, varying-parameter bounded-index compactness ($c_K m_{\mathrm{rad}} \le E \le C_K m_{\mathrm{rad}}$, $C_0^2$, varying $L^p$), and distributional fractional PDE $\leftrightarrow$ Riesz integral system equivalence.
- **Theorem 4 & Remark 2:** Unconditional two-slot global Bianchi–Egnell stability for all $0 < \alpha < n$ and all three scalar classes (no radial restriction), full sharpness of exponent $2$, exact local constant $c_{\mathrm{loc}}$ (including concentration and phases), physical Funk–Hecke identification at $n=4, \alpha=3$ ($c_{\mathrm{loc}}^+ = 1/8 < 7/48$), dual-map criterion/failure, and fixed phase/sign product bounds.
- **Theorem 5 & Proposition 15:** Exact small-weight limits $c_{\mathrm{best}}(t)/t \to g > 0$, $c_{\mathrm{loc}}(t)/t \to \ell < \infty$, linear angular-gap rate (including the odd sector at $n = 1$), arbitrary admissible base and split $b_* \in [0, 1]$, all three scalar classes, and conformal dimensional dichotomy ($n \ge 3$ with strict monotonicity vs $n \in \{1, 2\}$ with unique minimizer).
- **Theorem 6 & Proposition 16:** Joint $C^\infty$ smoothness (`ContDiffOn ℝ ∞` on a common open neighborhood, including faces $\beta = 0, \gamma = 0$ and tail resonances), off-resonance real analyticity, everywhere positive-definite 4D Hessian of $\log C_\sharp$, physical $C_0 / L^p$ smoothness on the unweighted face, explicit Lieb-diagonal $\Gamma$-formula, and exact four-squares spectral Hessian expansion (`eq:four-squares`, `eq:diag-curv`) including the physical chord-variance trigamma identity.
- **Supporting Propositions & Appendix A:** Global $C^\infty$ smoothness at the origin for zero weights, uniform tail estimates, discontinuous monotone-weight secant comparison, full angular spectrum, bounded-index full-cylinder operator convergence, strict ordered minors (`TP_2`) for $2 \le \alpha < n$, and 8+ explicit non-vacuity witnesses.

## Independent Verification (Reproduce From Scratch)

```bash
git clone https://github.com/nakonechnyidmitry-lab/critical-lemma-lean.git
cd critical-lemma-lean/hls
lake exe cache get
lake build HlsLean
lake env leanchecker --fresh HlsLean.Main
lake env lean -DautoImplicit=false HlsLean/Verify.lean
```

See [`VERIFICATION_SUMMARY.md`](VERIFICATION_SUMMARY.md) for the full audit log, kernel-replay timings, and SHA-256 digests.
