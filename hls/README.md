# Uniqueness and Stability for the Hardy–Littlewood–Sobolev and Stein–Weiss Inequalities (Lean 4)

**Dmitry Nakonechnyi** · Faculty of Computational Mathematics and Cybernetics, Lomonosov Moscow State University

Unconditional formal verification in **Lean 4 + Mathlib4** (`leanprover/lean4:v4.34.0-rc2`) accompanying:

> *Uniqueness and stability for the Hardy–Littlewood–Sobolev and Stein–Weiss inequalities*, Zenodo preprint (2026), Concept DOI: [`10.5281/zenodo.25136079`](https://doi.org/10.5281/zenodo.25136079) (earlier versions v1–v2 appeared under the title *Global uniqueness, nondegeneracy, quantitative stability, and weighted extensions for the critical Hardy–Littlewood–Sobolev inequality*; v2 documented a conditional formalization, whereas v3+ removes all analytic hypotheses from the public theorem inputs).

## Start Here (Read in 2 Minutes Without Installing Lean)

1. **Main statement:** [`HlsLean/Main.lean` (lines 88–101)](HlsLean/Main.lean#L88-L101) — `theorem_1_global_uniqueness_all_orders` takes only the admissible parameter record `BareExponents n` and returns an extremizing pair together with its single geometric orbit across all three scalar classes ($[0, \infty), \mathbb{R}, \mathbb{C}$) and its radial Morse-index-one characterization.
2. **Core definitions:** [`HlsLean/PureBareDefinitions.lean`](HlsLean/PureBareDefinitions.lean) (`0` project imports) — inspect `BareExponents`, `swKernel`, `sharpSWConstant`, `IsBareExtremal`, `IsBarePotentialSystem`, `SameNormalizedOrbit`, and `RadialMorseTest`. Note that the paper's second Lebesgue exponent $r$ is named `q` in Lean, and `IsUnweightedSymmetric` specifies $\beta = \gamma = 0$ (the two exponents $p, q$ may differ). The small-weight supplement [`HlsLean/PureBareThm5Defs.lean`](HlsLean/PureBareThm5Defs.lean) has `PureBareDefinitions` as its sole project import (plus two direct Mathlib imports).
3. **Concrete off-diagonal application:** [`examples/UnequalPair.lean`](examples/UnequalPair.lean) instantiates Theorem 1 at $n = 2,\ \alpha = 1,\ p = 6/5,\ r = 3/2$ (below order two, unequal exponents, neither equal to $2$) with zero analytic input hypotheses.
4. **Reference-type guard:** [`HlsLean/SpecCheck.lean`](HlsLean/SpecCheck.lean) checks **85/85** public theorem types against explicit reference statements over the two `PureBare` dictionaries. It checks the size and uniqueness of both name lists, compares the inventory with `Main`, elaborates each `@` application and checks universe parameters and kernel definitional equality. Changes to a shared definition require separate review.

## Paper-to-Lean Statement Index

The paper contains six numbered theorems, two numbered remarks, supporting propositions, and Appendix A. [`HlsLean/Main.lean`](HlsLean/Main.lean) exposes **85 public theorem declarations** (**18** direct theorems and **67** checked re-exports), all depending solely on `{propext, Classical.choice, Quot.sound}`:

| Paper (PDF) | Public Lean declaration(s) in `HlsLean.Main` | Summary of what is verified |
|---|---|---|
| §1.1 & Remark 1.1 | `theorem_0_bound_and_existence`, `remark_1_admissibility`, `pure_rem_1_admissibility_necessity` | The sharp value is finite and attained exactly when $\delta, A, B > 0$. It is finite and unattained when $\delta = 0$ and $A, B > 0$. It is infinite if $\delta < 0$, $A \le 0$ or $B \le 0$. |
| Theorem 1 | `theorem_1_global_uniqueness_all_orders`, `pure_theorem_1_exact_biimplication` | Global orbit uniqueness for all $n \ge 1$, $0 < \alpha < n$, arbitrary admissible $(p, r, \beta, \gamma)$, all three scalar classes, and exact two-sided radial Morse-index-one equivalence. |
| Theorem 2(i) | `theorem_2i_full_spectrum_and_kernel`, `pure_prop_5_full_angular_spectrum` | First three radial singular levels with $1 = \lambda_1 > \lambda_2 > \lambda_3$, nonradial gap ($\sqrt{PQ}\|C_{\mathrm{nonrad}}\| < 1$ when weighted; translations span nonradial kernel when unweighted), and exact real linearized kernel ($\dim = 1$ weighted, $\dim = n + 1$ unweighted). |
| Theorem 2(ii) | `theorem_2i_full_spectrum_and_kernel` (uniform gap clause), `pure_endpoint_mass_identity`, `pure_endpoint_both_edges` | Uniform radial spectral gap $\sup_{0<c<1} P(c)Q(c)\lambda_3(c) < 1$ at fixed $0 < \alpha < \min(2, n)$ and zero weights, plus both-edge convergence ($W^P \to f_*$, $s_2(M_{f_*})^2 < 1$). |
| Theorem 3(i) | `theorem_3i_classification` | Every positive finite-energy solution belongs to the extremizer potential orbit whenever $(P, Q \ge 1) \lor (2 \le \alpha < n)$. |
| Theorem 3(ii) | `theorem_3ii_strip_and_compactness`, `pure_prop_10_sublinear_strip`, `pure_prop_11_bounded_idx`, `pure_theorem_3ii_strong_varying_Lp` | Unweighted open sublinear strip $1 - \varepsilon < \min(P, Q) \le 1$ for $0 < \alpha < \min(2, n/2)$ (with $\varepsilon$ uniform on compact order subintervals), $E \asymp m_{\mathrm{rad}}$, and bounded-index compactness. On one subsequence with a common center and scale for both slots, the normalized potentials converge strongly in $L^{P_i+1}(\mathbb R^n)$ and $L^{Q_i+1}(\mathbb R^n)$. Their cylindrical profiles converge in $C_0(\mathbb R)$ and the corresponding varying norms on the log line. [The two physical limits](HlsLean/Foundations/ParityStrengthenings.lean#L1688-L1693) use `eLpNorm` directly. The powers and normalized densities converge in $L^1(dt)$ and the radial operators converge in operator norm. |
| Theorem 3(iii) | `theorem_3iii_lane_emden` | Distributional fractional Lane–Emden system $(-\Delta)^{\alpha/2} U = V^Q$, $(-\Delta)^{\alpha/2} V = U^P$ $\leftrightarrow$ normalized Riesz integral system on $\mathcal{H}_{n,\alpha}$. |
| Theorem 4 | `theorem_4_global_two_slot_all_orders`, `theorem_4_power_sharpness_all_orders`, `theorem_4_exact_local_constant`, `pure_lieb_diagonal_n4_alpha3_funk_hecke` | Two-slot global Bianchi–Egnell stability for all $0 < \alpha < n$ and all three scalar classes, separate sharpness of $\max(2, p)$ and $\max(2, r)$, exact local constant $c_{\mathrm{loc}}$, and concentration example $c_{\mathrm{loc}}^+ = 1/8 < 7/48$ at $n = 4, \alpha = 3$. |
| Remark 6.5 | `pure_rem_2_dual_dist`, `theorem_4_dual_map`, `pure_rem_2_dual_mixed_bound`, `pure_section6_fixed_phase_product` | Dual-map quadratic criterion/failure and fixed phase/sign product bounds. |
| Theorem 5 & Prop. 7.1 | `theorem_5_physical_limits`, `theorem_5_global_slope`, `theorem_5_local_slope`, `theorem_5_angular_rate`, `theorem_5_small_weight_bounds` | Exact small-weight limits $c_{\mathrm{best}}(t)/t \to g > 0$, $c_{\mathrm{loc}}(t)/t \to \ell < \infty$, linear angular-gap rate (including the odd sector at $n = 1$), arbitrary admissible base and split $b_* \in [0, 1]$, all three scalar classes. |
| Proposition 7.2 | `pure_prop_15_conformal_dichotomy`, `theorem_5_conformal_dichotomy_physical` | Conformal dimensional dichotomy: strict monotonicity ($g = \ell$) for $n \ge 3$ vs. unique positive minimizing translation length ($g < \ell$) for $n \in \{1, 2\}$. |
| Theorem 6 | `theorem_6_smooth_analytic_hessian`, `pure_theorem_6_contDiffOn_open`, `pure_theorem_6_unified_with_lieb_diagonal` | Joint $C^\infty$ smoothness on a common open neighborhood (including faces $\beta = 0, \gamma = 0$ and tail resonances), off-resonance real analyticity, everywhere positive-definite 4D Hessian of $\log C_\sharp$, physical $C_0 / L^p$ smoothness on the unweighted face, and Lieb-diagonal $\Gamma$-formula. |
| Proposition 8.1 | `pure_prop_conformal_hessian_four_squares`, `pure_prop_conformal_hessian_diag_curv`, `pure_prop_16_chord_variance_eq_trigamma` | Four-squares conformal Hessian expansion, diagonal curvature, and physical chord-variance trigamma identity. |
| Supporting & Appendix A | `pure_prop_1_sym`, `pure_prop_1_unweighted_smooth_at_zero`, `pure_prop_2_tails_uniform`, `pure_lem_3_general_monotone_weights`, `pure_prop_7_morse_comp_full`, `pure_prop_8_chart`, `pure_prop_17_app_tp2`, `nonvacuity_all_regimes` | Radial symmetry, $C^\infty$ smoothness at $0$ (zero weights), uniform tail estimates, full-cylinder operator convergence along the Morse-one family, radial operator convergence for bounded radial index, nonnegative ordered radial minors for $2 \le \alpha < n$ (strictly positive for $\alpha > 2$ and, at $\alpha = 2$, for overlapping open intervals), and 8+ non-vacuity witnesses. |

## Independent Verification

Built on **Lean 4** (`leanprover/lean4:v4.34.0-rc2`) and **Mathlib4** (third-party helper adaptations in `Scout1/`–`Scout4/`, including Helly selection from `artnoage/lean_for_optimal_transport` and min–max helpers, are credited with full licenses in [`notices/`](notices/)).

Run the checks from the directory containing `lakefile.toml` in this snapshot. This is `hls/` in the [combined repository](https://github.com/nakonechnyidmitry-lab/critical-lemma-lean) and the root in a standalone copy. Check the local manifest before comparing results across revisions. For a fresh checkout, first fetch the Mathlib cache with `taskset -c 0-3 lake exe cache get`. The commands below use Bash on Linux or WSL with CPUs 0–3.

```bash
set -e
export LEAN_NUM_THREADS=2
taskset -c 0-3 lake build HlsLean
for file in HlsLean/{PureBareDefinitions,PureBareThm5Defs,Main,AxiomAuditAll,SpecCheck,Verify}.lean examples/UnequalPair.lean; do
  taskset -c 0-3 lake env lean -DautoImplicit=false -DwarningAsError=true "$file"
done
for target in HlsLean.{Main,AxiomAuditAll,SpecCheck}; do
  taskset -c 0-3 lake env leanchecker --fresh "$target"
done
```

Every command should exit with code `0`. Look for `PASS SpecCheck kernelIsDefEq checked=85/85`, `PASS Verify independentRawWalk theorems=85` and `PASS Main theorems=85`. The raw dependency walk fails on a missing dependency, an unsafe declaration or an axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`.

See [the verification summary](VERIFICATION_SUMMARY.md) for the build conditions, measured gate times, negative controls and SHA-256 manifest of this local snapshot.
