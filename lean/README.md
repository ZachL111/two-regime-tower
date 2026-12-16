# Selected Lean 4 checks

These two standalone Mathlib-free Lean 4.33.1 files verify 31 formal
declarations covering the core algebraic and combinatorial deductions of the
two-regime split-class tower, all 47 dual-phase pre-marked tiers across both
parent classes (`cls in {0, 1}` and all 99 parent classes in `P_1`), two-regime
marked tent vertex consistency (`t_* = 7*T/24`), strict parent-floor
improvement (`x_min^(0) > x_min^(1)`), cubic concave slope envelope checks at
both cell endpoints (`s_lo_cell` and `s_hi_cell`), `x_dagger` cubic dominance
(`m3(r) + m4(r)*h_dag + m5*h_dag^2 >= 0`), selector `p`-independence,
no-wraparound bounds, all four two-region chord inequalities at `n = 98,304`,
and the exact 24-term `atanh` logarithm conversion with zero `Classical.choice`
in `ExactLogBounds.lean`.

## Running the checks

From this directory, with Lean 4.33.1 on `PATH` (or via `LEAN=/path/to/lean`):

```sh
sh check.sh
```

The script rejects `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, and
`native_decide`, enforces zero `Classical.choice` in `ExactLogBounds.lean`,
verifies that every `#print axioms` declaration uses only standard foundational
axioms (at most `[propext, Classical.choice, Quot.sound]`, or zero axioms for
kernel `decide` theorems), and rejects any compiler warning. Recorded output is
in [check-output.txt](check-output.txt).

## Mapping to the manuscript

| File | Declarations | What is verified |
|---|---|---|
| `TwoRegimeGeometry.lean` | `premarked_surplus_identity`, `marked_surplus_identity`, `linear_slope_memory_surplus_identity`, `premarked_case1_cancellation`, `marked_case1_cancellation`, `carry_minus_one_z_sum`, `split_class_case1_cancellation`, `square_defect_identity`, `cubic_taylor_unified_identity`, `quadratic_sproxy_integral_identity`, `premarked_case2_surplus_bounds`, `marked_case2_strict_positivity`, `linear_slope_case2_strict_positivity`, `heterogeneous_case2_H3`, `memory_safety_case2_H2`, `linear_fractional_endpoint_min`, `marked_affine_endpoint_theorem`, `two_regime_tent_vertex_consistency`, `split_class_floor_strict_improvement`, `all_47_tiers_split_class_memory_and_geometry`, `marked_memory_two_regime_split_class`, `cubic_slope_envelope_and_xdagger_dominance`, `selector_nowrap_and_chord_geometry` | Generalized pre-marked and marked slope surplus identities, linear-x lower-floor memory surplus identity, exact Lemma 3.1 Case 1 / Lemma 3.2 split-class cancellation (shared `(t', k', cls')`), Carry `-1` conservation of `z'`, Lemma 3.3 square-defect identity, degree-5 unified cubic-slope double-integral identity, quadratic `S`-proxy integral identity, Case 2 surplus bounds and strict positivity, heterogeneous `(H3)` assembly, split-class `(H2)` memory safety with exact `-g * t'` marked budget, affine-piece endpoint minimization for linear-fractional parent bounds `(z_thr - 4*delta(t))/b(t)`, two-regime piece-by-piece affine endpoint theorem for `-g*t + 2*c_base^(c)(t) >= -kappa*x_min^(c)(1/2 + t)`, plus 6 zero-axiom kernel `decide` theorems verifying two-regime tent vertex consistency at `t_* = 7*T/24`, strict `x_min^(0) > x_min^(1)` improvement and active `cls = 0` split at `t = 0`, all 47 dual-phase split-class pre-marked tiers across `P_0` and all 99 classes in `P_1`, marked memory legality at `{0, t_*, T}`, cubic slope concavity at `s_lo_cell` and `s_hi_cell` plus `m3(r) + m4(r)*h_dag + m5*h_dag^2 >= 0` at `x_dagger`, selector `p`-independence, no-wraparound `w in (-1/10, 9/10)`, and all four chord inequalities at `n = 98,304` |
| `ExactLogBounds.lean` | `oddLcm24_divisible`, `enclosures_well_formed`, `cnat_monotone_transfer`, `c4c_monotone_transfer`, `certify_C4c_bounds`, `certify_Cnat_bounds`, `sharpness_12_dec_bounds`, `beats_prior_records_and_continuum_ceiling` | Exact 24-term `atanh` rational enclosures for `ln(1/lambda)` and `ln(2)` at `lambda = 58,051,852,769 / 10^11` with zero `Classical.choice` across the entire file (6 declarations use zero axioms; the 2 monotone transfer lemmas use only `[propext]`), certifying `C_{4c} < 2.505331885964 < 2.505331886` (breaking below `2.505331890`), `C_{nat} < 2.085825614140 < 2.085825615`, 12-decimal sharpness lower bounds, and strict improvement over `slope-memory-tower` (`0.580518525`), `premarked-tower` (`0.580518489`), Donahue v3 (`0.580518449`), and Donahue v3's 2D continuum ceiling (`0.5805184508`) |

## Scope

These files check the stated algebraic deductions, finite 47-tier and
99-parent-class geometry inequalities, cubic slope envelope and `x_dagger`
dominance inequalities, and exact logarithm conversion bounds from their
explicit hypotheses. The 89,617-node fixed-point operator inequality, all 50
marked and 282 pre-marked knot integrals (332 Stage-2 evaluations verified by
independent uncached direct replay), the cellwise cubic slope check across
`[A_lo, A_hi]`, the continuum quadratic `S`-proxy residual, the unified
quartic/quintic memory bounds, the signed linear-density chi bounds, and
piece-by-piece two-regime marked concavity are verified in exact rational
arithmetic by [verify.py](../verify.py). The continuous Fubini and Lebesgue
operator reduction, compact trimming, and random affine transfer to integer
progressions are proved in the manuscript
[two-regime-tower.tex](../two-regime-tower.tex) and are not formalized in
Lean 4 here.
