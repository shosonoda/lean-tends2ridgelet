# Comparator certificate

This directory holds a [Comparator](https://github.com/leanprover/comparator)
challenge/solution pair certifying that the main theorems of the paper are proved in the
library `LeanTends2Ridgelet` from the standard axioms only.

* `Challenge.lean` states every main theorem of the paper (one `theorem` per paper label, in
  `namespace LeanTends2Ridgelet.Challenge`) with the proof replaced by `sorry`. It imports
  **only the definition modules** of the library (`LeanTends2Ridgelet.Setting.*`). Everything in
  the import closure of the challenge is the trusted "vocabulary" of the certificate.
* `Solution.lean` imports the whole library and proves each challenge statement by the
  corresponding library theorem (`:= LeanTends2Ridgelet.<name> <explicit args in order>`).
* `config.json` lists the 51 theorem names and the permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`.

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (all constants occurring in the statement are identical in both environments)
and that its proof uses only the permitted axioms. Each challenge statement is copied verbatim
(binders, implicitness, instance arguments, hypothesis order, universe levels) from the library
theorem: every section of `Challenge.lean` reproduces the `open` lines and the
`variable`/`include`/`omit` block of the source module, so both files elaborate to identical
kernel terms. Both files set `autoImplicit false`, so a misspelt identifier in a statement is
an error rather than a silently auto-bound variable (the notation `π` is written `Real.pi` for
this reason).

## Latest run

* Date: 2026-09-27, on commit `eab1c80` (branch `main`) plus the `comparator/` files of this
  certificate; Lean `v4.32.0`, Mathlib `v4.32.0`, lean4export `v4.32.0`, fake-landrun (macOS).
* `lake build Challenge Solution`: success; the only `sorry` warnings are the 51 of `Challenge`.
* `./script/comparator.sh`: last lines

  ```
  Running Lean default kernel on solution.
  Lean default kernel accepts the solution
  Your solution is okay!
  ```

## How to run

```sh
# once: tools in ../comparator-tools/ (see the top-level README, "Comparator による検証")
./script/comparator.sh          # builds Challenge and Solution, exports, runs the checker
lake build Challenge Solution   # fast iteration on the two files
```

The expected last line of the output is `Your solution is okay!`.

## Import closure of the challenge

`Challenge.lean` imports the 17 modules `LeanTends2Ridgelet.Setting.*`. Their closure also
contains the following non-`Setting` modules (general-purpose material that the definitions
need; it is part of the trusted vocabulary):

* `LeanTends2Ridgelet.Basic.Operators` (via `Setting/Lp`),
* `LeanTends2Ridgelet.ToMathlib.Pinsker` (`tvDist`, `signedTV`; via `Setting/Particle`,
  `Setting/SampleThreshold`), `ToMathlib.SignedMeasureIntegral` (`SignedMeasure.integral`,
  `massNorm`; via `Setting/SignedSynthesis`), `ToMathlib.HalfspaceVC`,
* `LeanTends2Ridgelet.ToFoML.PseudoDimension` (`PdimLE`), `ToFoML.SauerShelahCovering`
  (via `Setting/SampleThreshold`),
* `LeanTends2Ridgelet.ToOperatorRidgelet.SpectralPower` (via `Setting/SourcePower`),
* from the dependencies: `FoML.Defs`, `FoML.Entropy.Dudley`,
  `OperatorRidgelet.ToMathlib.{PositiveEigenbasis, DiagonalHilbertBasis, TraceClassEigenbasis}`,
  and Mathlib / LeanArchitect.

## Mapping: paper label → challenge theorem → library theorem

| § | Paper label | `LeanTends2Ridgelet.Challenge.` | Library theorem (`LeanTends2Ridgelet.`) | Module |
|---|---|---|---|---|
| §2 | `lem:operators` (1) | `lem_operators_norm_synthesis_le` | `norm_synthesis_le` | `Setting/Operators` |
| §2 | `lem:moment` | `lem_moment` | `integral_fst_sq_le_of_klDiv_ne_top` | `Basic/Moment` |
| §2 | `lem:gibbs-variational` | `lem_gibbs_variational` | `gibbs_variational` | `Basic/GibbsVariational` |
| §2 | `lem:minimizer` (2), existence | `lem_minimizer_existence` | `exists_freeEnergy_minimizer` | `Basic/Existence` |
| §2 | `lem:minimizer` (3) | `lem_minimizer_gibbs` | `eq_gibbs_of_isMinimizer` | `Basic/Minimizer` |
| §2 | `lem:minimizer` (4) | `lem_minimizer_strong_convexity` | `freeEnergy_sub_eq` | `Basic/Minimizer` |
| §2 | `lem:minimizer` (2), uniqueness | `lem_minimizer_unique` | `freeEnergy_minimizer_unique` | `Basic/Minimizer` |
| §3 | `thm:m1` (a) | `thm_m1_hidden_marginal` | `hiddenMarginal_eq_of_isMinimizer` | `Structure/GibbsMinimizer` |
| §3 | `thm:m1` (b) | `thm_m1_conditional_mean` | `condMeanAmp_eq_of_isMinimizer` | `Structure/GibbsMinimizer` |
| §3 | `thm:m1` (b), coefficient measure | `thm_m1_coefficient` | `coeffMeasure_eq_of_isMinimizer` | `Structure/GibbsMinimizer` |
| §3 | `thm:m1` (c) | `thm_m1_krr` | `krr_of_isMinimizer` | `Structure/GibbsMinimizer` |
| §3 | `thm:m1` (d), bounds (reformulated) | `thm_m1_bounds` | `bounds_of_isMinimizer` | `Structure/GibbsMinimizer` |
| §3 | `thm:m1` (d), moments (reformulated) | `thm_m1_moments` | `moments_of_isMinimizer` | `Structure/GibbsMinimizer` |
| §3 | `thm:m1prime` (a) | `thm_m1prime_amplitude` | `stationary_amplitude` | `Structure/GradientFlow` |
| §3 | `thm:m1prime` (a′) | `thm_m1prime_hidden` | `stationary_hidden` | `Structure/GradientFlow` |
| §3 | `thm:m1prime` (b), residual | `thm_m1prime_krr` | `stationary_residual_eq` | `Structure/GradientFlow` |
| §3 | `thm:m1prime` (b), loss | `thm_m1prime_loss` | `stationary_loss` | `Structure/GradientFlow` |
| §3 | `prop:no-regularization` (3) | `prop_no_regularization_lambda_rate` | `IsFixedFeatureFlow.norm_sub_ridgeSolution_le` | `Structure/NoRegularization` |
| §3 | `prop:no-regularization` (1) | `prop_no_regularization_endpoint` | `IsFixedFeatureFlow.tendsto_endpoint` | `Structure/NoRegularization` |
| §3 | `prop:no-regularization` (2) | `prop_no_regularization_nullspace` | `endpoint_sub_pseudoInverse` | `Structure/NoRegularization` |
| §3 | `cor:necessity-amplitude` | `cor_necessity_amplitude` | `necessity_amplitude` | `Structure/NoRegularization` |
| §5 | `lem:uniform-deviation` | `lem_uniform_deviation` | `uniformDev_tail_bound` | `SampleThreshold/UniformDeviation` |
| §5 | `cor:m3-threshold` | `cor_m3_threshold` | `klDiv_le_of_sampleThreshold_le` | `SampleThreshold/Main` |
| §5 | `thm:m3` | `thm_m3` | `main_bound` | `SampleThreshold/Main` |
| §5 | `cor:m3-convergence` | `cor_m3_convergence` | `convergence_bound` | `SampleThreshold/Main` |
| §5 | `thm:m3-double-prime` | `thm_m3_double_prime` | `m3_double_prime` | `SampleThreshold/Linearization` |
| §5 | `cor:m3-convergence-prime` | `cor_m3_convergence_prime` | `m3_convergence_prime` | `SampleThreshold/Linearization` |
| §5 | `lem:tanh-complexity` (b) | `lem_tanh_complexity_rademacher` | `tanh_featureRademacher_le` | `SampleThreshold/Complexity` |
| §5 | `lem:tanh-complexity` (a) | `lem_tanh_complexity_pdim` | `tanhFeature_pdimLE` | `Setting/SampleThreshold` |
| §6 | `thm:m4-energy` (a) | `thm_m4_energy_comparison` | `energy_comparison_of_isMinimizer` | `RegularizationLimit/Energy` |
| §6 | `thm:m4-energy` (d) | `thm_m4_energy_pythagoras` | `pythagoras_of_isMinimizer` | `RegularizationLimit/Energy` |
| §6 | `thm:m4-strong`, L² form | `thm_m4_strong_l2` | `tendsto_norm_meanAmpLp_sub_canonicalRidgelet` | `RegularizationLimit/Convergence` |
| §6 | `thm:m4-strong`, TV form | `thm_m4_strong_tv` | `tendsto_massNorm_coeffMeasure_sub` | `RegularizationLimit/Convergence` |
| §6 | `thm:m4-weak` | `thm_m4_weak` | `coeffMeasure_tendsto_weak` | `RegularizationLimit/Convergence` |
| §6 | `cor:m4-little-o` | `cor_m4_little_o` | `little_o` | `RegularizationLimit/Convergence` |
| §6 | `thm:order-of-limits` (1)–(2) | `thm_order_of_limits_two_stages` | `order_of_limits_two_stages` | `RegularizationLimit/OrderOfLimits` |
| §6 | `thm:order-of-limits` (3) / `cor:order-of-limits-static` | `thm_order_of_limits_three_stages` | `order_of_limits_three_stages_eps` | `RegularizationLimit/OrderOfLimitsStage3` |
| §6 | `prop:tv-reduction` | `prop_tv_reduction` | `sInf_zeroTempEnergy_eq_iInf_tvEnergy` | `RegularizationLimit/TVReduction` |
| §4 | `lem:entropy-sandwich` | `lem_entropy_sandwich` | `entropy_sandwich` | `Dynamics/EntropySandwich` |
| §4 | `thm:mfld-convergence` | `thm_mfld_convergence` | `freeEnergy_sub_le_exp_mul_of_isMFLDFlow` | `Dynamics/Convergence` |
| §4 | `thm:static-chaos` | `thm_static_chaos` | `static_chaos` | `Dynamics/StaticChaos` |
| §4 | `cor:static-chaos-test-function` | `cor_static_chaos_test_function` | `integral_abs_avg_sub_le_of_isMinimizer_constant` | `Dynamics/StaticChaos` |
| §4 | `thm:static-chaos-order` | `thm_static_chaos_order` | `eventually_integral_abs_avg_sub_le_of_isErgodic` | `Dynamics/StaticChaos` |
| §4 | `lem:tanh-smooth-bounded` | `lem_tanh_smooth_bounded` | `tanhFeatureL2_smoothBounded` | `Dynamics/TanhSmoothBounded` |
| §10 | `cor:rate-sinf` | `cor_rate_sinf` | `rates_of_supNormBound` | `Rates/Main` |
| §10 | `cor:rate-high-temperature` | `cor_rate_high_temperature` | `rates_highTemp` | `Rates/Main` |
| §10 | `thm:m4-rate` (general (SC_a)) | `thm_m4_rate` | `rate_coefficient_pow` | `Rates/SourcePower` |
| §10 | `thm:joint-schedule` (i) | `thm_joint_schedule_sinf` | `joint_schedule_sinf` | `Rates/JointSchedule` |
| §10 | `thm:joint-schedule` (ii) | `thm_joint_schedule_high_temperature` | `joint_schedule_highTemp` | `Rates/JointSchedule` |
| §10 | `cor:joint-schedule-improved` (i) | `cor_joint_schedule_improved_sinf` | `joint_schedule_improved_sinf'` | `Rates/JointSchedule` |
| §10 | `cor:joint-schedule-improved` (ii) | `cor_joint_schedule_improved_high_temperature` | `joint_schedule_improved_highTemp'` | `Rates/JointSchedule` |

Reformulated statements (the only deviations from verbatim copies): the library statements of
`bounds_of_isMinimizer` and `moments_of_isMinimizer` mention the proof term
`memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin` of
`MemLp (condMeanAmp ρ) 2 (hiddenMarginal ρ)`, a theorem of the theorem module
`Structure/GibbsMinimizer`. In `thm_m1_bounds` and `thm_m1_moments` this fact is an explicit
hypothesis `hmem` and the statement uses `hmem.toLp`; by proof irrelevance the two statements are
definitionally equal, and the solution is the library theorem itself.

## Not included

Only `sorry`-free library theorems are certified (Comparator rejects `sorryAx`). Not in the
challenge:

* `thm:m1prime` (c), convergence of the finite-width gradient flow (`gradientFlow_convergence`):
  `sorry` (Łojasiewicz argument).
* `lem:lsi` (iii), `cor:uniform-lsi` (`satisfiesLSIParam_proximalGibbs`): the Gaussian LSI
  (Gross; `satisfiesLSI_gaussianReal`, `satisfiesLSI_gaussianHidden`) is `sorry` (tensorization,
  Holley–Stroock, `C^1` transport and the KL form are proved in `ToMathlib/LogSobolev/`); hence also
  `cor:mfld-unconditional` (`mfld_unconditional`) and `thm:mfld-wellposed` (`exists_isMFLDFlow`).
  `thm:mfld-convergence` is certified in its conditional form (a uniform LSI as hypothesis).
* `lem:minimizer` (5), the empirical version;
  `lem:operators` (2)–(5) and the other auxiliary lemmas (proved, but not "main results").
* Sections 9, 11, 12 and the SDE parts of Section 4 (propagation of chaos): not formalized.

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the challenge's explicit binders in order (`Solution.lean` is `Challenge.lean`
with `import LeanTends2Ridgelet` and each `sorry` replaced by the library proof term, so keep
the two files in sync). Add the new theorem name to `config.json`, update the table above and
`home_page/comparator.html`, then re-run `./script/comparator.sh` and record the result on the
certificate page.
