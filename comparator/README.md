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
* `config.json` lists the 116 theorem names and the permitted axioms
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

* Date: 2026-09-27, on commit `817f3a4` (branch `main`) plus the `comparator/` files of this
  certificate; Lean `v4.32.0`, Mathlib `v4.32.0`, lean4export `v4.32.0`, fake-landrun (macOS).
* `lake build Challenge Solution`: success; the only `sorry` warnings are the 116 of `Challenge`
  (and those replayed from the library modules that still contain `sorry`, see "Not included").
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

`Challenge.lean` imports all 21 modules `LeanTends2Ridgelet.Setting.*` (`Setting/Resolvent`,
`Setting/HeavyTail` and `Setting/SobolevInterval` are the definition modules of Section 12 and
import only `Setting/Operators`, `Setting/Feature` and `Setting/Tanh`; `Setting/Circle`, the
definition module of the circle case of Section 11, imports only `Setting/Feature` and the
dependency module `OperatorRidgelet.ToMathlib.HermiteGaussian`). Their closure also contains the
following non-`Setting` modules (general-purpose material that the definitions need; it is part
of the trusted vocabulary):

* `LeanTends2Ridgelet.Basic.Operators` (via `Setting/Lp`),
* `LeanTends2Ridgelet.ToMathlib.Pinsker` (`tvDist`, `signedTV`; via `Setting/Particle`,
  `Setting/SampleThreshold`), `ToMathlib.SignedMeasureIntegral` (`SignedMeasure.integral`,
  `massNorm`; via `Setting/SignedSynthesis`), `ToMathlib.HalfspaceVC`,
* `LeanTends2Ridgelet.ToFoML.PseudoDimension` (`PdimLE`), `ToFoML.SauerShelahCovering`
  (via `Setting/SampleThreshold`),
* `LeanTends2Ridgelet.ToOperatorRidgelet.SpectralPower` (via `Setting/SourcePower`),
* from the dependencies: `FoML.Defs`, `FoML.Entropy.Dudley`,
  `OperatorRidgelet.ToMathlib.{PositiveEigenbasis, DiagonalHilbertBasis, TraceClassEigenbasis}`,
  `OperatorRidgelet.ToMathlib.HermiteGaussian` (the real Hermite polynomials `hermiteR`, used by
  `hermiteCoeff`; via `Setting/Circle`, together with its import
  `OperatorRidgelet.ToMathlib.PolynomialGaussianSchwartz` and `LeanRidgelet.ToMathlib.GaussianSchwartz`,
  upstream-style Mathlib material of the dependency), and Mathlib / LeanArchitect.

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
| §12 | `lem:bias-integral` | `lem_bias_integral` | `integral_one_sub_tanh_mul_tanh` | `HeavyTail/BiasIntegral` |
| §12 | `lem:bias-truncation` | `lem_bias_truncation` | `EL_le` | `HeavyTail/BiasIntegral` |
| §12 | `rem:sign-network` | `rem_sign_network` | `kernelFun_signFeature` | `HeavyTail/BiasIntegral` |
| §12 | `lem:normalizing-L` | `lem_normalizing_L` | `integral_boxL` | `HeavyTail/BiasIntegral` |
| §12 | `prop:kernel-decomposition` | `prop_kernel_decomposition` | `KL_eq` | `HeavyTail/KernelLimit` |
| §12 | `thm:kernel-limit` | `thm_kernel_limit` | `abs_KL_sub_kernelInf_le` | `HeavyTail/KernelLimit` |
| §12 | `thm:order-of-limits-L` (a) | `thm_order_of_limits_L_a` | `abs_Qlam_sub_le` | `HeavyTail/Resolvent` |
| §12 | `thm:limit-ridgelet` (a) | `thm_limit_ridgelet_a` | `abs_regRidgelet_sub_le` | `HeavyTail/Resolvent` |
| §12 | `thm:order-of-limits-L` (b) | `thm_order_of_limits_L_b` | `Qlam_limit` | `HeavyTail/Resolvent` |
| §12 | `prop:energy-no-R` (a) | `prop_energy_no_R_energy` | `energy_le_Qlam_of_isMinimizer` | `HeavyTail/EnergyNoR` |
| §12 | `prop:energy-no-R` (c) | `prop_energy_no_R_c` | `energy_consequences_no_R` | `HeavyTail/EnergyNoR` |
| §12 | `thm:rkhs-H1` (ii) | `thm_rkhs_H1_ii` | `representable_iff_memH1` | `HeavyTail/RKHS` |
| §12 | `thm:rkhs-H1` (iii) | `thm_rkhs_H1_iii` | `norm_canonicalRidgelet_sq_eq_h1NormSq` | `HeavyTail/RKHS` |
| §12 | `thm:rkhs-H1` (v) | `thm_rkhs_H1_v` | `mem_ker_synthesis_iff` | `HeavyTail/RKHS` |
| §12 | `thm:range-K-limit` (i), `⊆` | `thm_range_K_limit_i_subset` | `memH2_kernelOp` | `HeavyTail/RKHS` |
| §12 | `thm:range-K-limit` (i), `⊇` | `thm_range_K_limit_i_supset` | `kernelOp_eq_of_memH2` | `HeavyTail/RKHS` |
| §12 | `thm:kernel-limit-operator` (reformulated) | `thm_kernel_limit_operator` | `norm_kernelOp_truncatedLaw_sub_le` | `HeavyTail/OrderOfLimitsL` |
| §12 | `thm:order-of-limits-L` (b), `H¹` form | `thm_order_of_limits_L_b_H1` | `tendsto_Qlam_signFeature_of_memH1` | `HeavyTail/OrderOfLimitsL` |
| §12 | `thm:order-of-limits-L` (c), inner limit (reformulated) | `thm_order_of_limits_L_c_inner` | `tendsto_Qlam_truncatedLaw` | `HeavyTail/OrderOfLimitsL` |
| §12 | `cor:L-uniform` | `cor_L_uniform` | `limsup_energy_truncatedLaw_le` | `HeavyTail/OrderOfLimitsL` |
| §12 | `thm:limit-ridgelet` (b), `H²` form | `thm_limit_ridgelet_b_H2` | `tendstoUniformly_RinfLam_of_memH2` | `HeavyTail/OrderOfLimitsL` |
| §12 | `thm:limit-ridgelet` (c), explicit form | `thm_limit_ridgelet_c_explicit` | `tendsto_uInf_ray_explicit` | `HeavyTail/OrderOfLimitsL` |
| §12 | `thm:limit-spectrum` (iii), odd | `thm_limit_spectrum_iii_odd` | `Kinf_sin` | `HeavyTail/Spectrum` |
| §12 | `thm:limit-spectrum` (iii), even | `thm_limit_spectrum_iii_even` | `Kinf_cos` | `HeavyTail/Spectrum` |
| §12 | `thm:limit-spectrum` (iii), exhaustion | `thm_limit_spectrum_iii_exhaustion` | `limit_spectrum_iii_exhaustion` | `HeavyTail/Spectrum` |
| §12 | `thm:limit-spectrum` (ii) | `thm_limit_spectrum_ii` | `limit_spectrum_ii` | `HeavyTail/Spectrum` |
| §12 | `cor:two-sided` | `cor_two_sided` | `two_sided` | `HeavyTail/Spectrum` |
| §12 | `cor:two-sided`, `μ_0` | `cor_two_sided_mu_zero` | `mu_zero_bounds` | `HeavyTail/Spectrum` |
| §12 | `thm:finite-L-window` (b) | `thm_finite_L_window_b` | `finite_L_window_b` | `HeavyTail/Spectrum` |
| §12 | `lem:ht-pythagoras` | `lem_ht_pythagoras` | `pythagoras_general` | `HeavyTail/DoubleLimit` |
| §12 | `lem:ht-master` | `lem_ht_master` | `master_inequality` | `HeavyTail/DoubleLimit` |
| §12 | `thm:ht-double-limit` (a) | `thm_ht_double_limit_a` | `double_limit_amplitude` | `HeavyTail/DoubleLimit` |
| §12 | `thm:ht-double-limit` (b) | `thm_ht_double_limit_b` | `double_limit_realization` | `HeavyTail/DoubleLimit` |
| §12 | `thm:ht-double-limit`, rate | `thm_ht_double_limit_rate` | `double_limit_rate` | `HeavyTail/DoubleLimit` |
| §12 | `thm:ht-double-limit` (c) | `thm_ht_double_limit_c` | `double_limit_schedule` | `HeavyTail/DoubleLimit` |
| §12 | `prop:ht-H1` (a) | `prop_ht_H1_a` | `H1_Qlam_le` | `HeavyTail/DoubleLimit` |
| §12 | `prop:ht-H1` (b) | `prop_ht_H1_b` | `H1_realization` | `HeavyTail/DoubleLimit` |
| §12 | `prop:ht-H1` (c) | `prop_ht_H1_c` | `H1_amplitude` | `HeavyTail/DoubleLimit` |
| §11 | `lem:hidden-law-rotation` | `lem_hidden_law_rotation` | `hiddenLaw_map_rotate` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-i-zonal` | `thm_sphere_i_zonal` | `kernelFun_eq_zonalKernel` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-i`, cosine modes | `thm_sphere_i_cos` | `kernelOp_cosModeLp` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-i`, sine modes | `thm_sphere_i_sin` | `kernelOp_sinModeLp` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-i`, trigonometric system | `thm_sphere_i_trig` | `kernelOp_trigMode` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-i-nonneg`, `0 ≤ μ_ℓ` | `thm_sphere_i_nonneg` | `mercerEigenvalue_nonneg` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-i-nonneg`, `μ_ℓ ≤ 1` | `thm_sphere_i_le_one` | `mercerEigenvalue_le_one` | `ExplicitGeometry/Circle` |
| §11 | `lem:hermite-kernel-circle` | `lem_hermite_kernel_circle` | `kernelFun_circleFeature_eq_dualActivation` | `ExplicitGeometry/CircleHermite` |
| §11 | `lem:hermite-kernel` | `lem_hermite_kernel` | `zonalKernel_eq_zonalSeries` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-ii` | `thm_sphere_ii` | `mercerEigenvalue_pos` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-iii` | `thm_sphere_iii` | `representable_iff_summable_of_pos` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-iii-udagger`, series | `thm_sphere_iii_udagger` | `hasSum_canonicalRidgelet` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-iii-udagger`, norm | `thm_sphere_iii_udagger_norm` | `norm_sq_canonicalRidgelet` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-iv`, `a = 1/2` | `thm_sphere_iv_half` | `exists_sourceCondition_half_iff_summable` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-iv`, `a = 1` | `thm_sphere_iv_one` | `exists_sourceCondition_one_iff_summable` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-iv-pow` | `thm_sphere_iv_pow` | `exists_sourceConditionPow_iff_summable` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-v` | `thm_sphere_v` | `sphere_convergence` | `ExplicitGeometry/Circle` |
| §11 | `lem:trig-orthonormal` | `lem_trig_orthonormal` | `orthonormal_trigMode` | `ExplicitGeometry/Circle` |
| §11 | `lem:singular-system`, representability | `lem_singular_system` | `representable_iff_of_eigenbasis` | `ExplicitGeometry/Circle` |
| §11 | `lem:singular-system`, `u₀†` series | `lem_singular_system_udagger` | `hasSum_canonicalRidgelet_of_eigenbasis` | `ExplicitGeometry/Circle` |
| §11 | `lem:singular-system`, norm | `lem_singular_system_norm` | `norm_sq_canonicalRidgelet_of_eigenbasis` | `ExplicitGeometry/Circle` |
| §11 | `thm:sphere-ii-odd` | `thm_sphere_ii_odd` | `mercerEigenvalue_eq_zero_of_even` | `ExplicitGeometry/Circle` |
| §11 | `lem:erf-hermite-coeff` | `lem_erf_hermite_coeff` | `hermiteCoeff_erf` | `ExplicitGeometry/Circle` |
| §11 | `prop:eigen-decay-erf` (reformulated) | `prop_eigen_decay_erf` | `mercerEigenvalue_erf_le` | `ExplicitGeometry/Circle` |
| §11 | `prop:eigen-decay-erf-analytic` (reformulated) | `prop_eigen_decay_erf_analytic` | `summable_exp_of_representable_erf` | `ExplicitGeometry/Circle` |
| §11 | `prop:eigen-decay-tanh` | `prop_eigen_decay_tanh` | `mercerEigenvalue_tanh_le` | `ExplicitGeometry/Circle` |
| §11 | `prop:eigen-decay-tanh-smooth` | `prop_eigen_decay_tanh_smooth` | `summable_rpow_of_representable_tanh` | `ExplicitGeometry/Circle` |

Reformulated statements (the only deviations from verbatim copies): the library statements of
`bounds_of_isMinimizer` and `moments_of_isMinimizer` mention the proof term
`memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin` of
`MemLp (condMeanAmp ρ) 2 (hiddenMarginal ρ)`, a theorem of the theorem module
`Structure/GibbsMinimizer`. In `thm_m1_bounds` and `thm_m1_moments` this fact is an explicit
hypothesis `hmem` and the statement uses `hmem.toLp`; by proof irrelevance the two statements are
definitionally equal, and the solution is the library theorem itself. Likewise
`norm_kernelOp_truncatedLaw_sub_le` (`thm_kernel_limit_operator`) uses the instance
`IsProbabilityMeasure (truncatedLaw α L)`, derived from `[Fact (1 < L)]` by the instance
`instIsProbabilityMeasureTruncatedLaw` of the theorem module `HeavyTail/OrderOfLimitsL`; the
challenge keeps `[Fact (1 < L)]` and takes `[IsProbabilityMeasure (truncatedLaw α L)]` as an
additional instance hypothesis (Prop-valued classes are proof-irrelevant, so the two statements
are definitionally equal and Comparator accepts the library theorem as the proof). In the same
way `tendsto_Qlam_truncatedLaw` (`thm_order_of_limits_L_c_inner`) takes
`[∀ L : ℝ, IsProbabilityMeasure (truncatedLawMax α L)]` in place of the instance
`instIsProbabilityMeasureTruncatedLawMax` of that module. Finally, the library statements of
`mercerEigenvalue_erf_le` (`prop_eigen_decay_erf`) and `summable_exp_of_representable_erf`
(`prop_eigen_decay_erf_analytic`) mention the proof terms `measurable_erf` and `abs_erf_le_one` of
the theorem module `ExplicitGeometry/CircleHermite` (as the arguments `hσ`, `hσ1` of
`circleFeature erf` and `mercerEigenvalue erf`); the challenge takes `(hσ : Measurable erf)` and
`(hσ1 : ∀ t, |erf t| ≤ 1)` as explicit hypotheses, and again proof irrelevance makes the two
statements definitionally equal.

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
* Section 12: `thm:limit-spectrum` (v) (`hasSum_mu`, `∑ μ_k = 1`: Hadamard factorization),
  the min-max form of the spectrum (`minmaxEigen_kernelOp_eq_mu`) and `thm:finite-L-window` (a)
  (`finite_L_window_a`), both resting on the min-max characterization of the eigenvalues of a
  compact self-adjoint operator, are `sorry`;
  `thm:order-of-limits-L` (c) in its iterated-limit form (`iteratedLimit_finite_iff_memH1`)
  mentions `QlamLimitL`, a definition of the theorem module `HeavyTail/OrderOfLimitsL`, so it is
  not expressible in the definition-only vocabulary (its inner limit is certified);
  the remaining auxiliary lemmas of Section 12 are proved but not "main results".
* Section 11 (circle case): `lem:erf-hermite-kernel` (`zonalKernel_erf`, the arcsine closed form
  of the erf kernel, which needs the Taylor series of `arcsin`) is `sorry`;
  `thm:sphere-i-series` (`mercerEigenvalue_eq_tsum`) mentions `zonalPowerCoeff`, a definition of
  the theorem module `ExplicitGeometry/CircleHermite`, so it is not expressible in the
  definition-only vocabulary (its consequences `thm:sphere-ii` and `prop:eigen-decay` are
  certified); the general forms of the source conditions through an eigenbasis
  (`exists_sourceCondition_half_iff`, `exists_sourceCondition_one_iff`,
  `exists_sourceConditionPow_iff`) and the remaining auxiliary lemmas (`lem:trig-basis`, the
  Gaussian tools of `ExplicitGeometry/CircleHermite`) are proved but not "main results".
* Section 9, the homogeneous-geometry part of Section 11 (general `m`) and the SDE parts of
  Section 4 (propagation of chaos): not formalized.

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the challenge's explicit binders in order (`Solution.lean` is `Challenge.lean`
with `import LeanTends2Ridgelet` and each `sorry` replaced by the library proof term, so keep
the two files in sync). Add the new theorem name to `config.json`, update the table above and
`home_page/comparator.html`, then re-run `./script/comparator.sh` and record the result on the
certificate page.
