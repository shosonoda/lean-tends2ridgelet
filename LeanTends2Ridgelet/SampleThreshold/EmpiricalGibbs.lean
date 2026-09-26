import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Sample
import LeanTends2Ridgelet.Structure.GibbsMinimizer
import LeanTends2Ridgelet.Structure.GradientFlow
import LeanTends2Ridgelet.ToMathlib.GaussianTail

/-!
# Empirical Gibbs structure, moment bounds, tails and the quadratic expansion

Section 5 of the paper (`lem:empirical-gibbs` and `lem:quadratic-expansion`).  The device of
`Setting/Sample`: the empirical problem on the sample `(x_i, y_i)_{i ≤ N}` *is* the population
problem for the empirical feature `Φ.sample x : Feature (Fin N) Z`, the uniform probability
`uniformFin N` on the index space `Fin N` and the label vector `y` as the target.  This module

* proves the dictionary (`lem:sample-dictionary-*`): `L_N = L` for the empirical feature,
  `S_N^* = S^*`, `K_{N,ν} = K_ν` (the coercion `toLpFin : ℝ^N → L²(uniformFin N)` with its
  elementary properties, the empirical residual `empResidual` and the free energy with labels
  `tildeFreeEnergy` are definitions and live in `Setting/Sample.lean`);
* instantiates `thm:m1` and `lem:minimizer` through the dictionary: the Gibbs structure of the
  empirical minimizer `ρ_N^*` (`lem:empirical-gibbs-structure`), the uniform bounds
  (`lem:empirical-gibbs-bounds`), the moment bounds (`lem:empirical-gibbs-moments`) and the
  amplitude tails (`lem:empirical-gibbs-tails`), the last one from a one-dimensional Gaussian
  tail bound (`integral_abs_indicator_gaussianReal_le`, `ToMathlib/GaussianTail`);
* proves the decomposition `L̃(ρ) = L(ρ) + ½ 𝔼 Var(Y ∣ X)` of the risk with labels
  (`lem:risk-with-labels-decomposition`) and the quadratic expansions of `ℱ̃` around `ρ*` and of
  `ℱ_N` around `ρ_N^*` (`lem:quadratic-expansion`).

Deviations from the paper are recorded in `ToDraft.md`: the tail bound is proved for the Gibbs
measure of any bounded linear potential (the paper's `ρ*`, `ρ_N^*` are the two instances), and
the risk-with-labels decomposition assumes a bounded regression function `|f| ≤ C`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The dictionary: `L²(uniformFin N) = (ℝ^N, ⟪·,·⟫_N)` -/

section Dictionary

variable {N : ℕ} [NeZero N]

variable (Φ : Feature X Z) (x : Fin N → X)

omit [NeZero N] in
/-- The realization of the empirical feature at `i` is `F_ρ(x_i)`. -/
@[blueprint "lem:sample-dictionary-realization"
  (statement := /-- For the empirical feature, $F_\rho(i)=F_\rho(x_i)$: the realization is the
    vector $F_\rho|_x=(F_\rho(x_i))_i\in\R^N$. -/)]
theorem realization_sample (ρ : Measure (ℝ × Z)) (i : Fin N) :
    realization (Φ.sample x) ρ i = realization Φ ρ (x i) := rfl

/-- The empirical risk is the population risk of the empirical feature. -/
@[blueprint "lem:sample-dictionary-risk"
  (statement := /-- $L_N(\rho)=\frac1{2N}\sum_i(F_\rho(x_i)-y_i)^2
    =\tfrac12\|F_\rho|_x-y\|_N^2$ is the population risk of the empirical feature for the
    uniform measure on $\{1,\dots,N\}$ and the target $y$. -/)]
theorem empiricalRisk_eq_populationRisk (y : Fin N → ℝ) (ρ : Measure (ℝ × Z)) :
    empiricalRisk Φ x y ρ = populationRisk (Φ.sample x) (uniformFin N) y ρ := by
  unfold empiricalRisk populationRisk
  rw [integral_uniformFin, ← mul_assoc]
  congr 1
  field_simp

/-- The empirical free energy is the free energy of the empirical feature. -/
@[blueprint "lem:sample-dictionary-free-energy"
  (statement := /-- $\calF_N(\rho)=L_N(\rho)+\beta\KL(\rho\|\mu_U)$ is the free energy of the
    empirical feature for the uniform measure on $\{1,\dots,N\}$ and the target $y$. -/)]
theorem empiricalFreeEnergy_eq_freeEnergy (y : Fin N → ℝ) (lam β : ℝ) (ν₀ : Measure Z)
    (ρ : Measure (ℝ × Z)) :
    empiricalFreeEnergy Φ x y lam β ν₀ ρ = freeEnergy (Φ.sample x) (uniformFin N) y lam β ν₀ ρ := by
  unfold empiricalFreeEnergy freeEnergy
  rw [empiricalRisk_eq_populationRisk]

/-- The empirical free energy is the free energy of the empirical feature with target
`toLpFin y ∈ L²(uniformFin N)`. -/
theorem empiricalFreeEnergy_eq_freeEnergy_toLpFin (y : Fin N → ℝ) (lam β : ℝ) (ν₀ : Measure Z)
    (ρ : Measure (ℝ × Z)) :
    empiricalFreeEnergy Φ x y lam β ν₀ ρ =
      freeEnergy (Φ.sample x) (uniformFin N) (toLpFin y) lam β ν₀ ρ := by
  rw [coeFn_toLpFin, empiricalFreeEnergy_eq_freeEnergy]

/-- The analysis map of the empirical feature is the empirical analysis map. -/
@[blueprint "lem:sample-dictionary-analysis"
  (statement := /-- For $r\in\R^N$ the analysis map of the empirical feature is
    $(S^*r)(z)=\frac1N\sum_i\varphi_z(x_i)r_i=(S_N^*r)(z)$. -/)]
theorem analysis_sample (r : Fin N → ℝ) :
    analysis (Φ.sample x) (uniformFin N) r = empAnalysis Φ x r := by
  funext z
  unfold analysis empAnalysis
  rw [integral_uniformFin]
  rfl

omit [NeZero N] in
/-- The empirical analysis map is measurable in the hidden parameter. -/
theorem measurable_empAnalysis (r : Fin N → ℝ) : Measurable (empAnalysis Φ x r) := by
  unfold empAnalysis
  exact (Finset.measurable_sum _ fun i _ => (Φ.measurable_swap (x i)).mul_const _).const_mul _

/-- The `L²(uniformFin N)` realization is the coercion of the vector `F_ρ|_x`. -/
theorem realizationLp_sample (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    realizationLp (Φ.sample x) (uniformFin N) ρ = toLpFin fun i => realization Φ ρ (x i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_realizationLp (Φ.sample x) (uniformFin N) ρ hfst] with i hi
  rw [hi, coeFn_toLpFin]
  rfl

/-- The `L²(uniformFin N)` residual is the coercion of the vector `F_ρ|_x − y`. -/
theorem residualLp_sample (y : Fin N → ℝ) (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    residualLp (Φ.sample x) (uniformFin N) (toLpFin y) ρ = toLpFin (empResidual Φ x y ρ) := by
  unfold residualLp
  rw [realizationLp_sample Φ x ρ hfst, ← toLpFin_sub]
  rfl

/-- The analysis map of the `L²` residual is the empirical analysis map of the vector residual. -/
theorem analysis_residualLp_sample (y : Fin N → ℝ) (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    analysis (Φ.sample x) (uniformFin N) (residualLp (Φ.sample x) (uniformFin N) (toLpFin y) ρ) =
      empAnalysis Φ x (empResidual Φ x y ρ) := by
  rw [residualLp_sample Φ x y ρ hfst, coeFn_toLpFin, analysis_sample]

/-- The kernel operator of the empirical feature is the empirical kernel operator. -/
@[blueprint "lem:sample-dictionary-kernel"
  (statement := /-- For $\nu\in\calP(Z)$ and $h\in\R^N$ the kernel operator of the empirical
    feature is $K_{N,\nu}$:
    $(K_\nu h)_i=\int\varphi_z(x_i)\langle\Phi_z,h\rangle_N\,\nu(\dd z)$. -/)]
theorem kernelOp_sample (ν : Measure Z) [IsProbabilityMeasure ν] (h : Fin N → ℝ) :
    kernelOp (Φ.sample x) (uniformFin N) ν (toLpFin h) = toLpFin (empKernel Φ x ν h) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_kernelOp (Φ.sample x) (uniformFin N) ν (toLpFin h)] with i hi
  rw [hi, coeFn_toLpFin, coeFn_toLpFin, analysis_sample, empKernel_apply]
  rfl

/-- The empirical kernel operator is positive semidefinite for `⟪·,·⟫_N` (for every
probability `ν`). -/
theorem empInner_empKernel_nonneg (ν : Measure Z) [IsProbabilityMeasure ν] (h : Fin N → ℝ) :
    0 ≤ empInner h (empKernel Φ x ν h) := by
  rw [← inner_toLpFin, ← kernelOp_sample, real_inner_comm]
  exact inner_kernelOp_nonneg (Φ.sample x) (uniformFin N) ν (toLpFin h)

/-- `K_{N,ν} + λ` is injective for `λ > 0` and every probability `ν`. -/
@[blueprint "lem:sample-dictionary-kernel-injective"
  (statement := /-- For $\lambda>0$ and $\nu\in\calP(Z)$, $K_{N,\nu}+\lambda$ is injective (hence
    bijective) on $\R^N$, since $K_{N,\nu}$ is positive semidefinite for
    $\langle\cdot,\cdot\rangle_N$. -/)]
theorem empKernel_add_smul_id_injective {lam : ℝ} (hlam : 0 < lam) (ν : Measure Z)
    [IsProbabilityMeasure ν] :
    Function.Injective (empKernel Φ x ν + lam • (LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) :=
  injective_add_smul_id_of_empInner_nonneg hlam (empInner_empKernel_nonneg Φ x ν)

end Dictionary

/-! ### The amplitude tails of the Gibbs measure of a bounded linear potential -/

section LinearGibbsTail

variable {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **The amplitude tail of `ρ_s = gibbs μ_U β (a s(z))`.** For `|s| ≤ C` and `T ≥ C/λ`,
`∫_{|a| > T} |a| dρ_s ≤ (C/λ + √(2β/(πλ))) exp(−(λ/(2β)) (T − C/λ)²)`: conditionally on `z`,
`a ~ 𝒩(−s(z)/λ, β/λ)` with `|−s(z)/λ| ≤ C/λ`, and `lem:gaussian-truncated-moment` applies. -/
@[blueprint "lem:gibbs-linear-tail"
  (statement := /-- Let $s$ be measurable with $|s|\le C$, $\rho_s=\hat\mu_{W_s}$ as in
    Lemma~\ref{lem:gibbs-linear-disintegration},
    $B_C:=\frac C\lambda+\sqrt{\frac{2\beta}{\pi\lambda}}$
    and $T\ge C/\lambda$. Then
    $\int_{\{|a|>T\}}|a|\dd\rho_s\le B_C\exp\bigl(-\frac\lambda{2\beta}(T-\frac C\lambda)^2\bigr)$.
    (Conditionally on $z$, $a\sim\calN(-s(z)/\lambda,\beta/\lambda)$ with
    $|s(z)/\lambda|\le C/\lambda$; apply Lemma~\ref{lem:gaussian-truncated-moment} with
    $m_0=C/\lambda$, $v=\beta/\lambda$ and integrate over $\nu_{\rho_s}$.) -/)]
theorem setIntegral_abs_fst_gibbs_linear_le (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) (ρ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ] (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2)
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) {T : ℝ} (hT : C / lam ≤ T) :
    ∫ θ in {θ : ℝ × Z | T < |θ.1|}, |θ.1| ∂ρ ≤
      (C / lam + √(2 * β / (π * lam))) * exp (-(lam / (2 * β)) * (T - C / lam) ^ 2) := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hv : (β / lam).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  set S : Set ℝ := {a | T < |a|} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
  set g : ℝ → ℝ := S.indicator fun a => |a| with hg
  have hgm : Measurable g := measurable_abs.indicator hSm
  have hg0 : ∀ a, 0 ≤ g a := fun a => Set.indicator_nonneg (fun x _ => abs_nonneg x) a
  have hgle : ∀ a, g a ≤ |a| := fun a => Set.indicator_le_self' (fun x _ => abs_nonneg x) a
  /-- Step 1: the set integral as the integral of `g(a) = |a| 1_{|a| > T}`. -/
  have h1 : ∫ θ in {θ : ℝ × Z | T < |θ.1|}, |θ.1| ∂ρ = ∫ θ, g θ.1 ∂ρ := by
    have hset : {θ : ℝ × Z | T < |θ.1|} = Prod.fst ⁻¹' S := rfl
    rw [hset, ← integral_indicator (measurable_fst hSm)]
    rfl
  /-- Step 2: transport through the disintegration `ρ_s.map swap = ν ⊗ κ_s`. -/
  have hmeas : Measurable fun p : Z × ℝ => g p.2 := hgm.comp measurable_snd
  have hint0 : Integrable (fun p : Z × ℝ => |p.2|) (ρ.map Prod.swap) := by
    rw [integrable_map_measure measurable_snd.abs.aestronglyMeasurable
      measurable_swap.aemeasurable]
    exact hfst.abs
  have hint : Integrable (fun p : Z × ℝ => g p.2) (ρ.map Prod.swap) :=
    hint0.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
      exact hgle _)
  rw [map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ] at hint
  have hsw : ∫ θ, g θ.1 ∂ρ = ∫ p, g p.2 ∂ρ.map Prod.swap := by
    rw [integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable]
    rfl
  rw [h1, hsw, map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ, Measure.integral_compProd hint]
  /-- Step 3: the inner Gaussian truncated moment, uniformly in `z`. -/
  set B := C / lam + √(2 * β / (π * lam)) with hB
  set E := exp (-(lam / (2 * β)) * (T - C / lam) ^ 2) with hE
  have hsqrt : √(2 * (β / lam) / π) = √(2 * β / (π * lam)) := by
    congr 1
    field_simp
  have hexp : exp (-(T - C / lam) ^ 2 / (2 * (β / lam))) = E := by
    rw [hE]
    congr 1
    field_simp
  have hinner : ∀ z, ∫ a, g a ∂ampKernel lam β s z ≤ B * E := by
    intro z
    rw [ampKernel_apply hs]
    have hm : |-s z / lam| ≤ C / lam := by
      rw [abs_div, abs_neg, abs_of_pos hlam]
      exact div_le_div_of_nonneg_right (hC z) hlam.le
    have := integral_abs_indicator_gaussianReal_le hv hm hT
    rwa [hvc, hsqrt, hexp] at this
  /-- Step 4: integrate over the hidden marginal. -/
  calc ∫ z, ∫ a, g a ∂ampKernel lam β s z ∂hiddenMarginal ρ
      ≤ ∫ _z, B * E ∂hiddenMarginal ρ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg hg0) (integrable_const _)
          (ae_of_all _ hinner)
    _ = B * E := by simp

end LinearGibbsTail

/-! ### `lem:empirical-gibbs` (a)–(d): the empirical minimizer through the dictionary -/

section Empirical

variable (Φ : Feature X Z) {N : ℕ} [NeZero N] (x : Fin N → X) (y : Fin N → ℝ) {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀,
    empiricalFreeEnergy Φ x y lam β ν₀ ρ ≤ empiricalFreeEnergy Φ x y lam β ν₀ ρ')

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρ] in
include hmin in
/-- A minimizer of the empirical free energy minimizes the free energy of the empirical
feature with target `toLpFin y` (the paper's `lem:minimizer`(5)). -/
@[blueprint "lem:empirical-gibbs-minimizer"
  (statement := /-- The minimizer $\rho_N^*$ of $\calF_N$ on $\calD$ is the minimizer of the
    free energy of the empirical feature $(z,i)\mapsto\varphi_z(x_i)$ for the uniform measure on
    $\{1,\dots,N\}$ and the target $y\in\R^N=L^2(\text{uniform})$; all of
    Lemma~\ref{lem:minimizer} and Theorem~\ref{thm:m1} apply to it. -/)]
theorem isMinimizer_sample_of_isEmpMinimizer :
    ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy (Φ.sample x) (uniformFin N) (toLpFin y) lam β ν₀ ρ ≤
        freeEnergy (Φ.sample x) (uniformFin N) (toLpFin y) lam β ν₀ ρ' := by
  intro ρ' hρ'
  rw [← empiricalFreeEnergy_eq_freeEnergy_toLpFin, ← empiricalFreeEnergy_eq_freeEnergy_toLpFin]
  exact hmin ρ' hρ'

include hlam hβ hρ hmin

/-- **`lem:empirical-gibbs` (a), the Gibbs form.** `ρ_N^* = gibbs μ_U β (a g_N(z))` with
`g_N = S_N^* r_N^*`. -/
@[blueprint "lem:empirical-gibbs-form"
  (statement := /-- With $r_N^*:=F_{\rho_N^*}|_x-y$ and $g_N:=S_N^*r_N^*$,
    $\rho_N^*=\hat\mu_{W_N^*}$ relative to $\mu_U$ with $W_N^*(\theta)=a\,g_N(z)$, i.e.
    $\rho_N^*(\dd\theta)\propto e^{-a g_N(z)/\beta}\mu_U(\dd\theta)$. -/)]
theorem eq_gibbs_of_isEmpMinimizer :
    ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * empAnalysis Φ x (empResidual Φ x y ρ) θ.2 := by
  have h := eq_gibbs_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀ hlam hβ ρ hρ
    (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)
  rwa [analysis_residualLp_sample Φ x y ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1]
    at h

/-- **`lem:empirical-gibbs` (a), the decomposition.**
`ρ_N^*(da dz) = ν_N^*(dz) 𝒩(−g_N(z)/λ, β/λ)(da)`. -/
@[blueprint "lem:empirical-gibbs-structure"
  (statement := /-- Let $r_N^*:=F_{\rho_N^*}|_x-y\in\R^N$, $g_N:=S_N^*r_N^*$ and
    $\nu_N^*:=\nu_{\rho_N^*}$. Then
    $\rho_N^*(\dd a\dd z)
    =\nu_N^*(\dd z)\,\calN\bigl(-g_N(z)/\lambda,\beta/\lambda\bigr)(\dd a)$. -/)]
theorem map_swap_eq_compProd_of_isEmpMinimizer :
    ρ.map Prod.swap =
      hiddenMarginal ρ ⊗ₘ ampKernel lam β (empAnalysis Φ x (empResidual Φ x y ρ)) := by
  have h := (map_swap_eq_compProd_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀ hlam
    hβ ρ hρ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)).1
  rwa [analysis_residualLp_sample Φ x y ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1]
    at h

/-- **`lem:empirical-gibbs` (a), the hidden marginal.** `ν_N^* ∝ e^{g_N²/(2λβ)} ν₀`. -/
@[blueprint "lem:empirical-gibbs-hidden-marginal"
  (statement := /-- $\nu_N^*(\dd z)
    \propto\exp\bigl(\frac{g_N(z)^2}{2\lambda\beta}\bigr)\nu_0(\dd z)$
    (with $\nu_0\propto e^{-V/\beta}\dd z$ this is
    $\nu_N^*(\dd z)
    \propto\exp\bigl(\frac{g_N(z)^2}{2\lambda\beta}-\frac{V(z)}\beta\bigr)\dd z$). -/)]
theorem hiddenMarginal_eq_of_isEmpMinimizer :
    hiddenMarginal ρ =
      gibbs ν₀ 1 fun z => -(empAnalysis Φ x (empResidual Φ x y ρ) z ^ 2) / (2 * lam * β) := by
  have h := hiddenMarginal_eq_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀ hlam hβ
    ρ hρ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)
  rwa [analysis_residualLp_sample Φ x y ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1]
    at h

/-- **`lem:empirical-gibbs` (a), the conditional mean amplitude.** `m_{ρ_N^*} = −g_N/λ`,
`ν_N^*`-a.e. -/
@[blueprint "lem:empirical-gibbs-conditional-mean"
  (statement := /-- $m_{\rho_N^*}(z)=-g_N(z)/\lambda$ for $\nu_N^*$-a.e.\ $z$. -/)]
theorem condMeanAmp_eq_of_isEmpMinimizer :
    condMeanAmp ρ =ᵐ[hiddenMarginal ρ] fun z => -empAnalysis Φ x (empResidual Φ x y ρ) z / lam := by
  have h := condMeanAmp_eq_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀ hlam hβ
    ρ hρ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)
  rwa [analysis_residualLp_sample Φ x y ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1]
    at h

/-- **`lem:empirical-gibbs` (a), kernel ridge regression.** In the finite-dimensional form:
`(K_{N,ν_N^*} + λ) r_N^* = −λ y` (which determines `r_N^*`, since `K_{N,ν_N^*} + λ` is
injective), `F_{ρ_N^*}|_x = −λ⁻¹ K_{N,ν_N^*} r_N^*`, `m_{ρ_N^*} = R^N_{λ,ν_N^*} y` (`ν_N^*`-a.e.)
and `g_N = −λ R^N_{λ,ν_N^*} y`, where `R^N_{λ,ν} y = regRidgelet (Φ.sample x) (uniformFin N) ν λ y`
is the empirical regularized ridgelet transform. -/
@[blueprint "lem:empirical-gibbs-krr"
  (statement := /-- With $K:=K_{N,\nu_N^*}$,
    \[
      (K+\lambda)r_N^*=-\lambda y,\qquad F_{\rho_N^*}|_x=-\lambda^{-1}Kr_N^*,\qquad
      m_{\rho_N^*}=R^N_{\lambda,\nu_N^*}y\ (\nu_N^*\text{-a.e.}),\qquad
      g_N=-\lambda R^N_{\lambda,\nu_N^*}y ,
    \]
    and $K+\lambda$ is injective on $\R^N$, so that $r_N^*=-\lambda(K+\lambda)^{-1}y$ and
    $F_{\rho_N^*}|_x=K(K+\lambda)^{-1}y$. -/)]
theorem empKrr_of_isEmpMinimizer :
    empKernel Φ x (hiddenMarginal ρ) (empResidual Φ x y ρ) + lam • empResidual Φ x y ρ =
        -(lam • y) ∧
      Function.Injective (empKernel Φ x (hiddenMarginal ρ) +
        lam • (LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) ∧
      (fun i => realization Φ ρ (x i)) =
        -(1 / lam) • empKernel Φ x (hiddenMarginal ρ) (empResidual Φ x y ρ) ∧
      condMeanAmp ρ =ᵐ[hiddenMarginal ρ]
        regRidgelet (Φ.sample x) (uniformFin N) (hiddenMarginal ρ) lam (toLpFin y) ∧
      empAnalysis Φ x (empResidual Φ x y ρ) = fun z =>
        -lam * regRidgelet (Φ.sample x) (uniformFin N) (hiddenMarginal ρ) lam (toLpFin y) z := by
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  obtain ⟨hr, -, hm, hs⟩ := krr_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀ hlam hβ
    ρ hρ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)
  rw [analysis_residualLp_sample Φ x y ρ hfst] at hs
  set ν := hiddenMarginal ρ with hν_def
  set r := empResidual Φ x y ρ with hr_def
  /-- Step 1: `(K_ν + λ) r = −λ y` in `L²(uniformFin N)`, from `r = −λ (K_ν + λ)⁻¹ y`. -/
  have h1 : kernelOp (Φ.sample x) (uniformFin N) ν (toLpFin r) + lam • toLpFin r =
      -lam • toLpFin y := by
    rw [← residualLp_sample Φ x y ρ hfst, hr, map_smul, smul_comm lam (-lam), ← smul_add,
      kernelOp_kernelResolvent_add_smul _ _ _ lam hlam]
  /-- Step 2: transport to `ℝ^N` through the dictionary. -/
  have h2 : empKernel Φ x ν r + lam • r = -(lam • y) := by
    rw [kernelOp_sample, ← toLpFin_smul, ← toLpFin_add, neg_smul, ← toLpFin_smul,
      ← toLpFin_neg] at h1
    exact toLpFin_injective h1
  refine ⟨h2, empKernel_add_smul_id_injective Φ x hlam ν, ?_, hm, hs⟩
  /-- Step 3: `F_{ρ}|_x = r + y = −λ⁻¹ K_ν r`. -/
  funext i
  have h3 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h3
  have h4 : realization Φ ρ (x i) = r i + y i := by rw [hr_def, empResidual_apply]; ring
  rw [h4]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- **`lem:empirical-gibbs` (b), the empirical bounds.** If `|y_i| ≤ Ymax` for all `i` then
`‖r_N^*‖_N ≤ ‖y‖_N ≤ Ymax`, `|g_N| ≤ Ymax` and `|m_{ρ_N^*}| ≤ Ymax/λ` (`ν_N^*`-a.e.). -/
@[blueprint "lem:empirical-gibbs-bounds"
  (statement := /-- If $|y_i|\le\Ymax$ for all $i$, then deterministically
    $\|r_N^*\|_N\le\|y\|_N\le\Ymax$, $\sup_z|g_N(z)|\le\Ymax$ and
    $|m_{\rho_N^*}(z)|\le\Ymax/\lambda$ for $\nu_N^*$-a.e.\ $z$. -/)]
theorem bounds_of_isEmpMinimizer {Ymax : ℝ} (hy : ∀ i, |y i| ≤ Ymax) :
    empNorm (empResidual Φ x y ρ) ≤ empNorm y ∧ empNorm y ≤ Ymax ∧
      (∀ z, |empAnalysis Φ x (empResidual Φ x y ρ) z| ≤ Ymax) ∧
      ∀ᵐ z ∂hiddenMarginal ρ, |condMeanAmp ρ z| ≤ Ymax / lam := by
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  obtain ⟨h1, h2, -, h4, -⟩ := bounds_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀
    hlam hβ ρ hρ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)
  rw [residualLp_sample Φ x y ρ hfst, norm_toLpFin, norm_toLpFin] at h1
  rw [analysis_residualLp_sample Φ x y ρ hfst] at h2
  have hy' : ‖toLpFin y‖ ≤ Ymax := norm_toLpFin_le hy
  refine ⟨h1, empNorm_le_of_abs_le hy, fun z => (h2 z).trans hy', ?_⟩
  filter_upwards [h4] with z hz
  exact hz.trans (div_le_div_of_nonneg_right hy' hlam.le)

/-- **`lem:empirical-gibbs` (c), the empirical moment bounds.** If `|y_i| ≤ Ymax` then
`∫ |a| dρ_N^* ≤ B = Ymax/λ + √(2β/(πλ))` and `∫ a² dρ_N^* ≤ Ymax²/λ² + β/λ`. -/
@[blueprint "lem:empirical-gibbs-moments"
  (statement := /-- If $|y_i|\le\Ymax$ for all $i$, then deterministically
    $\int|a|\dd\rho_N^*\le B:=\frac{\Ymax}\lambda+\sqrt{\frac{2\beta}{\pi\lambda}}$ and
    $\int a^2\dd\rho_N^*\le\frac{\Ymax^2}{\lambda^2}+\frac\beta\lambda$. -/)]
theorem moments_of_isEmpMinimizer {Ymax : ℝ} (hy : ∀ i, |y i| ≤ Ymax) :
    ∫ θ, |θ.1| ∂ρ ≤ Ymax / lam + √(2 * β / (π * lam)) ∧
      ∫ θ, θ.1 ^ 2 ∂ρ ≤ Ymax ^ 2 / lam ^ 2 + β / lam := by
  obtain ⟨h1, -, h3⟩ := moments_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀
    hlam hβ ρ hρ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ hmin)
  have hy' : ‖toLpFin y‖ ≤ Ymax := norm_toLpFin_le hy
  have hy2 : ‖toLpFin y‖ ^ 2 ≤ Ymax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
  constructor
  · refine h1.trans ?_
    gcongr
  · refine h3.trans ?_
    have := min_le_left (‖toLpFin y‖ ^ 2 / lam ^ 2) (‖toLpFin y‖ ^ 2 / (4 * lam))
    have h5 : ‖toLpFin y‖ ^ 2 / lam ^ 2 ≤ Ymax ^ 2 / lam ^ 2 := by gcongr
    linarith

/-- **`lem:empirical-gibbs` (d), the empirical tails.** If `|y_i| ≤ Ymax` and `T ≥ Ymax/λ` then
`∫_{|a| > T} |a| dρ_N^* ≤ B exp(−(λ/(2β)) (T − Ymax/λ)²)` with `B = Ymax/λ + √(2β/(πλ))`. -/
@[blueprint "lem:empirical-gibbs-tails"
  (statement := /-- If $|y_i|\le\Ymax$ for all $i$ and $T\ge\Ymax/\lambda$, then
    deterministically
    $\int_{\{|a|>T\}}|a|\dd\rho_N^*
    \le B\exp\bigl(-\frac\lambda{2\beta}(T-\frac{\Ymax}\lambda)^2\bigr)$,
    $B=\frac{\Ymax}\lambda+\sqrt{\frac{2\beta}{\pi\lambda}}$. -/)]
theorem tails_of_isEmpMinimizer {Ymax : ℝ} (hy : ∀ i, |y i| ≤ Ymax) {T : ℝ}
    (hT : Ymax / lam ≤ T) :
    ∫ θ in {θ : ℝ × Z | T < |θ.1|}, |θ.1| ∂ρ ≤
      (Ymax / lam + √(2 * β / (π * lam))) * exp (-(lam / (2 * β)) * (T - Ymax / lam) ^ 2) :=
  setIntegral_abs_fst_gibbs_linear_le ν₀ hlam hβ (measurable_empAnalysis Φ x _)
    (bounds_of_isEmpMinimizer Φ x y ν₀ hlam hβ ρ hρ hmin hy).2.2.1 ρ
    (eq_gibbs_of_isEmpMinimizer Φ x y ν₀ hlam hβ ρ hρ hmin)
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1 hT

end Empirical

/-! ### `lem:empirical-gibbs` (b)–(d) for the population minimizer -/

section Population

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hlam hβ hρ hmin

/-- **`lem:empirical-gibbs` (b), the population bounds.** If `‖f‖ ≤ Ymax` then `‖r*‖ ≤ Ymax`,
`|g*| ≤ Ymax` and `|m_{ρ*}| ≤ Ymax/λ` (`ν*`-a.e.). -/
@[blueprint "lem:empirical-gibbs-bounds-population"
  (statement := /-- If $\|f\|_{L^2(P_X)}\le\Ymax$ then, with $g^*:=S^*r^*$ as in
    Theorem~\ref{thm:m1}, $\|r^*\|_{L^2(P_X)}\le\|f\|_{L^2(P_X)}\le\Ymax$,
    $\sup_z|g^*(z)|\le\Ymax$ and $|m_{\rho^*}(z)|\le\Ymax/\lambda$ for $\nu^*$-a.e.\ $z$. -/)]
theorem bounds_of_isMinimizer_of_norm_le {Ymax : ℝ} (hf : ‖f‖ ≤ Ymax) :
    ‖residualLp Φ P f ρ‖ ≤ Ymax ∧ (∀ z, |analysis Φ P (residualLp Φ P f ρ) z| ≤ Ymax) ∧
      ∀ᵐ z ∂hiddenMarginal ρ, |condMeanAmp ρ z| ≤ Ymax / lam := by
  obtain ⟨h1, h2, -, h4, -⟩ := bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  refine ⟨h1.trans hf, fun z => (h2 z).trans hf, ?_⟩
  filter_upwards [h4] with z hz
  exact hz.trans (div_le_div_of_nonneg_right hf hlam.le)

/-- **`lem:empirical-gibbs` (c), the population moment bounds.** If `‖f‖ ≤ Ymax` then
`∫ |a| dρ* ≤ B` and `∫ a² dρ* ≤ Ymax²/λ² + β/λ`. -/
@[blueprint "lem:empirical-gibbs-moments-population"
  (statement := /-- If $\|f\|_{L^2(P_X)}\le\Ymax$ then
    $\int|a|\dd\rho^*\le B=\frac{\Ymax}\lambda+\sqrt{\frac{2\beta}{\pi\lambda}}$ and
    $\int a^2\dd\rho^*\le\frac{\Ymax^2}{\lambda^2}+\frac\beta\lambda$. -/)]
theorem moments_of_isMinimizer_of_norm_le {Ymax : ℝ} (hf : ‖f‖ ≤ Ymax) :
    ∫ θ, |θ.1| ∂ρ ≤ Ymax / lam + √(2 * β / (π * lam)) ∧
      ∫ θ, θ.1 ^ 2 ∂ρ ≤ Ymax ^ 2 / lam ^ 2 + β / lam := by
  obtain ⟨h1, -, h3⟩ := moments_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hf2 : ‖f‖ ^ 2 ≤ Ymax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
  constructor
  · refine h1.trans ?_
    gcongr
  · refine h3.trans ?_
    have := min_le_left (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam))
    have h5 : ‖f‖ ^ 2 / lam ^ 2 ≤ Ymax ^ 2 / lam ^ 2 := by gcongr
    linarith

/-- **`lem:empirical-gibbs` (d), the population tails.** If `‖f‖ ≤ Ymax` and `T ≥ Ymax/λ` then
`∫_{|a| > T} |a| dρ* ≤ B exp(−(λ/(2β)) (T − Ymax/λ)²)`. -/
@[blueprint "lem:empirical-gibbs-tails-population"
  (statement := /-- If $\|f\|_{L^2(P_X)}\le\Ymax$ and $T\ge\Ymax/\lambda$, then
    $\int_{\{|a|>T\}}|a|\dd\rho^*
    \le B\exp\bigl(-\frac\lambda{2\beta}(T-\frac{\Ymax}\lambda)^2\bigr)$. -/)]
theorem tails_of_isMinimizer_of_norm_le {Ymax : ℝ} (hf : ‖f‖ ≤ Ymax) {T : ℝ}
    (hT : Ymax / lam ≤ T) :
    ∫ θ in {θ : ℝ × Z | T < |θ.1|}, |θ.1| ∂ρ ≤
      (Ymax / lam + √(2 * β / (π * lam))) * exp (-(lam / (2 * β)) * (T - Ymax / lam) ^ 2) :=
  setIntegral_abs_fst_gibbs_linear_le ν₀ hlam hβ
    (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable)
    (bounds_of_isMinimizer_of_norm_le Φ P f ν₀ hlam hβ ρ hρ hmin hf).2.1 ρ
    (eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin)
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1 hT

end Population

/-! ### The risk with labels and the quadratic expansion (`lem:quadratic-expansion`) -/

section RiskWithLabels

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]

/-- For bounded labels and a bounded `f`, the residual `Y − f(X)` is square integrable. -/
theorem integrable_sq_sub_of_bounded {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) {Ymax : ℝ} (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) :
    Integrable (fun p : X × ℝ => (p.2 - f p.1) ^ 2) Q :=
  Integrable.of_bound ((measurable_snd.sub (hf.comp measurable_fst)).pow_const 2
    |>.aestronglyMeasurable) ((Ymax + C) ^ 2) (by
      filter_upwards [hY] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |p.2 - f p.1| ≤ |p.2| + |f p.1| := abs_sub _ _
        _ ≤ Ymax + C := add_le_add hp (hfC _))

/-- **The decomposition of the risk with labels.** For a regression function `f` of `Q`
(bounded by `C`), bounded labels and `a ∈ L¹(ρ)`,
`L̃(ρ) = L(ρ) + ½ 𝔼(Y − f(X))²`, where `L` is the population risk for `P_X = Q.fst` and the
target `f` (the tower property `𝔼[(F_ρ(X) − f(X))(Y − f(X))] = 0`). -/
@[blueprint "lem:risk-with-labels-decomposition"
  (statement := /-- Let $f$ be a regression function of $Q$ with $|f|\le C$, $|Y|\le\Ymax$
    a.s., and $\rho$ with $\int|a|\dd\rho<\infty$. Then
    $\tilde L(\rho)=L(\rho)+\tfrac12\,\E(Y-f(X))^2=L(\rho)+\tfrac12\,\E\,\mathrm{Var}(Y\mid X)$,
    since
    $\E[(F_\rho(X)-f(X))(f(X)-Y)]=0$ by the tower property. -/)]
theorem tildeRisk_eq_populationRisk_add {f : X → ℝ} (hf : IsRegressionFunction Q f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) {Ymax : ℝ} (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (ρ : Measure (ℝ × Z))
    [SFinite ρ] (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    tildeRisk Φ Q ρ = populationRisk Φ Q.fst f ρ + (1 / 2) * ∫ p, (p.2 - f p.1) ^ 2 ∂Q := by
  obtain ⟨hfm, horth⟩ := hf
  set g : X → ℝ := fun x => realization Φ ρ x - f x with hg
  have hgm : Measurable g := (measurable_realization Φ ρ).sub hfm
  have hgC : ∀ x, |g x| ≤ ∫ θ, |θ.1| ∂ρ + C := fun x =>
    (abs_sub _ _).trans (add_le_add (abs_realization_le Φ ρ hfst x) (hfC x))
  /-- Step 1: pointwise, `(F_ρ − Y)² = g² − 2 (Y − f) g + (Y − f)²` with `g = F_ρ − f`. -/
  have hpt : ∀ p : X × ℝ, (realization Φ ρ p.1 - p.2) ^ 2 =
      g p.1 ^ 2 - 2 * ((p.2 - f p.1) * g p.1) + (p.2 - f p.1) ^ 2 := fun p => by
    rw [hg]
    ring
  /-- Step 2: integrability of the three terms. -/
  have hg2 : Integrable (fun p : X × ℝ => g p.1 ^ 2) Q :=
    Integrable.of_bound ((hgm.comp measurable_fst).pow_const 2).aestronglyMeasurable
      ((∫ θ, |θ.1| ∂ρ + C) ^ 2) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgC _) 2)
  have hYf : Integrable (fun p : X × ℝ => p.2 - f p.1) Q :=
    Integrable.of_bound (measurable_snd.sub (hfm.comp measurable_fst)).aestronglyMeasurable
      (Ymax + C) (by
        filter_upwards [hY] with p hp
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add hp (hfC _)))
  have hcross : Integrable (fun p : X × ℝ => (p.2 - f p.1) * g p.1) Q :=
    hYf.mul_bdd (c := ∫ θ, |θ.1| ∂ρ + C) (hgm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgC _)
  have hYf2 := integrable_sq_sub_of_bounded Q hfm hfC hY
  have hsub : Integrable (fun p : X × ℝ => g p.1 ^ 2 - 2 * ((p.2 - f p.1) * g p.1)) Q :=
    hg2.sub (hcross.const_mul 2)
  /-- Step 3: the tower property kills the cross term, and `∫ g² dQ = ∫ (F_ρ − f)² dP_X`. -/
  have horth' : ∫ p, (p.2 - f p.1) * g p.1 ∂Q = 0 := horth g hgm ⟨_, hgC⟩
  have hmap : ∫ p, g p.1 ^ 2 ∂Q = ∫ x, (realization Φ ρ x - f x) ^ 2 ∂Q.fst := by
    rw [Measure.fst, integral_map measurable_fst.aemeasurable
      (hgm.pow_const 2).aestronglyMeasurable]
  unfold tildeRisk populationRisk
  simp_rw [hpt]
  rw [integral_add hsub hYf2, integral_sub hg2 (hcross.const_mul 2),
    integral_const_mul, horth', hmap]
  ring

/-- Differences of the risk with labels are differences of the population risk. -/
@[blueprint "lem:risk-with-labels-sub"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:risk-with-labels-decomposition}, for
    $\rho,\rho'$ with integrable amplitude,
    $\tilde L(\rho)-\tilde L(\rho')=L(\rho)-L(\rho')$. -/)]
theorem tildeRisk_sub_eq {f : X → ℝ} (hf : IsRegressionFunction Q f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) {Ymax : ℝ} (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (ρ ρ' : Measure (ℝ × Z))
    [SFinite ρ] [SFinite ρ'] (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ)
    (hfst' : Integrable (fun θ : ℝ × Z => θ.1) ρ') :
    tildeRisk Φ Q ρ - tildeRisk Φ Q ρ' =
      populationRisk Φ Q.fst f ρ - populationRisk Φ Q.fst f ρ' := by
  rw [tildeRisk_eq_populationRisk_add Φ Q hf hfC hY ρ hfst,
    tildeRisk_eq_populationRisk_add Φ Q hf hfC hY ρ' hfst']
  ring

/-- **`lem:quadratic-expansion`, the population expansion.** For the minimizer `ρ*` of the free
energy with target `f' ∈ L²(P_X)`, `f' = f` a.e. for a regression function `f` of `Q`, and
every `ρ ∈ 𝒟`: `KL(ρ‖ρ*) < ∞` and
`ℱ̃(ρ) − ℱ̃(ρ*) = ½‖F_ρ − F_{ρ*}‖²_{L²(P_X)} + β KL(ρ‖ρ*)`. -/
@[blueprint "lem:quadratic-expansion-population"
  (statement := /-- Let $f$ be a regression function of $Q$ with $|f|\le C$, $|Y|\le\Ymax$ a.s.,
    $P_X$ the first marginal of $Q$, and $\rho^*$ the minimizer of $\calF$ on $\calD$ (for the
    target $f\in L^2(P_X)$). Then for every $\rho\in\calD$, $\KL(\rho\|\rho^*)<\infty$ and
    \[
      \tilde{\calF}(\rho)-\tilde{\calF}(\rho^*)=\tfrac12\|F_\rho-F_{\rho^*}\|^2_{L^2(P_X)}
        +\beta\,\KL(\rho\|\rho^*).
    \]
    (Lemma~\ref{lem:minimizer-strong-convexity} and
    Lemma~\ref{lem:risk-with-labels-decomposition}: $\tilde{\calF}-\calF$ is the constant
    $\tfrac12\E(Y-f(X))^2$.) -/)]
theorem tildeFreeEnergy_sub_eq {f : X → ℝ} (hf : IsRegressionFunction Q f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) {Ymax : ℝ} (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst)
    (hff' : (f' : X → ℝ) =ᵐ[Q.fst] f) {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
    (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ₀]
    (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ Q.fst f' lam β ν₀ ρ₀ ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ ρ₀ ≠ ⊤ ∧
      tildeFreeEnergy Φ Q lam β ν₀ ρ - tildeFreeEnergy Φ Q lam β ν₀ ρ₀ =
        1 / 2 * ‖realizationLp Φ Q.fst ρ - realizationLp Φ Q.fst ρ₀‖ ^ 2 +
          β * (klDiv ρ ρ₀).toReal := by
  obtain ⟨hK, h, -⟩ := freeEnergy_sub_eq Φ Q.fst f' ν₀ hlam hβ ρ₀ hρ₀ hmin ρ hρ
  refine ⟨hK, ?_⟩
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hfst₀ := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ₀ hρ₀).1
  /-- The population risk only sees the a.e. class of the target. -/
  have hPf : ∀ ρ : Measure (ℝ × Z),
      populationRisk Φ Q.fst (f' : X → ℝ) ρ = populationRisk Φ Q.fst f ρ := fun ρ => by
    unfold populationRisk
    congr 1
    exact integral_congr_ae (hff'.mono fun x hx => by simp only [hx])
  unfold freeEnergy at h
  rw [hPf, hPf] at h
  unfold tildeFreeEnergy
  rw [tildeRisk_eq_populationRisk_add Φ Q ⟨hf.1, hf.2⟩ hfC hY ρ hfst,
    tildeRisk_eq_populationRisk_add Φ Q ⟨hf.1, hf.2⟩ hfC hY ρ₀ hfst₀]
  linarith

end RiskWithLabels

section EmpiricalExpansion

variable (Φ : Feature X Z) {N : ℕ} [NeZero N] {lam β : ℝ} (ν₀ : Measure Z)
  [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)

include hlam hβ

/-- **`lem:quadratic-expansion`, the empirical expansion.** For the minimizer `ρ_N^*` of the
empirical free energy on the sample `(x, y)` and every `ρ ∈ 𝒟`: `KL(ρ‖ρ_N^*) < ∞` and
`ℱ_N(ρ) − ℱ_N(ρ_N^*) = ½‖F_ρ|_x − F_{ρ_N^*}|_x‖²_N + β KL(ρ‖ρ_N^*)`. -/
@[blueprint "lem:quadratic-expansion-empirical"
  (statement := /-- Let $\rho_N^*$ be the minimizer of $\calF_N$ on $\calD$ for the sample
    $(x_i,y_i)_{i=1}^N$. Then for every $\rho\in\calD$, $\KL(\rho\|\rho_N^*)<\infty$ and
    \[
      \calF_N(\rho)-\calF_N(\rho_N^*)=\tfrac12\|F_\rho|_x-F_{\rho_N^*}|_x\|^2_N
        +\beta\,\KL(\rho\|\rho_N^*).
    \]
    (Lemma~\ref{lem:minimizer-strong-convexity} for the empirical feature, through the
    dictionary of Lemma~\ref{lem:sample-dictionary-norm}.) -/)]
theorem empiricalFreeEnergy_sub_eq (x : Fin N → X) (y : Fin N → ℝ) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      empiricalFreeEnergy Φ x y lam β ν₀ ρ₀ ≤ empiricalFreeEnergy Φ x y lam β ν₀ ρ)
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ ρ₀ ≠ ⊤ ∧
      empiricalFreeEnergy Φ x y lam β ν₀ ρ - empiricalFreeEnergy Φ x y lam β ν₀ ρ₀ =
        1 / 2 * empNorm (fun i => realization Φ ρ (x i) - realization Φ ρ₀ (x i)) ^ 2 +
          β * (klDiv ρ ρ₀).toReal := by
  obtain ⟨hK, h, -⟩ := freeEnergy_sub_eq (Φ.sample x) (uniformFin N) (toLpFin y) ν₀ hlam hβ ρ₀
    hρ₀ (isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρ₀ hmin) ρ hρ
  refine ⟨hK, ?_⟩
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hfst₀ := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ₀ hρ₀).1
  rw [empiricalFreeEnergy_eq_freeEnergy_toLpFin, empiricalFreeEnergy_eq_freeEnergy_toLpFin, h,
    realizationLp_sample Φ x ρ hfst, realizationLp_sample Φ x ρ₀ hfst₀, ← toLpFin_sub,
    norm_toLpFin]
  rfl

/-- **`lem:quadratic-expansion`, the empirical expansion for a sample `ω`.** -/
@[blueprint "lem:quadratic-expansion-sample"
  (statement := /-- For a sample $\omega=(x_i,y_i)_{i=1}^N$ and the minimizer $\rho_N^*$ of
    $\calF_N$ on $\calD$, every $\rho\in\calD$ satisfies
    $\calF_N(\rho)-\calF_N(\rho_N^*)=\tfrac12\|F_\rho|_x-F_{\rho_N^*}|_x\|^2_N
    +\beta\,\KL(\rho\|\rho_N^*)$. -/)]
theorem sampleFreeEnergy_sub_eq (ω : Fin N → X × ℝ) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      sampleFreeEnergy Φ ω lam β ν₀ ρ₀ ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ ρ₀ ≠ ⊤ ∧
      sampleFreeEnergy Φ ω lam β ν₀ ρ - sampleFreeEnergy Φ ω lam β ν₀ ρ₀ =
        1 / 2 * empNorm (fun i => realization Φ ρ (ω i).1 - realization Φ ρ₀ (ω i).1) ^ 2 +
          β * (klDiv ρ ρ₀).toReal :=
  empiricalFreeEnergy_sub_eq Φ ν₀ hlam hβ (fun i => (ω i).1) (fun i => (ω i).2) ρ₀ hρ₀ hmin ρ hρ

end EmpiricalExpansion

end LeanTends2Ridgelet
