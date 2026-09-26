import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Operators

/-!
# Properties of the synthesis operator, its adjoint, the kernel operator and the resolvent

Parts (2)–(5) of `lem:operators` of the paper, for a feature map `Φ : Feature X Z`, a
probability measure `P` on the inputs and a base probability measure `ν` on the hidden
parameters:

* (2) the Hilbert adjoint `S_ν*` is the analysis map `S* r (z) = ⟪φ_z, r⟫_{L²(P)}`
  (`coeFn_synthesisAdjoint`), which is bounded by `‖r‖` (`abs_analysis_le`), lies in `L²(ν)`
  (`memLp_analysis`) and is Lipschitz in `z` when the feature is (`abs_analysis_sub_le`);
* (3) the kernel operator `K_ν = S_ν S_ν*` is positive and self-adjoint
  (`kernelOp_isPositive`, `kernelOp_isSelfAdjoint`), has norm at most one
  (`norm_kernelOp_le`) and is given by the kernel formula `coeFn_kernelOp`;
* (4) for `λ > 0`, `K_ν + λ` is invertible and `kernelResolvent` is its inverse
  (`kernelOp_add_smul_comp_kernelResolvent`, `kernelResolvent_comp_kernelOp_add_smul`) with
  `‖(K_ν + λ)⁻¹‖ ≤ 1/λ` (`norm_kernelResolvent_le`); the regularized ridgelet transform
  satisfies `‖R_{λ,ν} f‖_{L²(ν)} ≤ ‖f‖/(2√λ)` (`norm_toLp_regRidgelet_le`) and
  `|R_{λ,ν} f (z)| ≤ ‖f‖/λ` (`abs_regRidgelet_le`), the push-through identity
  (`push_through`) and it is the unique minimizer of the Tikhonov functional
  (`tikhonov_isMin`, `tikhonov_unique`);
* (5) the contractions `‖λ (K_ν + λ)⁻¹‖ ≤ 1` and `‖K_ν (K_ν + λ)⁻¹‖ ≤ 1`
  (`norm_smul_kernelResolvent_le`, `norm_kernelOp_comp_kernelResolvent_le`).

The sharp `L²` bound `‖f‖/(2√λ)` is proved without spectral theory: with `g = (K+λ)⁻¹ f`,
`‖S* g‖² = ⟪K g, g⟫` and `‖(K + λ) g‖² − 4λ⟪K g, g⟫ = ‖(K − λ) g‖² ≥ 0`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

section AnalysisBounds

variable (Φ : Feature X Z) (P : Measure X)

/-- The integrand of the analysis map is integrable when `r` is (the feature is bounded). -/
theorem integrable_feature_mul {r : X → ℝ} (hr : Integrable r P) (z : Z) :
    Integrable (fun x => Φ z x * r x) P :=
  hr.bdd_mul (c := 1) (Φ.measurable_curry z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => Φ.norm_apply_le_one z x)

/-- The pointwise bound `|S* r (z)| ≤ ∫ |r| dP`, from `|φ| ≤ 1`. -/
theorem abs_analysis_le_integral {r : X → ℝ} (hr : Integrable r P) (z : Z) :
    |analysis Φ P r z| ≤ ∫ x, |r x| ∂P := by
  unfold analysis
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hr.norm (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  calc ‖Φ z x‖ * ‖r x‖ ≤ 1 * ‖r x‖ := by gcongr; exact Φ.norm_apply_le_one z x
    _ = ‖r x‖ := one_mul _

/-- The analysis map of an a.e.-strongly measurable `r` is a.e.-strongly measurable with
respect to every s-finite measure `ν` on `Z` (Fubini). -/
theorem aestronglyMeasurable_analysis [SFinite P] (ν : Measure Z) [SFinite ν] {r : X → ℝ}
    (hr : AEStronglyMeasurable r P) : AEStronglyMeasurable (analysis Φ P r) ν := by
  have h : analysis Φ P r =
      fun z => ∫ x, (fun p : Z × X => Φ p.1 p.2 * r p.2) (z, x) ∂P := rfl
  rw [h]
  have hΦ : Measurable fun p : Z × X => Φ p.1 p.2 := Φ.measurable
  have hf : AEStronglyMeasurable (fun p : Z × X => Φ p.1 p.2 * r p.2) (ν.prod P) :=
    hΦ.aestronglyMeasurable.mul hr.comp_snd
  exact hf.integral_prod_right'

variable [IsProbabilityMeasure P]

/-- The bound `|S* r (z)| ≤ ‖r‖_{L²(P)}` of `lem:operators` (2), for all `z`: Cauchy–Schwarz
with `‖φ_z‖_{L²(P)} ≤ 1`. -/
@[blueprint "lem:operators-analysis-bound"
  (statement := /-- For $r\in L^2(P_X)$ and every $z\in Z$,
    $|S^*r(z)|\le\|\varphi_z\|_{L^2(P_X)}\|r\|_{L^2(P_X)}\le\|r\|_{L^2(P_X)}$. -/)]
theorem abs_analysis_le (r : Lp ℝ 2 P) (z : Z) : |analysis Φ P r z| ≤ ‖r‖ :=
  (abs_analysis_le_integral Φ P ((Lp.memLp r).integrable one_le_two) z).trans
    (integral_abs_le_norm r)

/-- The analysis map `S* r` of `r ∈ L²(P)` lies in `L²(ν)` for every probability measure
(indeed every finite measure) `ν` on `Z`: it is measurable and bounded by `‖r‖`. -/
@[blueprint "lem:operators-analysis-memLp"
  (statement := /-- For $r\in L^2(P_X)$ and every $\nu\in\calP(Z)$, $S^*r\in L^2(\nu)$: it is
    measurable (Fubini) and bounded by $\|r\|_{L^2(P_X)}$. -/)]
theorem memLp_analysis (ν : Measure Z) [IsFiniteMeasure ν] (r : Lp ℝ 2 P) :
    MemLp (analysis Φ P r) 2 ν :=
  MemLp.of_bound (aestronglyMeasurable_analysis Φ P ν (Lp.memLp r).aestronglyMeasurable) ‖r‖
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_analysis_le Φ P r z)

/-- The Lipschitz bound `|S* r (z) − S* r (z')| ≤ L ‖r‖ dist z z'` when the feature is
`L`-Lipschitz in the hidden parameter, uniformly in the input. -/
@[blueprint "lem:operators-analysis-lipschitz"
  (statement := /-- Let $Z$ be a metric space and assume
    $|\varphi_z(x)-\varphi_{z'}(x)|\le L\,d(z,z')$ for all $x,z,z'$. Then for $r\in L^2(P_X)$,
    $|S^*r(z)-S^*r(z')|\le L\,\|r\|_{L^2(P_X)}\,d(z,z')$; under (A1) and (A3) this is
    \eqref{eq:adjoint-bounds} with $L=\sqrt{R_X^2+1}$. -/)]
theorem abs_analysis_sub_le [PseudoMetricSpace Z] (L : ℝ)
    (hL : ∀ x z z', |Φ z x - Φ z' x| ≤ L * dist z z') (r : Lp ℝ 2 P) (z z' : Z) :
    |analysis Φ P r z - analysis Φ P r z'| ≤ L * ‖r‖ * dist z z' := by
  have hr : Integrable (r : X → ℝ) P := (Lp.memLp r).integrable one_le_two
  /-- Step 1: the difference is the integral of `(φ_z − φ_{z'}) r`. -/
  have h : analysis Φ P r z - analysis Φ P r z' = ∫ x, (Φ z x - Φ z' x) * r x ∂P := by
    unfold analysis
    rw [← integral_sub (integrable_feature_mul Φ P hr z) (integrable_feature_mul Φ P hr z')]
    congr 1; funext x; ring
  /-- Step 2: `L · dist z z' ≥ 0` (the input space is nonempty since `P` is a probability
  measure). -/
  have hLd : 0 ≤ L * dist z z' := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hL x z z')
  /-- Step 3: bound the integrand by `L · dist z z' · |r|` and use `‖r‖_{L¹} ≤ ‖r‖_{L²}`. -/
  rw [h, ← Real.norm_eq_abs]
  calc ‖∫ x, (Φ z x - Φ z' x) * r x ∂P‖ ≤ ∫ x, L * dist z z' * ‖r x‖ ∂P := by
        refine norm_integral_le_of_norm_le (hr.norm.const_mul _)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        gcongr
        rw [Real.norm_eq_abs]; exact hL x z z'
    _ = L * dist z z' * ∫ x, |r x| ∂P := integral_const_mul _ _
    _ ≤ L * dist z z' * ‖r‖ := by gcongr; exact integral_abs_le_norm r
    _ = L * ‖r‖ * dist z z' := by ring

/-- For a feature map Lipschitz in the hidden parameter (`Feature.LipschitzIn`), the analysis
maps `S* r` are Lipschitz with constant `L ‖r‖` for a common `L`. -/
theorem Feature.LipschitzIn.analysis_lipschitz [PseudoMetricSpace Z] (hΦ : Φ.LipschitzIn) :
    ∃ L : ℝ, ∀ (r : Lp ℝ 2 P) (z z' : Z),
      |analysis Φ P r z - analysis Φ P r z'| ≤ L * ‖r‖ * dist z z' := by
  obtain ⟨L, hL⟩ := hΦ
  exact ⟨L, fun r z z' => abs_analysis_sub_le Φ P L hL r z z'⟩

end AnalysisBounds

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

section Adjoint

/-- The duality `⟪S_ν u, r⟫_{L²(P)} = ⟪u, S* r⟫_{L²(ν)}` (Fubini). -/
theorem inner_synthesis_eq (u : Lp ℝ 2 ν) (r : Lp ℝ 2 P) :
    ⟪synthesis Φ P ν u, r⟫ = ⟪u, (memLp_analysis Φ P ν r).toLp (analysis Φ P r)⟫ := by
  have hu : Integrable (u : Z → ℝ) ν := (Lp.memLp u).integrable one_le_two
  have hr : Integrable (r : X → ℝ) P := (Lp.memLp r).integrable one_le_two
  /-- Step 1: the integrand `u(z) φ_z(x) r(x)` is integrable on `P ⊗ ν`, being bounded by
  `|r(x)| |u(z)|`. -/
  have hint : Integrable (fun p : X × Z => u p.2 * Φ p.2 p.1 * r p.1) (P.prod ν) := by
    refine (hr.norm.mul_prod hu.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hΦ : Measurable fun p : X × Z => Φ p.2 p.1 := Φ.measurable.comp measurable_swap
      exact ((Lp.memLp u).aestronglyMeasurable.comp_snd.mul hΦ.aestronglyMeasurable).mul
        (Lp.memLp r).aestronglyMeasurable.comp_fst
    · simp only [norm_mul]
      calc ‖u p.2‖ * ‖Φ p.2 p.1‖ * ‖r p.1‖ ≤ ‖u p.2‖ * 1 * ‖r p.1‖ := by
            gcongr; exact Φ.norm_apply_le_one _ _
        _ = ‖r p.1‖ * ‖u p.2‖ := by ring
  /-- Step 2: write both inner products as integrals and swap the order of integration. -/
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, ⟪(synthesis Φ P ν u : X → ℝ) x, (r : X → ℝ) x⟫ ∂P
      = ∫ x, (∫ z, u z * Φ z x ∂ν) * r x ∂P := by
        refine integral_congr_ae ((coeFn_synthesis Φ P ν u).mono fun x hx => ?_)
        simp [hx, synthesisFun, mul_comm]
    _ = ∫ x, ∫ z, u z * Φ z x * r x ∂ν ∂P := by
        congr 1; funext x; rw [← integral_mul_const]
    _ = ∫ z, ∫ x, u z * Φ z x * r x ∂P ∂ν := integral_integral_swap hint
    _ = ∫ z, u z * analysis Φ P r z ∂ν := by
        congr 1; funext z; unfold analysis; rw [← integral_const_mul]; congr 1; funext x; ring
    _ = ∫ z, ⟪(u : Z → ℝ) z,
          ((memLp_analysis Φ P ν r).toLp (analysis Φ P r) : Z → ℝ) z⟫ ∂ν := by
        have hz := MemLp.coeFn_toLp (memLp_analysis Φ P ν r)
        refine integral_congr_ae (hz.symm.mono fun z hz => ?_)
        simp [hz, mul_comm]

/-- The Hilbert adjoint of the synthesis operator is the `L²(ν)` class of the analysis map. -/
theorem synthesisAdjoint_eq_toLp (r : Lp ℝ 2 P) :
    synthesisAdjoint Φ P ν r = (memLp_analysis Φ P ν r).toLp (analysis Φ P r) := by
  refine ext_inner_left ℝ fun u => ?_
  rw [synthesisAdjoint, ContinuousLinearMap.adjoint_inner_right, inner_synthesis_eq]

/-- Part (2) of `lem:operators`: the adjoint `S_ν* r` is `ν`-a.e. equal to the analysis map
`S* r (z) = ⟪φ_z, r⟫_{L²(P)}`, which does not depend on `ν`. -/
@[blueprint "lem:operators-adjoint"
  (statement := /-- For every $\nu\in\calP(Z)$ and $r\in L^2(P_X)$ the adjoint of the synthesis
    operator is the analysis map: $(S_\nu^*r)(z)=\langle\varphi_z,r\rangle_{L^2(P_X)}=(S^*r)(z)$
    for $\nu$-a.e.\ $z$. In particular $S_\nu^*r$ does not depend on $\nu$ (as a function). -/)]
theorem coeFn_synthesisAdjoint (r : Lp ℝ 2 P) :
    (synthesisAdjoint Φ P ν r : Z → ℝ) =ᵐ[ν] analysis Φ P r := by
  rw [synthesisAdjoint_eq_toLp]
  exact MemLp.coeFn_toLp _

end Adjoint

section Kernel

/-- Part (3) of `lem:operators`: the kernel operator `K_ν = S_ν S_ν*` is a positive operator
(in particular self-adjoint, `kernelOp_isSelfAdjoint`). -/
@[blueprint "lem:operators-kernel-positive"
  (statement := /-- $K_\nu=S_\nu S_\nu^*$ is a self-adjoint positive semidefinite operator on
    $L^2(P_X)$: $\langle K_\nu r,r\rangle_{L^2(P_X)}=\|S_\nu^*r\|_{L^2(\nu)}^2\ge0$ for every
    $r$, and $\|K_\nu\|\le\|S_\nu\|\|S_\nu^*\|\le1$. -/)]
theorem kernelOp_isPositive : (kernelOp Φ P ν).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (synthesis Φ P ν)

/-- The kernel operator is self-adjoint. -/
theorem kernelOp_isSelfAdjoint : IsSelfAdjoint (kernelOp Φ P ν) :=
  (kernelOp_isPositive Φ P ν).isSelfAdjoint

/-- The quadratic form of the kernel operator: `⟪K_ν r, r⟫ = ‖S_ν* r‖²`. -/
theorem inner_kernelOp_eq_norm_sq (r : Lp ℝ 2 P) :
    ⟪kernelOp Φ P ν r, r⟫ = ‖synthesisAdjoint Φ P ν r‖ ^ 2 := by
  rw [kernelOp, ContinuousLinearMap.comp_apply, synthesisAdjoint,
    ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Positivity of the quadratic form, `0 ≤ ⟪K_ν r, r⟫`. -/
theorem inner_kernelOp_nonneg (r : Lp ℝ 2 P) : 0 ≤ ⟪kernelOp Φ P ν r, r⟫ :=
  (kernelOp_isPositive Φ P ν).inner_nonneg_left r

/-- The adjoint has operator norm at most one, like the synthesis operator. -/
theorem norm_synthesisAdjoint_le : ‖synthesisAdjoint Φ P ν‖ ≤ 1 := by
  rw [synthesisAdjoint, LinearIsometryEquiv.norm_map]
  exact norm_synthesis_le Φ P ν

/-- The operator norm bound `‖K_ν‖ ≤ 1`. -/
theorem norm_kernelOp_le : ‖kernelOp Φ P ν‖ ≤ 1 :=
  calc ‖kernelOp Φ P ν‖ ≤ ‖synthesis Φ P ν‖ * ‖synthesisAdjoint Φ P ν‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_synthesis_le Φ P ν) (norm_synthesisAdjoint_le Φ P ν)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The kernel formula: `K_ν r (x) = ∫ φ_z(x) (S* r)(z) ν(dz)` for `P`-a.e. `x`. -/
@[blueprint "lem:operators-kernel-formula"
  (statement := /-- For $r\in L^2(P_X)$, $P_X$-a.e.\ in $x$,
    $(K_\nu r)(x)=\int_Z\varphi_z(x)\,(S^*r)(z)\,\nu(\dd z)
    =\int_Z\varphi_z(x)\langle\varphi_z,r\rangle_{L^2(P_X)}\,\nu(\dd z)$,
    i.e.\ $K_\nu$ is the integral operator with kernel
    $k_\nu(x,x')=\int\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$. -/)]
theorem coeFn_kernelOp (r : Lp ℝ 2 P) :
    (kernelOp Φ P ν r : X → ℝ) =ᵐ[P] fun x => ∫ z, Φ z x * analysis Φ P r z ∂ν := by
  rw [kernelOp, ContinuousLinearMap.comp_apply]
  refine (coeFn_synthesis Φ P ν _).trans (Filter.EventuallyEq.of_eq ?_)
  rw [synthesisFun_congr_ae Φ (coeFn_synthesisAdjoint Φ P ν r)]
  funext x
  simp only [synthesisFun]
  congr 1
  funext z
  ring

end Kernel

section Resolvent

variable (lam : ℝ)

/-- Unfolding `(K_ν + λ) r = K_ν r + λ r`. -/
theorem kernelOp_add_smul_apply (r : Lp ℝ 2 P) :
    (kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) r =
      kernelOp Φ P ν r + lam • r := rfl

/-- `⟪(K_ν + λ) r, r⟫ = ⟪K_ν r, r⟫ + λ ‖r‖²`. -/
theorem inner_kernelOp_add_smul (r : Lp ℝ 2 P) :
    ⟪(kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) r, r⟫ =
      ⟪kernelOp Φ P ν r, r⟫ + lam * ‖r‖ ^ 2 := by
  rw [kernelOp_add_smul_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Coercivity: `λ ‖r‖² ≤ ⟪(K_ν + λ) r, r⟫`. -/
theorem coercive_kernelOp_add_smul (r : Lp ℝ 2 P) :
    lam * ‖r‖ ^ 2 ≤ ⟪(kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) r, r⟫ := by
  rw [inner_kernelOp_add_smul]
  linarith [inner_kernelOp_nonneg Φ P ν r]

/-- `K_ν + λ` is bounded below: `λ ‖r‖ ≤ ‖(K_ν + λ) r‖` (Cauchy–Schwarz and coercivity). -/
theorem mul_norm_le_norm_kernelOp_add_smul (r : Lp ℝ 2 P) :
    lam * ‖r‖ ≤ ‖(kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) r‖ := by
  rcases (norm_nonneg r).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have h := (coercive_kernelOp_add_smul Φ P ν lam r).trans (real_inner_le_norm _ _)
    rw [pow_two, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h h0

/-- For `λ > 0` the operator `K_ν + λ` is a continuous linear equivalence of `L²(P)`
(injective and bounded below, hence with closed range; the orthogonal complement of the range
is trivial by coercivity). -/
theorem exists_equiv_kernelOp_add_smul (hlam : 0 < lam) :
    ∃ e : Lp ℝ 2 P ≃L[ℝ] Lp ℝ 2 P, (e : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) =
      kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P) := by
  set T := kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P) with hT
  have hbound : ∀ r, ‖r‖ ≤ ((⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ : NNReal) : ℝ) * ‖T r‖ := by
    intro r
    have h := mul_norm_le_norm_kernelOp_add_smul Φ P ν lam r
    change ‖r‖ ≤ lam⁻¹ * ‖T r‖
    rw [← div_eq_inv_mul, le_div_iff₀ hlam, mul_comm]
    exact h
  have hinj : LinearMap.ker (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro r hr
    have h := hbound r
    have hr' : T r = 0 := hr
    rw [hr', norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hclosed : IsClosed (LinearMap.range (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P) : Set (Lp ℝ 2 P)) := by
    rw [LinearMap.coe_range]
    exact (T.antilipschitz_of_bound hbound).isClosed_range T.uniformContinuous
  have hsurj : LinearMap.range (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P) = ⊤ := by
    haveI : CompleteSpace (LinearMap.range (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P)) :=
      hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have h := hv (T v) (LinearMap.mem_range_self (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P) v)
    have hc := coercive_kernelOp_add_smul Φ P ν lam v
    rw [h] at hc
    have hv2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hv2 (sq_nonneg _)))
  exact ⟨ContinuousLinearEquiv.ofBijective T hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective T hinj hsurj⟩

/-- For `λ > 0`, `kernelResolvent` is the inverse of the equivalence `K_ν + λ`. -/
theorem kernelResolvent_eq_symm (hlam : 0 < lam) :
    ∃ e : Lp ℝ 2 P ≃L[ℝ] Lp ℝ 2 P, (e : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) =
      kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P) ∧
      kernelResolvent Φ P ν lam = e.symm := by
  obtain ⟨e, he⟩ := exists_equiv_kernelOp_add_smul Φ P ν lam hlam
  exact ⟨e, he, by rw [kernelResolvent, ← he, ContinuousLinearMap.inverse_equiv]⟩

/-- Part (4) of `lem:operators`: for `λ > 0`, `(K_ν + λ) ∘ (K_ν + λ)⁻¹ = id`. -/
@[blueprint "lem:operators-resolvent"
  (statement := /-- For $\lambda>0$ the operator $K_\nu+\lambda$ is a bijection of $L^2(P_X)$
    with bounded inverse: $(K_\nu+\lambda)(K_\nu+\lambda)^{-1}=\mathrm{id}$ and
    $(K_\nu+\lambda)^{-1}(K_\nu+\lambda)=\mathrm{id}$, where $(K_\nu+\lambda)^{-1}$ is
    `kernelResolvent`. (Proof: $K_\nu\ge0$ gives $\langle(K_\nu+\lambda)r,r\rangle
    \ge\lambda\|r\|^2$, so $K_\nu+\lambda$ is injective with closed range whose orthogonal
    complement is trivial.) -/)]
theorem kernelOp_add_smul_comp_kernelResolvent (hlam : 0 < lam) :
    (kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) ∘L kernelResolvent Φ P ν lam =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 P) := by
  obtain ⟨e, he, hR⟩ := kernelResolvent_eq_symm Φ P ν lam hlam
  rw [hR, ← he, ContinuousLinearEquiv.coe_comp_coe_symm]

/-- For `λ > 0`, `(K_ν + λ)⁻¹ ∘ (K_ν + λ) = id`. -/
theorem kernelResolvent_comp_kernelOp_add_smul (hlam : 0 < lam) :
    kernelResolvent Φ P ν lam ∘L (kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 P) := by
  obtain ⟨e, he, hR⟩ := kernelResolvent_eq_symm Φ P ν lam hlam
  rw [hR, ← he, ContinuousLinearEquiv.coe_symm_comp_coe]

/-- Pointwise form: `(K_ν + λ) ((K_ν + λ)⁻¹ f) = f`. -/
theorem kernelOp_add_smul_kernelResolvent (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    (kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) (kernelResolvent Φ P ν lam f) =
      f := by
  have h := ContinuousLinearMap.ext_iff.mp (kernelOp_add_smul_comp_kernelResolvent Φ P ν lam hlam) f
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h

/-- Pointwise form: `(K_ν + λ)⁻¹ ((K_ν + λ) f) = f`. -/
theorem kernelResolvent_kernelOp_add_smul (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    kernelResolvent Φ P ν lam ((kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) f) =
      f := by
  have h := ContinuousLinearMap.ext_iff.mp (kernelResolvent_comp_kernelOp_add_smul Φ P ν lam hlam) f
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h

/-- The defining identity of `g = (K_ν + λ)⁻¹ f`: `K_ν g + λ g = f`. -/
theorem kernelOp_kernelResolvent_add_smul (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    kernelOp Φ P ν (kernelResolvent Φ P ν lam f) + lam • kernelResolvent Φ P ν lam f = f := by
  rw [← kernelOp_add_smul_apply]
  exact kernelOp_add_smul_kernelResolvent Φ P ν lam hlam f

/-- The pointwise bound `‖(K_ν + λ)⁻¹ f‖ ≤ ‖f‖/λ`. -/
theorem norm_kernelResolvent_apply_le (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    ‖kernelResolvent Φ P ν lam f‖ ≤ ‖f‖ / lam := by
  rw [le_div_iff₀ hlam, mul_comm]
  have h := mul_norm_le_norm_kernelOp_add_smul Φ P ν lam (kernelResolvent Φ P ν lam f)
  rwa [kernelOp_add_smul_kernelResolvent Φ P ν lam hlam] at h

/-- The operator norm bound `‖(K_ν + λ)⁻¹‖ ≤ 1/λ` of `lem:operators` (4). -/
@[blueprint "lem:operators-resolvent-norm"
  (statement := /-- For $\lambda>0$, $\|(K_\nu+\lambda)^{-1}\|\le1/\lambda$: for
    $g=(K_\nu+\lambda)^{-1}f$, $\lambda\|g\|^2\le\langle(K_\nu+\lambda)g,g\rangle
    =\langle f,g\rangle\le\|f\|\|g\|$. -/)]
theorem norm_kernelResolvent_le (hlam : 0 < lam) : ‖kernelResolvent Φ P ν lam‖ ≤ 1 / lam :=
  ContinuousLinearMap.opNorm_le_bound _ (div_pos one_pos hlam).le fun f => by
    rw [one_div, inv_mul_eq_div]
    exact norm_kernelResolvent_apply_le Φ P ν lam hlam f

/-- `‖(K_ν + λ) g‖² = ‖K_ν g‖² + 2λ⟪K_ν g, g⟫ + λ²‖g‖²`. -/
theorem norm_kernelOp_add_smul_sq (g : Lp ℝ 2 P) :
    ‖kernelOp Φ P ν g + lam • g‖ ^ 2 =
      ‖kernelOp Φ P ν g‖ ^ 2 + 2 * lam * ⟪kernelOp Φ P ν g, g⟫ + lam ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- `‖(K_ν − λ) g‖² = ‖K_ν g‖² − 2λ⟪K_ν g, g⟫ + λ²‖g‖²`. -/
theorem norm_kernelOp_sub_smul_sq (g : Lp ℝ 2 P) :
    ‖kernelOp Φ P ν g - lam • g‖ ^ 2 =
      ‖kernelOp Φ P ν g‖ ^ 2 - 2 * lam * ⟪kernelOp Φ P ν g, g⟫ + lam ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- `‖λ g‖ ≤ ‖(K_ν + λ) g‖` for `λ ≥ 0` (positivity of `K_ν`). -/
theorem norm_smul_le_norm_kernelOp_add_smul (hlam : 0 ≤ lam) (g : Lp ℝ 2 P) :
    ‖lam • g‖ ≤ ‖kernelOp Φ P ν g + lam • g‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_kernelOp_add_smul_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖kernelOp Φ P ν g‖, mul_nonneg hlam (inner_kernelOp_nonneg Φ P ν g)]

/-- `‖K_ν g‖ ≤ ‖(K_ν + λ) g‖` for `λ ≥ 0` (positivity of `K_ν`). -/
theorem norm_kernelOp_le_norm_kernelOp_add_smul (hlam : 0 ≤ lam) (g : Lp ℝ 2 P) :
    ‖kernelOp Φ P ν g‖ ≤ ‖kernelOp Φ P ν g + lam • g‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_kernelOp_add_smul_sq]
  nlinarith [sq_nonneg ‖g‖, sq_nonneg lam, mul_nonneg hlam (inner_kernelOp_nonneg Φ P ν g),
    mul_nonneg (sq_nonneg lam) (sq_nonneg ‖g‖)]

/-- Part (5) of `lem:operators`: `‖λ (K_ν + λ)⁻¹‖ ≤ 1` (and `‖K_ν (K_ν + λ)⁻¹‖ ≤ 1`,
`norm_kernelOp_comp_kernelResolvent_le`). -/
@[blueprint "lem:operators-contractions"
  (statement := /-- For $\lambda>0$, $\|\lambda(K_\nu+\lambda)^{-1}\|\le1$ and
    $\|K_\nu(K_\nu+\lambda)^{-1}\|\le1$. (Proof without spectral calculus: for
    $g=(K_\nu+\lambda)^{-1}f$, $\|f\|^2=\|(K_\nu+\lambda)g\|^2
    =\|K_\nu g\|^2+2\lambda\langle K_\nu g,g\rangle+\lambda^2\|g\|^2$ dominates both
    $\lambda^2\|g\|^2$ and $\|K_\nu g\|^2$ since $\langle K_\nu g,g\rangle\ge0$.) -/)]
theorem norm_smul_kernelResolvent_le (hlam : 0 < lam) :
    ‖lam • kernelResolvent Φ P ν lam‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, smul_apply]
    have h := norm_smul_le_norm_kernelOp_add_smul Φ P ν lam hlam.le (kernelResolvent Φ P ν lam f)
    rwa [kernelOp_kernelResolvent_add_smul Φ P ν lam hlam] at h

/-- Part (5) of `lem:operators`: `‖K_ν (K_ν + λ)⁻¹‖ ≤ 1`. -/
theorem norm_kernelOp_comp_kernelResolvent_le (hlam : 0 < lam) :
    ‖kernelOp Φ P ν ∘L kernelResolvent Φ P ν lam‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, ContinuousLinearMap.comp_apply]
    have h := norm_kernelOp_le_norm_kernelOp_add_smul Φ P ν lam hlam.le
      (kernelResolvent Φ P ν lam f)
    rwa [kernelOp_kernelResolvent_add_smul Φ P ν lam hlam] at h

end Resolvent

section Ridgelet

variable (lam : ℝ)

/-- `4λ⟪K_ν g, g⟫ ≤ ‖(K_ν + λ) g‖²`, since the difference is `‖(K_ν − λ) g‖² ≥ 0`. -/
theorem four_mul_inner_kernelOp_le (g : Lp ℝ 2 P) :
    4 * lam * ⟪kernelOp Φ P ν g, g⟫ ≤ ‖kernelOp Φ P ν g + lam • g‖ ^ 2 := by
  have h1 := norm_kernelOp_add_smul_sq Φ P ν lam g
  have h2 := norm_kernelOp_sub_smul_sq Φ P ν lam g
  nlinarith [sq_nonneg ‖kernelOp Φ P ν g - lam • g‖]

/-- The `L²(ν)` bound `‖S_ν* (K_ν + λ)⁻¹ f‖ ≤ ‖f‖/(2√λ)`, from `‖S_ν* g‖² = ⟪K_ν g, g⟫` and
`4λ⟪K_ν g, g⟫ ≤ ‖(K_ν + λ) g‖² = ‖f‖²`. -/
theorem norm_synthesisAdjoint_kernelResolvent_le (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    ‖synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)‖ ≤ ‖f‖ / (2 * Real.sqrt lam) := by
  have hf := kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f
  set g := kernelResolvent Φ P ν lam f with hg
  have hsq : ‖synthesisAdjoint Φ P ν g‖ ^ 2 ≤ (‖f‖ / (2 * Real.sqrt lam)) ^ 2 := by
    rw [← inner_kernelOp_eq_norm_sq, div_pow, mul_pow, Real.sq_sqrt hlam.le,
      le_div_iff₀ (by positivity)]
    have h := four_mul_inner_kernelOp_le Φ P ν lam g
    rw [hf] at h
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- The regularized ridgelet transform lies in `L²(ν)`. -/
theorem memLp_regRidgelet (f : Lp ℝ 2 P) : MemLp (regRidgelet Φ P ν lam f) 2 ν :=
  memLp_analysis Φ P ν _

/-- The `L²(ν)` class of `R_{λ,ν} f` is `S_ν* (K_ν + λ)⁻¹ f`. -/
theorem toLp_regRidgelet_eq (f : Lp ℝ 2 P) :
    (memLp_regRidgelet Φ P ν lam f).toLp (regRidgelet Φ P ν lam f) =
      synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f) :=
  (synthesisAdjoint_eq_toLp Φ P ν _).symm

/-- The `L²(ν)` bound of \eqref{eq:ridgelet-bounds}: `‖R_{λ,ν} f‖_{L²(ν)} ≤ ‖f‖/(2√λ)`. -/
@[blueprint "lem:operators-ridgelet-l2-bound"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$,
    $\|\Rlam\nu f\|_{L^2(\nu)}\le\|f\|_{L^2(P_X)}/(2\sqrt\lambda)$. (Proof without the spectral
    measure: with $g=(K_\nu+\lambda)^{-1}f$, $\|S_\nu^*g\|^2=\langle K_\nu g,g\rangle$ and
    $\|f\|^2-4\lambda\langle K_\nu g,g\rangle=\|(K_\nu-\lambda)g\|^2\ge0$.) -/)]
theorem norm_toLp_regRidgelet_le (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    ‖(memLp_regRidgelet Φ P ν lam f).toLp (regRidgelet Φ P ν lam f)‖ ≤
      ‖f‖ / (2 * Real.sqrt lam) := by
  rw [toLp_regRidgelet_eq]
  exact norm_synthesisAdjoint_kernelResolvent_le Φ P ν lam hlam f

/-- The sup bound of \eqref{eq:ridgelet-bounds}: `|R_{λ,ν} f (z)| ≤ ‖f‖/λ` for every `z`. -/
@[blueprint "lem:operators-ridgelet-sup-bound"
  (statement := /-- For $\lambda>0$, $f\in L^2(P_X)$ and every $z\in Z$,
    $|\Rlam\nu f(z)|\le\|(K_\nu+\lambda)^{-1}f\|_{L^2(P_X)}\le\|f\|_{L^2(P_X)}/\lambda$. -/)]
theorem abs_regRidgelet_le (hlam : 0 < lam) (f : Lp ℝ 2 P) (z : Z) :
    |regRidgelet Φ P ν lam f z| ≤ ‖f‖ / lam :=
  (abs_analysis_le Φ P (kernelResolvent Φ P ν lam f) z).trans
    (norm_kernelResolvent_apply_le Φ P ν lam hlam f)

/-- The push-through identity `(S_ν* S_ν + λ) S_ν* (K_ν + λ)⁻¹ f = S_ν* f`, i.e.
`R_{λ,ν} f = (S_ν* S_ν + λ)⁻¹ S_ν* f`. -/
@[blueprint "lem:operators-push-through"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$, $u=S_\nu^*(K_\nu+\lambda)^{-1}f$
    solves $(S_\nu^*S_\nu+\lambda)u=S_\nu^*f$; i.e.\ the push-through identity
    $S_\nu^*(K_\nu+\lambda)^{-1}f=(S_\nu^*S_\nu+\lambda)^{-1}S_\nu^*f$ holds. -/)]
theorem push_through (hlam : 0 < lam) (f : Lp ℝ 2 P) :
    (synthesisAdjoint Φ P ν ∘L synthesis Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 ν))
      (synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)) = synthesisAdjoint Φ P ν f := by
  have h := kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f
  rw [kernelOp, ContinuousLinearMap.comp_apply] at h
  rw [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, ← map_smul, ← map_add, h]

/-- The Tikhonov identity: with `u₀ = S_ν* (K_ν + λ)⁻¹ f` and
`J(u) = ½‖S_ν u − f‖² + (λ/2)‖u‖²`, one has `J(u) = J(u₀) + ½‖S_ν(u − u₀)‖² + (λ/2)‖u − u₀‖²`
(the cross terms vanish by the normal equation `push_through`). -/
theorem tikhonov_eq (hlam : 0 < lam) (f : Lp ℝ 2 P) (u : Lp ℝ 2 ν) :
    1 / 2 * ‖synthesis Φ P ν u - f‖ ^ 2 + lam / 2 * ‖u‖ ^ 2 =
      (1 / 2 * ‖synthesis Φ P ν (synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)) - f‖ ^ 2
        + lam / 2 * ‖synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)‖ ^ 2)
      + (1 / 2 * ‖synthesis Φ P ν (u - synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f))‖ ^ 2
        + lam / 2 * ‖u - synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)‖ ^ 2) := by
  have hnorm : ContinuousLinearMap.adjoint (synthesis Φ P ν)
        (synthesis Φ P ν (synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)))
      + lam • synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f) =
      ContinuousLinearMap.adjoint (synthesis Φ P ν) f := by
    have h := push_through Φ P ν lam hlam f
    rwa [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply] at h
  set u₀ := synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f) with hu₀
  obtain ⟨d, rfl⟩ : ∃ d, u = d + u₀ := ⟨u - u₀, (sub_add_cancel u u₀).symm⟩
  have hcross : ⟪synthesis Φ P ν d, synthesis Φ P ν u₀ - f⟫ + lam * ⟪d, u₀⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← real_inner_smul_right, ← inner_add_right,
      map_sub]
    have h0 : ContinuousLinearMap.adjoint (synthesis Φ P ν) (synthesis Φ P ν u₀)
        - ContinuousLinearMap.adjoint (synthesis Φ P ν) f + lam • u₀ = 0 := by
      rw [← hnorm]; abel
    rw [h0, inner_zero_right]
  have h1 : synthesis Φ P ν (d + u₀) - f = synthesis Φ P ν d + (synthesis Φ P ν u₀ - f) := by
    rw [map_add]; abel
  rw [h1, add_sub_cancel_right, norm_add_sq_real, norm_add_sq_real d u₀]
  linear_combination hcross

/-- `lem:operators`, Tikhonov: `R_{λ,ν} f` (as `S_ν* (K_ν + λ)⁻¹ f ∈ L²(ν)`) minimizes the
Tikhonov functional `u ↦ ½‖S_ν u − f‖² + (λ/2)‖u‖²`. -/
@[blueprint "lem:operators-tikhonov"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$, $u_0=S_\nu^*(K_\nu+\lambda)^{-1}f$ is
    the unique minimizer over $L^2(\nu)$ of the Tikhonov functional
    $J(u)=\frac12\|S_\nu u-f\|_{L^2(P_X)}^2+\frac\lambda2\|u\|_{L^2(\nu)}^2$: $J(u_0)\le J(u)$
    for all $u$, with equality only for $u=u_0$. (Proof: by the normal equation,
    $J(u)-J(u_0)=\frac12\|S_\nu(u-u_0)\|^2+\frac\lambda2\|u-u_0\|^2$.) -/)]
theorem tikhonov_isMin (hlam : 0 < lam) (f : Lp ℝ 2 P) (u : Lp ℝ 2 ν) :
    1 / 2 * ‖synthesis Φ P ν (synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)) - f‖ ^ 2
        + lam / 2 * ‖synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)‖ ^ 2 ≤
      1 / 2 * ‖synthesis Φ P ν u - f‖ ^ 2 + lam / 2 * ‖u‖ ^ 2 := by
  rw [tikhonov_eq Φ P ν lam hlam f u]
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _)))

/-- Uniqueness of the Tikhonov minimizer: any `u` with `J(u) ≤ J(u₀)` equals
`u₀ = S_ν* (K_ν + λ)⁻¹ f`. -/
theorem tikhonov_unique (hlam : 0 < lam) (f : Lp ℝ 2 P) (u : Lp ℝ 2 ν)
    (hu : 1 / 2 * ‖synthesis Φ P ν u - f‖ ^ 2 + lam / 2 * ‖u‖ ^ 2 ≤
      1 / 2 * ‖synthesis Φ P ν (synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)) - f‖ ^ 2
        + lam / 2 * ‖synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)‖ ^ 2) :
    u = synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f) := by
  rw [tikhonov_eq Φ P ν lam hlam f u] at hu
  have h : lam / 2 * ‖u - synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f)‖ ^ 2 ≤
      lam / 2 * 0 := by
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (sq_nonneg ‖synthesis Φ P ν (u - synthesisAdjoint Φ P ν (kernelResolvent Φ P ν lam f))‖)
    linarith
  have h2 := le_of_mul_le_mul_left h (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
    (le_antisymm h2 (sq_nonneg _))))

end Ridgelet

end LeanTends2Ridgelet
