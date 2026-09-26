import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature

/-!
# Synthesis operator, adjoint, kernel operator and regularized ridgelet transform

Section 2 (Notation) of the paper.  For a feature map `Φ`, a probability measure `P` on the
inputs and a base probability measure `ν` on the hidden parameters:

* the analysis map `S* r (z) = ⟪φ_z, r⟫_{L²(P)}` (`analysis`), a function of `z` that does
  not depend on `ν`;
* the synthesis operator `S_ν u (x) = ∫ u(z) φ_z(x) ν(dz)`, first as a function of `x`
  (`synthesisFun`) and then as a bounded operator `L²(ν) → L²(P)` of norm at most one
  (`synthesis`, with the bound `norm_synthesis_le`);
* its adjoint `S_ν*` (`synthesisAdjoint`, the Hilbert adjoint), the kernel operator
  `K_ν = S_ν S_ν*` (`kernelOp`) and the resolvent `(K_ν + λ)⁻¹` (`kernelResolvent`);
* the regularized ridgelet transform `R_{λ,ν} f = S*(K_ν + λ)⁻¹ f` (`regRidgelet`), defined
  pointwise in `z`.

The boundedness `‖S_ν u‖_{L²(P)} ≤ ‖u‖_{L²(ν)}` needed to build the operator is proved here:
`|S_ν u (x)| ≤ ∫ |u| dν ≤ ‖u‖_{L²(ν)}` pointwise (bound `|φ| ≤ 1`, Jensen), then integrate over
the probability measure `P`.  The identification of the adjoint with `analysis`, the
invertibility of `K_ν + λ` for `λ > 0` and the bounds of `lem:operators` are theorems of a
later phase.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The analysis map `(S* r)(z) = ⟪φ_z, r⟫_{L²(P)} = ∫ φ_z(x) r(x) P(dx)`: the paper's adjoint
of the synthesis operator, viewed as a function of `z` (it does not depend on the base measure
`ν`).  For non-integrable integrands the Bochner integral is `0`. -/
@[blueprint "def:analysis"
  (statement := /-- For $r\in L^2(P_X)$ the \emph{analysis map} is
    $(S^*r)(z):=\langle\varphi_z,r\rangle_{L^2(P_X)}=\int_{\calX}\varphi_z(x)r(x)\,P_X(\dd x)$,
    a function of $z\in Z$ that does not depend on the base measure $\nu$.
    By Lemma~\ref{lem:operators} it is the adjoint of $S_\nu$ for every $\nu$. -/)]
noncomputable def analysis (Φ : Feature X Z) (P : Measure X) (r : X → ℝ) : Z → ℝ :=
  fun z => ∫ x, Φ z x * r x ∂P

/-- The synthesis `(S_ν u)(x) = ∫ u(z) φ_z(x) ν(dz)` as a function of `x`. -/
@[blueprint "def:synthesis-fun"
  (statement := /-- For a base measure $\nu\in\calP(Z)$ and $u\colon Z\to\R$ the
    \emph{synthesis} of $u$ is the function
    $(S_\nu u)(x):=\int_Z u(z)\varphi_z(x)\,\nu(\dd z)$ on $\calX$. -/)]
noncomputable def synthesisFun (Φ : Feature X Z) (ν : Measure Z) (u : Z → ℝ) : X → ℝ :=
  fun x => ∫ z, u z * Φ z x ∂ν

section SynthesisBounds

variable (Φ : Feature X Z) {ν : Measure Z}

/-- The integrand of the synthesis is integrable when `u` is (the feature is bounded). -/
theorem integrable_mul_feature {u : Z → ℝ} (hu : Integrable u ν) (x : X) :
    Integrable (fun z => u z * Φ z x) ν :=
  hu.mul_bdd (c := 1) (Φ.measurable_swap x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => Φ.norm_apply_le_one z x)

/-- Synthesis only depends on the `ν`-a.e. class of `u`. -/
theorem synthesisFun_congr_ae {u v : Z → ℝ} (h : u =ᵐ[ν] v) :
    synthesisFun Φ ν u = synthesisFun Φ ν v := by
  funext x
  exact integral_congr_ae (h.mono fun z hz => by simp [hz])

/-- Synthesis is additive on integrable functions. -/
theorem synthesisFun_add {u v : Z → ℝ} (hu : Integrable u ν) (hv : Integrable v ν) :
    synthesisFun Φ ν (u + v) = synthesisFun Φ ν u + synthesisFun Φ ν v := by
  funext x
  simp only [synthesisFun, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_feature Φ hu x) (integrable_mul_feature Φ hv x)

/-- Synthesis is homogeneous. -/
theorem synthesisFun_smul (c : ℝ) (u : Z → ℝ) :
    synthesisFun Φ ν (c • u) = c • synthesisFun Φ ν u := by
  funext x
  simp only [synthesisFun, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- The pointwise bound `|S_ν u (x)| ≤ ∫ |u| dν`, from `|φ| ≤ 1`. -/
theorem abs_synthesisFun_le_integral {u : Z → ℝ} (hu : Integrable u ν) (x : X) :
    |synthesisFun Φ ν u x| ≤ ∫ z, |u z| ∂ν := by
  unfold synthesisFun
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hu.norm (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  calc ‖u z‖ * ‖Φ z x‖ ≤ ‖u z‖ * 1 := by gcongr; exact Φ.norm_apply_le_one z x
    _ = ‖u z‖ := mul_one _

/-- For a probability measure `ν`, `∫ |u| dν ≤ ‖u‖_{L²(ν)}` (Jensen / monotonicity of the
`Lᵖ` norms in `p`). -/
theorem integral_abs_le_norm [IsProbabilityMeasure ν] (u : Lp ℝ 2 ν) :
    ∫ z, |(u : Z → ℝ) z| ∂ν ≤ ‖u‖ := by
  have hmeas := (Lp.memLp u).aestronglyMeasurable
  have h1 : ∫ z, |(u : Z → ℝ) z| ∂ν = (eLpNorm (u : Z → ℝ) 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hmeas]
    simp [Real.norm_eq_abs]
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two hmeas)

/-- The pointwise bound `|S_ν u (x)| ≤ ‖u‖_{L²(ν)}` for `u ∈ L²(ν)`, `ν` a probability
measure. -/
theorem abs_synthesisFun_le [IsProbabilityMeasure ν] (u : Lp ℝ 2 ν) (x : X) :
    |synthesisFun Φ ν u x| ≤ ‖u‖ :=
  (abs_synthesisFun_le_integral Φ ((Lp.memLp u).integrable one_le_two) x).trans
    (integral_abs_le_norm u)

/-- The synthesis of an a.e.-strongly measurable `u` is a.e.-strongly measurable (Fubini). -/
theorem aestronglyMeasurable_synthesisFun [SFinite ν] (P : Measure X) {u : Z → ℝ}
    (hu : AEStronglyMeasurable u ν) : AEStronglyMeasurable (synthesisFun Φ ν u) P := by
  have h : synthesisFun Φ ν u =
      fun x => ∫ z, (fun p : X × Z => u p.2 * Φ p.2 p.1) (x, z) ∂ν := rfl
  rw [h]
  have hΦ : Measurable fun p : X × Z => Φ p.2 p.1 := Φ.measurable.comp measurable_swap
  have hf : AEStronglyMeasurable (fun p : X × Z => u p.2 * Φ p.2 p.1) (P.prod ν) :=
    hu.comp_snd.mul hΦ.aestronglyMeasurable
  exact hf.integral_prod_right'

variable (P : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- For `u ∈ L²(ν)`, the synthesis `S_ν u` lies in `L²(P)` (it is bounded by `‖u‖`). -/
theorem memLp_synthesisFun (u : Lp ℝ 2 ν) : MemLp (synthesisFun Φ ν u) 2 P :=
  MemLp.of_bound (aestronglyMeasurable_synthesisFun Φ P (Lp.memLp u).aestronglyMeasurable) ‖u‖
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_synthesisFun_le Φ u x)

/-- The bound `‖S_ν u‖_{L²(P)} ≤ ‖u‖_{L²(ν)}` (part (1) of `lem:operators`). -/
theorem norm_synthesisFun_le (u : Lp ℝ 2 ν) :
    ‖(memLp_synthesisFun Φ P u).toLp (synthesisFun Φ ν u)‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  calc eLpNorm (synthesisFun Φ ν u) 2 P
      ≤ P Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖u‖ :=
        eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_synthesisFun_le Φ u x)
    _ = ENNReal.ofReal ‖u‖ := by simp

/-- The synthesis operator as a linear map `L²(ν) → L²(P)`. -/
noncomputable def synthesisLinear (ν : Measure Z) [IsProbabilityMeasure ν] :
    Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 P where
  toFun u := (memLp_synthesisFun Φ P u).toLp (synthesisFun Φ ν u)
  map_add' u v := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine Filter.EventuallyEq.of_eq ?_
    rw [synthesisFun_congr_ae Φ (Lp.coeFn_add u v),
      synthesisFun_add Φ ((Lp.memLp u).integrable one_le_two)
        ((Lp.memLp v).integrable one_le_two)]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine Filter.EventuallyEq.of_eq ?_
    rw [synthesisFun_congr_ae Φ (Lp.coeFn_smul c u), synthesisFun_smul]

end SynthesisBounds

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

/-- The synthesis operator `S_ν : L²(ν) → L²(P)`, `(S_ν u)(x) = ∫ u(z) φ_z(x) ν(dz)`, as a
bounded linear operator; its norm is at most one (`norm_synthesis_le`). -/
@[blueprint "def:synthesis"
  (statement := /-- For $\nu\in\calP(Z)$ the \emph{synthesis operator} is
    $S_\nu\colon L^2(\nu)\to L^2(P_X)$, $(S_\nu u)(x):=\int_Z u(z)\varphi_z(x)\,\nu(\dd z)$.
    It is a well-defined bounded linear operator with $\|S_\nu\|\le1$, since
    $|(S_\nu u)(x)|\le\int|u|\dd\nu\le\|u\|_{L^2(\nu)}$ pointwise. -/)]
noncomputable def synthesis : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P :=
  (synthesisLinear Φ P ν).mkContinuous 1 fun u => by
    rw [one_mul]; exact norm_synthesisFun_le Φ P u

/-- Unfolding `synthesis`: the image of `u` is the `L²(P)` class of `synthesisFun Φ ν u`. -/
theorem synthesis_apply (u : Lp ℝ 2 ν) :
    synthesis Φ P ν u = (memLp_synthesisFun Φ P u).toLp (synthesisFun Φ ν u) := rfl

/-- The function underlying `synthesis Φ P ν u` is `P`-a.e. equal to `synthesisFun Φ ν u`. -/
theorem coeFn_synthesis (u : Lp ℝ 2 ν) :
    (synthesis Φ P ν u : X → ℝ) =ᵐ[P] synthesisFun Φ ν u :=
  MemLp.coeFn_toLp (memLp_synthesisFun Φ P u)

/-- The operator norm bound `‖S_ν‖ ≤ 1`. -/
theorem norm_synthesis_le : ‖synthesis Φ P ν‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Hilbert adjoint `S_ν* : L²(P) → L²(ν)` of the synthesis operator.  Its identification
with the analysis map, `S_ν* r = analysis Φ P r` in `L²(ν)`, is part (2) of `lem:operators`. -/
@[blueprint "def:synthesis-adjoint"
  (statement := /-- The adjoint $S_\nu^*\colon L^2(P_X)\to L^2(\nu)$ of the synthesis operator.
    By Lemma~\ref{lem:operators}, $(S_\nu^*r)(z)=\langle\varphi_z,r\rangle_{L^2(P_X)}=(S^*r)(z)$
    $\nu$-a.e. -/)]
noncomputable def synthesisAdjoint : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 ν :=
  ContinuousLinearMap.adjoint (synthesis Φ P ν)

/-- The kernel operator `K_ν = S_ν S_ν*` on `L²(P)`. -/
@[blueprint "def:kernel-operator"
  (statement := /-- The \emph{kernel operator} on $L^2(P_X)$ is $K_\nu:=S_\nu S_\nu^*$; its
    integral kernel is $k_\nu(x,x')=\int\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$. -/)]
noncomputable def kernelOp : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  synthesis Φ P ν ∘L synthesisAdjoint Φ P ν

/-- The resolvent `(K_ν + λ)⁻¹` on `L²(P)`, as `ContinuousLinearMap.inverse` of `K_ν + λ·id`.
Mathlib's `inverse` is `0` when the operator is not a continuous linear equivalence; for
`λ > 0` the operator `K_ν + λ` is invertible with `‖(K_ν + λ)⁻¹‖ ≤ 1/λ` (part (4) of
`lem:operators`, a later theorem), and then this is its actual inverse. -/
@[blueprint "def:kernel-resolvent"
  (statement := /-- For $\lambda>0$ the \emph{resolvent} $(K_\nu+\lambda)^{-1}$ is the inverse of
    the bounded operator $K_\nu+\lambda$ on $L^2(P_X)$; by Lemma~\ref{lem:operators} it exists
    and $\|(K_\nu+\lambda)^{-1}\|\le1/\lambda$. (In Lean it is defined as the inverse when
    $K_\nu+\lambda$ is invertible and as $0$ otherwise.) -/)]
noncomputable def kernelResolvent (lam : ℝ) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  ContinuousLinearMap.inverse (kernelOp Φ P ν + lam • ContinuousLinearMap.id ℝ (Lp ℝ 2 P))

/-- The regularized ridgelet transform `R_{λ,ν} f = S*(K_ν + λ)⁻¹ f`, as a function of `z`
(the analysis map applied to the `L²(P)` function `(K_ν + λ)⁻¹ f`), hence defined pointwise. -/
@[blueprint "def:regularized-ridgelet"
  (statement := /-- For $\lambda>0$, $\nu\in\calP(Z)$ and $f\in L^2(P_X)$ the
    \emph{regularized ridgelet transform} is
    $\Rlam{\nu}f:=S^*(K_\nu+\lambda)^{-1}f$, i.e.
    $(\Rlam\nu f)(z)=\langle\varphi_z,(K_\nu+\lambda)^{-1}f\rangle_{L^2(P_X)}$, a bounded
    continuous function of $z$ that lies in $L^2(\nu)$. -/)]
noncomputable def regRidgelet (lam : ℝ) (f : Lp ℝ 2 P) : Z → ℝ :=
  analysis Φ P ((kernelResolvent Φ P ν lam f : Lp ℝ 2 P) : X → ℝ)

end LeanTends2Ridgelet
