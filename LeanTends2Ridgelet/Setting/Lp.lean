import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.Basic.Operators

/-!
# The realization and the residual as elements of `L²(P)`

Section 2 (Notation) of the paper: for a feature map `Φ : Feature X Z` and a probability measure
`P` on the inputs, the realization `F_ρ` of a particle measure `ρ` with `a ∈ L¹(ρ)` is a bounded
measurable function (`measurable_realization`, `memLp_realization`), hence an element of
`L²(P)` (`realizationLp`), and for a target `f ∈ L²(P)` the residual is `r_ρ = F_ρ − f ∈ L²(P)`
(`residualLp`).  These are the objects in which the statements of `lem:minimizer` and of
`thm:m1` are formulated (`LeanTends2Ridgelet.Basic.Minimizer`,
`LeanTends2Ridgelet.Structure.GibbsMinimizer`).
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Measurability of the realization -/

section Measurability

variable (Φ : Feature X Z)

/-- The analysis map `S* r` of an a.e.-strongly measurable `r` is measurable (Fubini, after
replacing `r` by a strongly measurable representative). -/
theorem measurable_analysis (P : Measure X) [SFinite P] {r : X → ℝ}
    (hr : AEStronglyMeasurable r P) : Measurable (analysis Φ P r) := by
  have h : analysis Φ P r = analysis Φ P (hr.mk r) := by
    funext z
    exact integral_congr_ae (hr.ae_eq_mk.mono fun x hx => by simp [hx])
  rw [h]
  have hf : StronglyMeasurable fun p : Z × X => Φ p.1 p.2 * hr.mk r p.2 :=
    Φ.measurable.stronglyMeasurable.mul hr.stronglyMeasurable_mk.comp_snd
  exact hf.integral_prod_right'.measurable

/-- The realization `F_ρ` is measurable, for every s-finite `ρ` (Fubini). -/
theorem measurable_realization (ρ : Measure (ℝ × Z)) [SFinite ρ] :
    Measurable (realization Φ ρ) := by
  have hf : StronglyMeasurable fun p : X × (ℝ × Z) => p.2.1 * Φ p.2.2 p.1 := by
    have hΦ : Measurable fun p : X × (ℝ × Z) => Φ p.2.2 p.1 :=
      Φ.measurable.comp (measurable_snd.snd.prodMk measurable_fst)
    exact (measurable_snd.fst.mul hΦ).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

end Measurability

/-! ### The realization and the residual as elements of `L²(P)` -/

section Residual

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]

/-- For `a ∈ L¹(ρ)` the realization lies in `L²(P)`: it is measurable and bounded by
`∫ |a| dρ`. -/
theorem memLp_realization (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) : MemLp (realization Φ ρ) 2 P :=
  MemLp.of_bound (measurable_realization Φ ρ).aestronglyMeasurable (∫ θ, |θ.1| ∂ρ)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_realization_le Φ ρ hfst x)

open scoped Classical in
/-- The realization `F_ρ` as an element of `L²(P)` (and `0` if `F_ρ ∉ L²(P)`, which does not
happen for `a ∈ L¹(ρ)`, in particular for `ρ ∈ 𝒟`). -/
@[blueprint "def:realization-lp"
  (statement := /-- For $\rho\in\calP(\Theta)$ with $\int|a|\dd\rho<\infty$ (in particular for
    $\rho\in\calD$), the realization $F_\rho$ is a bounded measurable function, hence an element of
    $L^2(P_X)$. -/)]
noncomputable def realizationLp (ρ : Measure (ℝ × Z)) : Lp ℝ 2 P :=
  if h : MemLp (realization Φ ρ) 2 P then h.toLp (realization Φ ρ) else 0

omit [IsProbabilityMeasure P] in
/-- Unfolding `realizationLp` when `F_ρ ∈ L²(P)`. -/
theorem realizationLp_eq_toLp {ρ : Measure (ℝ × Z)} (h : MemLp (realization Φ ρ) 2 P) :
    realizationLp Φ P ρ = h.toLp (realization Φ ρ) := by
  unfold realizationLp
  rw [dif_pos h]

/-- The function underlying `realizationLp` is `P`-a.e. the realization. -/
theorem coeFn_realizationLp (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    (realizationLp Φ P ρ : X → ℝ) =ᵐ[P] realization Φ ρ := by
  rw [realizationLp_eq_toLp Φ P (memLp_realization Φ P ρ hfst)]
  exact MemLp.coeFn_toLp _

/-- The residual `r_ρ = F_ρ − f ∈ L²(P)`. -/
@[blueprint "def:residual-lp"
  (statement := /-- For $f\in L^2(P_X)$ and $\rho$ with $\int|a|\dd\rho<\infty$ the
    \emph{residual} is $r_\rho:=F_\rho-f\in L^2(P_X)$. -/)]
noncomputable def residualLp (f : Lp ℝ 2 P) (ρ : Measure (ℝ × Z)) : Lp ℝ 2 P :=
  realizationLp Φ P ρ - f

/-- The function underlying the residual is `P`-a.e. `F_ρ − f`. -/
theorem coeFn_residualLp (f : Lp ℝ 2 P) (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    (residualLp Φ P f ρ : X → ℝ) =ᵐ[P] fun x => realization Φ ρ x - f x := by
  unfold residualLp
  filter_upwards [Lp.coeFn_sub (realizationLp Φ P ρ) f, coeFn_realizationLp Φ P ρ hfst]
    with x hx hF
  rw [hx, Pi.sub_apply, hF]

end Residual


section NegAnalysis

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] {lam : ℝ}

/-- `−(S* r)/λ ∈ L²(ν)` for every finite `ν`. -/
theorem memLp_neg_analysis_div (ν : Measure Z) [IsFiniteMeasure ν] (r : Lp ℝ 2 P) :
    MemLp (fun z => -analysis Φ P r z / lam) 2 ν :=
  ((memLp_analysis Φ P ν r).const_mul (-1 / lam)).ae_eq (ae_of_all _ fun z => by ring)

/-- The `L²(ν)` class of `−(S* r)/λ` is `−λ⁻¹ S_ν* r`. -/
theorem toLp_neg_analysis_div (ν : Measure Z) [IsProbabilityMeasure ν] (r : Lp ℝ 2 P) :
    (memLp_neg_analysis_div Φ P ν r).toLp (fun z => -analysis Φ P r z / lam) =
      -(1 / lam) • synthesisAdjoint Φ P ν r := by
  rw [synthesisAdjoint_eq_toLp, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end NegAnalysis

end LeanTends2Ridgelet
