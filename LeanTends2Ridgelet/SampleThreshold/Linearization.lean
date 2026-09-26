import Mathlib
import Architect
import LeanTends2Ridgelet.SampleThreshold.EmpiricalGibbs
import LeanTends2Ridgelet.SampleThreshold.UniformDeviation
import LeanTends2Ridgelet.SampleThreshold.Main
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# Improved rate via linearization (Section 5, `subsec:improved-rate`)

The difference `h = F_{ρ_N^*} − F_{ρ^*}` of the realizations of the empirical and the population
minimizers is *linear* in the difference `Πρ_N^* − Πρ^*` of the coefficient measures, so that the
empirical process `P_N − P` acts on the fixed classes `{φ_z e}` and `{φ_z φ_{z'}}`, while the
dependence on `ρ_N^*` is pushed into the total variation `D_ς = |Πρ_N^* − Πρ^*|(Z)`.  This gives a
self-bounding inequality and the rate `N^{-1}` for the relative entropy (`thm:m3-double-prime`).
The probabilistic part (the probability of the event `Ω_δ`, the `√N` forms of `η'_N`, `η''_N`
and `thm:m3-double-prime-rate`) is in `SampleThreshold/LinearizationRate.lean`.

* `lem:symmetric-identity`: `½‖h‖_N² + ½‖h‖² + β𝒦_N = −(P_N − P)[ℓ_{F_{ρ_N^*}} − ℓ_{F_{ρ^*}}]`,
  deterministically, from the two quadratic expansions of `lem:quadratic-expansion`;
* `lem:linearization`: `h(x) = ∫ φ_z(x) dΠς(z)`, `|(P_N − P)[he]| ≤ D_ς G_N` and
  `|(P_N − P)[h²]| ≤ D_ς² H_N`;
* `lem:coefficient-tv`: `D_ς ≤ (1/λ)[‖h‖_N + G_N] + M_* √𝒦_N`;
* `thm:m3-double-prime`, `cor:m3-convergence-prime`: on the event `Ω_δ = {G_N ≤ η'} ∩ {H_N ≤ η''}`
  and for `c_1² η'' ≤ 1/8`, the bounds `‖h‖_N + √(β𝒦_N) ≤ 9 c_1 η'`, `𝒦_N ≤ 81 c_1² η'²/β`,
  `sup_z |m_N − m^*| ≤ 10 c_1 η'/λ`, `sup_x |h| ≤ 10 c_1² η'`.

The signed measure `Πς = Πρ_N^* − Πρ^*` is handled through a common density: with
`μ = ν_N^* + ν^*` and the Radon–Nikodym derivatives `w_N = dν_N^*/dμ`, `w^* = dν^*/dμ`,
`Πς = (w_N m_N − w^* m^*) μ` and `D_ς = ∫ |w_N m_N − w^* m^*| dμ` (`mixDensity`), so that all
integrals against `Πς` are ordinary integrals.  The general lemmas (total variation of a
`withDensityᵥ`, data processing for the total variation distance, Pinsker in both directions)
are in `ToMathlib/Pinsker.lean`; the common-density representation (`mixDensity`) below is
Mathlib material too.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-! ### Mathlib material: two finite measures with a common density -/

section MixDensity

variable {α : Type*} [MeasurableSpace α] (ν₁ ν₂ : Measure α) [IsFiniteMeasure ν₁]
  [IsFiniteMeasure ν₂]

omit [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] in
theorem absolutelyContinuous_add_left : ν₁ ≪ ν₁ + ν₂ :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)

omit [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] in
theorem absolutelyContinuous_add_right : ν₂ ≪ ν₁ + ν₂ :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)

variable {ν₁ ν₂}

omit [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] in
theorem measurable_mixDensity {m₁ m₂ : α → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) :
    Measurable (mixDensity ν₁ ν₂ m₁ m₂) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul hm₁).sub
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul hm₂)

theorem integrable_mixDensity {m₁ m₂ : α → ℝ} (hm₁ : Integrable m₁ ν₁) (hm₂ : Integrable m₂ ν₂) :
    Integrable (mixDensity ν₁ ν₂ m₁ m₂) (ν₁ + ν₂) :=
  ((integrable_toReal_rnDeriv_mul_iff (absolutelyContinuous_add_left ν₁ ν₂)).mpr hm₁).sub
    ((integrable_toReal_rnDeriv_mul_iff (absolutelyContinuous_add_right ν₁ ν₂)).mpr hm₂)

/-- `m₁ ν₁ − m₂ ν₂ = ψ (ν₁ + ν₂)` as signed measures. -/
@[blueprint "lem:mix-density-signed-measure"
  (statement := /-- For $m_i\in L^1(\nu_i)$, $m_1\nu_1-m_2\nu_2=\psi\,(\nu_1+\nu_2)$ with
    $\psi$ the mixed density. -/)]
theorem withDensityᵥ_sub_eq_mixDensity {m₁ m₂ : α → ℝ} (hm₁ : Integrable m₁ ν₁)
    (hm₂ : Integrable m₂ ν₂) :
    ν₁.withDensityᵥ m₁ - ν₂.withDensityᵥ m₂ = (ν₁ + ν₂).withDensityᵥ (mixDensity ν₁ ν₂ m₁ m₂) := by
  have h₁ := (integrable_toReal_rnDeriv_mul_iff (absolutelyContinuous_add_left ν₁ ν₂)).mpr
    hm₁
  have h₂ := (integrable_toReal_rnDeriv_mul_iff
    (absolutelyContinuous_add_right ν₁ ν₂)).mpr hm₂
  unfold mixDensity
  rw [withDensityᵥ_sub' h₁ h₂]
  congr 1
  · refine VectorMeasure.ext fun A hA => ?_
    rw [withDensityᵥ_apply hm₁ hA, withDensityᵥ_apply h₁ hA,
      setIntegral_toReal_rnDeriv_mul (absolutelyContinuous_add_left ν₁ ν₂) hA]
  · refine VectorMeasure.ext fun A hA => ?_
    rw [withDensityᵥ_apply hm₂ hA, withDensityᵥ_apply h₂ hA,
      setIntegral_toReal_rnDeriv_mul (absolutelyContinuous_add_right ν₁ ν₂) hA]

/-- Integrals against `m₁ ν₁ − m₂ ν₂` are integrals of `g ψ` against `ν₁ + ν₂`. -/
@[blueprint "lem:mix-density-integral"
  (statement := /-- For $g m_i\in L^1(\nu_i)$,
    $\int m_1g\dd\nu_1-\int m_2g\dd\nu_2=\int\psi g\dd(\nu_1+\nu_2)$. -/)]
theorem integral_sub_integral_eq_mixDensity {m₁ m₂ g : α → ℝ}
    (h₁ : Integrable (fun x => m₁ x * g x) ν₁) (h₂ : Integrable (fun x => m₂ x * g x) ν₂) :
    ∫ x, m₁ x * g x ∂ν₁ - ∫ x, m₂ x * g x ∂ν₂ =
      ∫ x, mixDensity ν₁ ν₂ m₁ m₂ x * g x ∂(ν₁ + ν₂) := by
  rw [← integral_toReal_rnDeriv_mul (absolutelyContinuous_add_left ν₁ ν₂) (f := fun x =>
      m₁ x * g x),
    ← integral_toReal_rnDeriv_mul (absolutelyContinuous_add_right ν₁ ν₂) (f := fun x =>
      m₂ x * g x),
    ← integral_sub ((integrable_toReal_rnDeriv_mul_iff
      (absolutelyContinuous_add_left ν₁ ν₂)).mpr h₁)
      ((integrable_toReal_rnDeriv_mul_iff (absolutelyContinuous_add_right ν₁ ν₂)).mpr h₂)]
  congr 1
  funext x
  simp only [mixDensity]
  ring

/-- The total variation of `m₁ ν₁ − m₂ ν₂` is `∫ |ψ| d(ν₁ + ν₂)`. -/
@[blueprint "lem:mix-density-total-variation"
  (statement := /-- For bounded measurable $m_1,m_2$,
    $|m_1\nu_1-m_2\nu_2|(\alpha)=\int|\psi|\dd(\nu_1+\nu_2)$. -/)]
theorem totalVariation_withDensityᵥ_sub_eq {m₁ m₂ : α → ℝ} (hm₁ : Measurable m₁)
    (hm₂ : Measurable m₂) (hi₁ : Integrable m₁ ν₁) (hi₂ : Integrable m₂ ν₂) :
    (SignedMeasure.totalVariation (ν₁.withDensityᵥ m₁ - ν₂.withDensityᵥ m₂)).real Set.univ =
      ∫ x, |mixDensity ν₁ ν₂ m₁ m₂ x| ∂(ν₁ + ν₂) := by
  rw [withDensityᵥ_sub_eq_mixDensity hi₁ hi₂,
    totalVariation_withDensityᵥ_real_univ (measurable_mixDensity hm₁ hm₂)
      (integrable_mixDensity hi₁ hi₂)]

/-- The bound `∫ |ψ| ≤ ∫ |m₁ − m₂| dν₁ + M · 2‖ν₁ − ν₂‖_TV` on the mixed density, for
`|m₂| ≤ M`. -/
@[blueprint "lem:mix-density-bound"
  (statement := /-- For bounded measurable $m_1,m_2$ with $|m_2|\le M$,
    $\int|\psi|\dd(\nu_1+\nu_2)\le\int|m_1-m_2|\dd\nu_1+2M\|\nu_1-\nu_2\|_\TV$, from
    $|w_1m_1-w_2m_2|\le w_1|m_1-m_2|+|w_1-w_2||m_2|$. -/)]
theorem integral_abs_mixDensity_le {m₁ m₂ : α → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    {M₁ M : ℝ} (hM₁ : ∀ x, |m₁ x| ≤ M₁) (hM0 : 0 ≤ M) (hM : ∀ x, |m₂ x| ≤ M) :
    ∫ x, |mixDensity ν₁ ν₂ m₁ m₂ x| ∂(ν₁ + ν₂) ≤
      ∫ x, |m₁ x - m₂ x| ∂ν₁ + M * (2 * tvDist ν₁ ν₂) := by
  set μ := ν₁ + ν₂ with hμ
  set w₁ : α → ℝ := fun x => (ν₁.rnDeriv μ x).toReal with hw₁
  set w₂ : α → ℝ := fun x => (ν₂.rnDeriv μ x).toReal with hw₂
  have hac₁ : ν₁ ≪ μ := absolutelyContinuous_add_left ν₁ ν₂
  have hw₁i : Integrable w₁ μ := Measure.integrable_toReal_rnDeriv
  have hw₂i : Integrable w₂ μ := Measure.integrable_toReal_rnDeriv
  have hsub : Integrable (fun x => w₁ x - w₂ x) μ := hw₁i.sub hw₂i
  have hi₁ : Integrable m₁ ν₁ := Integrable.of_bound hm₁.aestronglyMeasurable M₁
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM₁ x)
  have hi₂ : Integrable m₂ ν₁ := Integrable.of_bound hm₂.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hd : Integrable (fun x => w₁ x * |m₁ x - m₂ x|) μ :=
    (integrable_toReal_rnDeriv_mul_iff hac₁).mpr (hi₁.sub hi₂).abs
  have hsum : Integrable (fun x => w₁ x * |m₁ x - m₂ x| + M * |w₁ x - w₂ x|) μ :=
    hd.add (hsub.abs.const_mul M)
  /-- Step 1: the pointwise bound `|w₁ m₁ − w₂ m₂| ≤ w₁ |m₁ − m₂| + M |w₁ − w₂|`. -/
  have hpt : ∀ x, |mixDensity ν₁ ν₂ m₁ m₂ x| ≤ w₁ x * |m₁ x - m₂ x| + M * |w₁ x - w₂ x| := by
    intro x
    have hw₁0 : 0 ≤ w₁ x := ENNReal.toReal_nonneg
    have heq : mixDensity ν₁ ν₂ m₁ m₂ x = w₁ x * (m₁ x - m₂ x) + (w₁ x - w₂ x) * m₂ x := by
      simp only [mixDensity, hw₁, hw₂]; ring
    rw [heq]
    calc |w₁ x * (m₁ x - m₂ x) + (w₁ x - w₂ x) * m₂ x|
        ≤ |w₁ x * (m₁ x - m₂ x)| + |(w₁ x - w₂ x) * m₂ x| := abs_add_le _ _
      _ = w₁ x * |m₁ x - m₂ x| + |w₁ x - w₂ x| * |m₂ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw₁0]
      _ ≤ w₁ x * |m₁ x - m₂ x| + |w₁ x - w₂ x| * M := by gcongr; exact hM x
      _ = w₁ x * |m₁ x - m₂ x| + M * |w₁ x - w₂ x| := by ring
  /-- Step 2: integrate, using `∫ w₁ g dμ = ∫ g dν₁` and `lem:rn-deriv-sub-tv`. -/
  calc ∫ x, |mixDensity ν₁ ν₂ m₁ m₂ x| ∂μ
      ≤ ∫ x, (w₁ x * |m₁ x - m₂ x| + M * |w₁ x - w₂ x|) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hsum (ae_of_all _ hpt)
    _ = ∫ x, |m₁ x - m₂ x| ∂ν₁ + M * ∫ x, |w₁ x - w₂ x| ∂μ := by
        rw [integral_add hd (hsub.abs.const_mul M), integral_const_mul,
          integral_toReal_rnDeriv_mul hac₁]
    _ ≤ ∫ x, |m₁ x - m₂ x| ∂ν₁ + M * (2 * tvDist ν₁ ν₂) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (integral_abs_toReal_rnDeriv_sub_le (ν₁ := ν₁) (ν₂ := ν₂)) hM0)

end MixDensity

/-! ### Elementary facts on the empirical mean and the empirical norm -/

section Elementary

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

omit [MeasurableSpace X] in
theorem sampleMean_sub {N : ℕ} (ω : Fin N → X × ℝ) (g g' : X × ℝ → ℝ) :
    sampleMean ω (fun p => g p - g' p) = sampleMean ω g - sampleMean ω g' := by
  simp only [sampleMean, Finset.sum_sub_distrib, mul_sub]

omit [MeasurableSpace X] in
theorem sampleMean_add {N : ℕ} (ω : Fin N → X × ℝ) (g g' : X × ℝ → ℝ) :
    sampleMean ω (fun p => g p + g' p) = sampleMean ω g + sampleMean ω g' := by
  simp only [sampleMean, Finset.sum_add_distrib, mul_add]

omit [MeasurableSpace X] in
theorem sampleMean_const_mul {N : ℕ} (ω : Fin N → X × ℝ) (c : ℝ) (g : X × ℝ → ℝ) :
    sampleMean ω (fun p => c * g p) = c * sampleMean ω g := by
  simp only [sampleMean, ← Finset.mul_sum]
  ring

/-- The empirical analysis map is bounded by the mean of `|r|`. -/
theorem abs_empAnalysis_le (Φ : Feature X Z) {N : ℕ} (x : Fin N → X) (r : Fin N → ℝ) (z : Z) :
    |empAnalysis Φ x r z| ≤ (1 / N) * ∑ i, |r i| := by
  unfold empAnalysis
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Φ.abs_apply_le_one _ _)

/-- `|S_N^* h|(z) ≤ ‖h‖_N` (Cauchy–Schwarz and `|φ_z| ≤ 1`). -/
theorem abs_empAnalysis_le_empNorm (Φ : Feature X Z) {N : ℕ} [NeZero N] (x : Fin N → X)
    (r : Fin N → ℝ) (z : Z) : |empAnalysis Φ x r z| ≤ empNorm r := by
  rw [empAnalysis_eq_empInner]
  refine (abs_empInner_le _ _).trans ?_
  calc empNorm (fun j => Φ z (x j)) * empNorm r ≤ 1 * empNorm r := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact empNorm_le_of_abs_le fun j => Φ.abs_apply_le_one z (x j)
    _ = empNorm r := one_mul _

/-- The synthesis of a function bounded by `C` against a probability measure is bounded by
`C`. -/
theorem abs_synthesisFun_le_of_bound (Φ : Feature X Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {u : Z → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ z, |u z| ≤ C) (x : X) :
    |synthesisFun Φ ν u x| ≤ C := by
  haveI := nonempty_of_isProbabilityMeasure ν
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary Z))
  have hui : Integrable u ν := Integrable.of_bound hu.aestronglyMeasurable C
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)
  refine (abs_synthesisFun_le_integral Φ hui x).trans ?_
  calc ∫ z, |u z| ∂ν ≤ ∫ _z, C ∂ν := integral_mono hui.abs (integrable_const C) hC
    _ = C := by simp

end Elementary

/-! ### The structure of the two minimizers: `m_N`, `m*`, realizations and coefficient
measures -/

section Structure

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)

section Population

variable (f' : Lp ℝ 2 Q.fst) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)

omit [IsProbabilityMeasure ρs] in
theorem measurable_popCoeff : Measurable (popCoeff Φ Q f' lam ρs) :=
  (measurable_analysis Φ Q.fst (Lp.memLp _).aestronglyMeasurable).neg.div_const lam

include hlam hβ hρs hmins

/-- `|m*| ≤ M_* = Ymax/λ` everywhere, for `‖f‖ ≤ Ymax` (`thm:m1`(d)). -/
@[blueprint "lem:pop-coeff-bound"
  (statement := /-- If $\|f\|_{L^2(P_X)}\le\Ymax$ then $\sup_z|m^*(z)|\le M_*=\Ymax/\lambda$. -/)]
theorem abs_popCoeff_le {Ymax : ℝ} (hf' : ‖f'‖ ≤ Ymax) (z : Z) :
    |popCoeff Φ Q f' lam ρs z| ≤ Ymax / lam :=
  ((bounds_of_isMinimizer Φ Q.fst f' ν₀ hlam hβ ρs hρs hmins).2.2.1 z).trans
    (div_le_div_of_nonneg_right hf' hlam.le)

/-- `F_{ρ*} = S_{ν*} m*` pointwise (`thm:m1`(c)). -/
@[blueprint "lem:pop-realization-synthesis"
  (statement := /-- $F_{\rho^*}(x)=\int_Zm^*(z)\varphi_z(x)\,\nu^*(\dd z)$ for every $x$. -/)]
theorem realization_eq_synthesisFun_popCoeff :
    realization Φ ρs = synthesisFun Φ (hiddenMarginal ρs) (popCoeff Φ Q f' lam ρs) :=
  realization_gibbs_linear ν₀ Φ hlam hβ
    (measurable_analysis Φ Q.fst (Lp.memLp _).aestronglyMeasurable) ρs
    (eq_gibbs_of_isMinimizer Φ Q.fst f' ν₀ hlam hβ ρs hρs hmins)
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1

/-- `Πρ* = m* ν*` (`thm:m1`(b)). -/
theorem coeffMeasure_eq_popCoeff :
    coeffMeasure ρs = (hiddenMarginal ρs).withDensityᵥ (popCoeff Φ Q f' lam ρs) :=
  coeffMeasure_eq_of_isMinimizer Φ Q.fst f' ν₀ hlam hβ ρs hρs hmins

/-- `|F_{ρ*}| ≤ M_*` everywhere. -/
theorem abs_realization_pop_le {Ymax : ℝ} (hf' : ‖f'‖ ≤ Ymax) (x : X) :
    |realization Φ ρs x| ≤ Ymax / lam := by
  rw [realization_eq_synthesisFun_popCoeff Φ Q ν₀ hlam hβ f' ρs hρs hmins]
  exact abs_synthesisFun_le_of_bound Φ _ (measurable_popCoeff Φ Q f' ρs)
    (abs_popCoeff_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf') x

/-- `|e| ≤ E_* = M_* + Ymax`, `Q`-almost everywhere. -/
@[blueprint "lem:lin-residual-bound"
  (statement := /-- If $|Y|\le\Ymax$ a.s.\ and $\|f\|\le\Ymax$, then $|e|\le E_*=M_*+\Ymax$
    a.s. -/)]
theorem abs_linResidual_le {Ymax : ℝ} (hf' : ‖f'‖ ≤ Ymax) (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) :
    ∀ᵐ p ∂Q, |linResidual Φ ρs p| ≤ Ymax / lam + Ymax := by
  filter_upwards [hY] with p hp
  exact (abs_sub _ _).trans
    (add_le_add (abs_realization_pop_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf' p.1) hp)

end Population

section Empirical

variable {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] [NeZero N] in
theorem measurable_empCoeff : Measurable (empCoeff Φ ω lam ρN) :=
  (measurable_empAnalysis Φ _ _).neg.div_const lam

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] [NeZero N] in
include hlam in
/-- `m_N` is bounded (by the mean absolute residual over `λ`). -/
theorem abs_empCoeff_le (z : Z) :
    |empCoeff Φ ω lam ρN z| ≤
      (1 / N) * (∑ i, |empResidual Φ (fun i => (ω i).1) (fun i => (ω i).2) ρN i|) / lam := by
  unfold empCoeff
  rw [abs_div, abs_neg, abs_of_pos hlam]
  exact div_le_div_of_nonneg_right (abs_empAnalysis_le Φ _ _ z) hlam.le

include hlam hβ hρN hminN

omit [IsProbabilityMeasure Q] in
/-- `|m_N| ≤ Ymax/λ` everywhere for a sample with `|y_i| ≤ Ymax` (`lem:empirical-gibbs`(b)). -/
@[blueprint "lem:emp-coeff-bound"
  (statement := /-- If $|y_i|\le\Ymax$ for all $i$ then $\sup_z|m_N(z)|\le\Ymax/\lambda$. -/)]
theorem abs_empCoeff_le_of_le {Ymax : ℝ} (hy : ∀ i, |(ω i).2| ≤ Ymax) (z : Z) :
    |empCoeff Φ ω lam ρN z| ≤ Ymax / lam := by
  unfold empCoeff
  rw [abs_div, abs_neg, abs_of_pos hlam]
  exact div_le_div_of_nonneg_right
    ((bounds_of_isEmpMinimizer Φ (fun i => (ω i).1) (fun i => (ω i).2) ν₀ hlam hβ ρN hρN hminN
      hy).2.2.1 z) hlam.le

omit [IsProbabilityMeasure Q] in
/-- `F_{ρ_N^*} = S_{ν_N^*} m_N` pointwise (`lem:empirical-gibbs`(a)). -/
@[blueprint "lem:emp-realization-synthesis"
  (statement := /-- $F_{\rho_N^*}(x)=\int_Zm_N(z)\varphi_z(x)\,\nu_N^*(\dd z)$ for every
    $x$. -/)]
theorem realization_eq_synthesisFun_empCoeff :
    realization Φ ρN = synthesisFun Φ (hiddenMarginal ρN) (empCoeff Φ ω lam ρN) :=
  realization_gibbs_linear ν₀ Φ hlam hβ (measurable_empAnalysis Φ _ _) ρN
    (eq_gibbs_of_isEmpMinimizer Φ (fun i => (ω i).1) (fun i => (ω i).2) ν₀ hlam hβ ρN hρN hminN)
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρN hρN).1

omit [IsProbabilityMeasure Q] in
/-- `Πρ_N^* = m_N ν_N^*` (`lem:empirical-gibbs`(a) through the dictionary). -/
@[blueprint "lem:emp-coefficient-measure"
  (statement := /-- $\Pi\rho_N^*=m_N\,\nu_N^*$. -/)]
theorem coeffMeasure_eq_empCoeff :
    coeffMeasure ρN = (hiddenMarginal ρN).withDensityᵥ (empCoeff Φ ω lam ρN) := by
  have h := coeffMeasure_eq_of_isMinimizer (Φ.sample fun i => (ω i).1) (uniformFin N)
    (toLpFin fun i => (ω i).2) ν₀ hlam hβ ρN hρN
    (isMinimizer_sample_of_isEmpMinimizer Φ _ _ ν₀ ρN hminN)
  rwa [analysis_residualLp_sample Φ _ _ ρN (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρN hρN).1]
    at h

end Empirical

/-! #### The common density `ψ` and the linearization of `h` -/

section Density

variable (f' : Lp ℝ 2 Q.fst) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
  {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs] [IsProbabilityMeasure ρN] [NeZero N] in
theorem measurable_linDensity : Measurable (linDensity Φ Q f' lam ω ρN ρs) :=
  measurable_mixDensity (measurable_empCoeff Φ ω ρN) (measurable_popCoeff Φ Q f' ρs)

omit [IsProbabilityMeasure ν₀] [NeZero N] in
include hlam in
theorem integrable_linDensity : Integrable (linDensity Φ Q f' lam ω ρN ρs) (linMeasure ρN ρs) :=
  integrable_mixDensity
    (Integrable.of_bound (measurable_empCoeff Φ ω ρN).aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_empCoeff_le Φ hlam ω ρN z))
    (Integrable.of_bound (measurable_popCoeff Φ Q f' ρs).aestronglyMeasurable
      (‖residualLp Φ Q.fst f' ρs‖ / lam) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, popCoeff, abs_div, abs_neg, abs_of_pos hlam]
        exact div_le_div_of_nonneg_right (abs_analysis_le Φ Q.fst _ z) hlam.le))

include hlam hβ hρs hmins hρN hminN

/-- **`lem:linearization` (1).** `h(x) = ∫ φ_z(x) dΠς(z)`, in the form
`h(x) = ∫ ψ(z) φ_z(x) μ(dz)` with `Πς = ψ μ`. -/
@[blueprint "lem:linearization-h"
  (statement := /-- $h(x)=\int_Z\varphi_z(x)\,\Pi\varsigma(\dd z)
    =\int_Z\psi(z)\varphi_z(x)\,\mu(\dd z)$ for every $x$, where
    $\Pi\varsigma=m_N\nu_N^*-m^*\nu^*=\psi\mu$. -/)]
theorem linDiff_eq_integral_linDensity (x : X) :
    linDiff Φ ρN ρs x = ∫ z, linDensity Φ Q f' lam ω ρN ρs z * Φ z x ∂linMeasure ρN ρs := by
  unfold linDiff
  rw [realization_eq_synthesisFun_empCoeff Φ ν₀ hlam hβ ω ρN hρN hminN,
    realization_eq_synthesisFun_popCoeff Φ Q ν₀ hlam hβ f' ρs hρs hmins]
  unfold synthesisFun linDensity linMeasure
  refine integral_sub_integral_eq_mixDensity ?_ ?_
  · exact integrable_mul_feature Φ (Integrable.of_bound
      (measurable_empCoeff Φ ω ρN).aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_empCoeff_le Φ hlam ω ρN z)) x
  · exact integrable_mul_feature Φ (Integrable.of_bound
      (measurable_popCoeff Φ Q f' ρs).aestronglyMeasurable (‖residualLp Φ Q.fst f' ρs‖ / lam)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, popCoeff, abs_div, abs_neg, abs_of_pos hlam]
        exact div_le_div_of_nonneg_right (abs_analysis_le Φ Q.fst _ z) hlam.le)) x

/-- `D_ς = ∫ |ψ| dμ`. -/
@[blueprint "lem:coefficient-tv-density"
  (statement := /-- $D_\varsigma=|\Pi\varsigma|(Z)=\int_Z|\psi|\dd\mu$. -/)]
theorem coeffTV_eq_integral_abs_linDensity :
    coeffTV ρN ρs = ∫ z, |linDensity Φ Q f' lam ω ρN ρs z| ∂linMeasure ρN ρs := by
  unfold coeffTV
  rw [coeffMeasure_eq_empCoeff Φ ν₀ hlam hβ ω ρN hρN hminN,
    coeffMeasure_eq_popCoeff Φ Q ν₀ hlam hβ f' ρs hρs hmins]
  unfold linDensity linMeasure
  refine totalVariation_withDensityᵥ_sub_eq (measurable_empCoeff Φ ω ρN)
    (measurable_popCoeff Φ Q f' ρs) ?_ ?_
  · exact Integrable.of_bound (measurable_empCoeff Φ ω ρN).aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_empCoeff_le Φ hlam ω ρN z)
  · exact Integrable.of_bound (measurable_popCoeff Φ Q f' ρs).aestronglyMeasurable
      (‖residualLp Φ Q.fst f' ρs‖ / lam) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, popCoeff, abs_div, abs_neg, abs_of_pos hlam]
        exact div_le_div_of_nonneg_right (abs_analysis_le Φ Q.fst _ z) hlam.le)

end Density

end Structure

/-! ### The empirical process on a synthesis:
`(P_N − P)[(∫ c_i Ψ_i dκ) e] = ∫ c_i (P_N − P)(Ψ_i e) dκ` -/

section EmpiricalProcess

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
variable (Ψ : Feature (X × ℝ) I) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]
  (κ : Measure I) [IsFiniteMeasure κ] {N : ℕ} (ω : Fin N → X × ℝ)

omit [IsProbabilityMeasure Q] [IsFiniteMeasure κ] in
/-- `i ↦ P_N(Ψ_i e)` is measurable. -/
theorem measurable_sampleMean_feature_mul (e : X × ℝ → ℝ) :
    Measurable fun i => sampleMean ω (fun p => Ψ i p * e p) := by
  unfold sampleMean
  exact (Finset.measurable_sum _ fun k _ => (Ψ.measurable_swap (ω k)).mul_const _).const_mul _

omit [IsProbabilityMeasure Q] [IsFiniteMeasure κ] in
/-- `|P_N(Ψ_i e)| ≤ (1/N) ∑ |e(ω_k)|`. -/
theorem abs_sampleMean_feature_mul_le (e : X × ℝ → ℝ) (i : I) :
    |sampleMean ω (fun p => Ψ i p * e p)| ≤ (N : ℝ)⁻¹ * ∑ k, |e (ω k)| := by
  unfold sampleMean
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Ψ.abs_apply_le_one _ _)

omit [IsProbabilityMeasure Q] [IsFiniteMeasure κ] in
/-- The family `|(P_N − P)(Ψ_i e)|` is bounded. -/
theorem bddAbove_empProcess_feature_mul {e : X × ℝ → ℝ} (he : Integrable e Q) :
    BddAbove (Set.range fun i => |empProcess Q ω (fun p => Ψ i p * e p)|) := by
  refine ⟨(N : ℝ)⁻¹ * ∑ k, |e (ω k)| + ∫ p, |e p| ∂Q, ?_⟩
  rintro _ ⟨i, rfl⟩
  unfold empProcess
  exact (abs_sub _ _).trans
    (add_le_add (abs_sampleMean_feature_mul_le Ψ ω e i) (abs_analysis_le_integral Ψ Q he i))

/-- **The empirical process of a synthesis.** For an integrable density `c` on `κ` and an
integrable `e`, `(P_N − P)[(∫ c_i Ψ_i dκ) e] = ∫ c_i (P_N − P)(Ψ_i e) κ(di)` (Fubini). -/
@[blueprint "lem:empirical-process-synthesis"
  (statement := /-- Let $\Psi=\{\Psi_i:i\in I\}$ be a class of measurable functions on
    $\calX\times\R$ bounded by one, $\kappa$ a finite measure on $I$, $c\in L^1(\kappa)$ and
    $e\in L^1(P)$. Then, with $H(p):=\int_Ic(i)\Psi_i(p)\,\kappa(\dd i)$,
    $(P_N-P)[He]=\int_Ic(i)\,(P_N-P)(\Psi_ie)\,\kappa(\dd i)$ (Fubini, since
    $\iint|c(i)\Psi_i(p)e(p)|\,\kappa(\dd i)P(\dd p)
    \le\|c\|_{L^1(\kappa)}\|e\|_{L^1(P)}<\infty$). -/)]
theorem empProcess_synthesis_mul {c : I → ℝ} (hcm : Measurable c) (hc : Integrable c κ)
    {e : X × ℝ → ℝ} (hem : Measurable e) (he : Integrable e Q) :
    empProcess Q ω (fun p => (∫ i, c i * Ψ i p ∂κ) * e p) =
      ∫ i, c i * empProcess Q ω (fun p => Ψ i p * e p) ∂κ := by
  have hA : Measurable fun i => sampleMean ω (fun p => Ψ i p * e p) :=
    measurable_sampleMean_feature_mul Ψ ω e
  have hB : Measurable fun i => ∫ p, Ψ i p * e p ∂Q :=
    measurable_analysis Ψ Q hem.aestronglyMeasurable
  have hcA : Integrable (fun i => c i * sampleMean ω (fun p => Ψ i p * e p)) κ :=
    hc.mul_bdd hA.aestronglyMeasurable (ae_of_all _ fun i => by
      rw [Real.norm_eq_abs]; exact abs_sampleMean_feature_mul_le Ψ ω e i)
  have hcB : Integrable (fun i => c i * ∫ p, Ψ i p * e p ∂Q) κ :=
    hc.mul_bdd hB.aestronglyMeasurable (ae_of_all _ fun i => by
      rw [Real.norm_eq_abs]; exact abs_analysis_le_integral Ψ Q he i)
  /-- Step 1: the empirical mean, a finite sum. -/
  have h1 : sampleMean ω (fun p => (∫ i, c i * Ψ i p ∂κ) * e p) =
      ∫ i, c i * sampleMean ω (fun p => Ψ i p * e p) ∂κ := by
    unfold sampleMean
    have hk : ∀ k, Integrable (fun i => c i * Ψ i (ω k) * e (ω k)) κ := fun k =>
      (hc.mul_bdd (c := 1) (Ψ.measurable_swap (ω k)).aestronglyMeasurable
        (ae_of_all _ fun i => Ψ.norm_apply_le_one i (ω k))).mul_const _
    calc (N : ℝ)⁻¹ * ∑ k, (∫ i, c i * Ψ i (ω k) ∂κ) * e (ω k)
        = (N : ℝ)⁻¹ * ∑ k, ∫ i, c i * Ψ i (ω k) * e (ω k) ∂κ := by
          congr 1
          exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm
      _ = ∫ i, (N : ℝ)⁻¹ * ∑ k, c i * Ψ i (ω k) * e (ω k) ∂κ := by
          rw [← integral_finsetSum _ fun k _ => hk k, ← integral_const_mul]
      _ = ∫ i, c i * ((N : ℝ)⁻¹ * ∑ k, Ψ i (ω k) * e (ω k)) ∂κ := by
          congr 1
          funext i
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  /-- Step 2: the population mean, by Fubini. -/
  have h2 : ∫ p, (∫ i, c i * Ψ i p ∂κ) * e p ∂Q = ∫ i, c i * ∫ p, Ψ i p * e p ∂Q ∂κ := by
    have hF : Integrable (Function.uncurry fun p i => c i * Ψ i p * e p) (Q.prod κ) := by
      refine (he.norm.mul_prod hc.norm).mono' ?_ (ae_of_all _ fun q => ?_)
      · exact (((hcm.comp measurable_snd).mul
          (Ψ.measurable.comp (measurable_snd.prodMk measurable_fst))).mul
          (hem.comp measurable_fst)).aestronglyMeasurable
      · obtain ⟨p, i⟩ := q
        simp only [Function.uncurry_apply_pair, norm_mul]
        calc ‖c i‖ * ‖Ψ i p‖ * ‖e p‖ ≤ ‖c i‖ * 1 * ‖e p‖ := by
              gcongr; exact Ψ.norm_apply_le_one _ _
          _ = ‖e p‖ * ‖c i‖ := by ring
    calc ∫ p, (∫ i, c i * Ψ i p ∂κ) * e p ∂Q = ∫ p, ∫ i, c i * Ψ i p * e p ∂κ ∂Q := by
          congr 1; funext p; rw [← integral_mul_const]
      _ = ∫ i, ∫ p, c i * Ψ i p * e p ∂Q ∂κ := integral_integral_swap hF
      _ = ∫ i, c i * ∫ p, Ψ i p * e p ∂Q ∂κ := by
          congr 1; funext i; rw [← integral_const_mul]; congr 1; funext p; ring
  unfold empProcess
  rw [h1, h2, ← integral_sub hcA hcB]
  congr 1
  funext i
  ring

/-- **The bound of `lem:linearization`.** `|(P_N − P)[(∫ c_i Ψ_i dκ) e]| ≤ ‖c‖_{L¹(κ)} ·
sup_i |(P_N − P)(Ψ_i e)|`. -/
@[blueprint "lem:empirical-process-synthesis-bound"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:empirical-process-synthesis},
    $|(P_N-P)[He]|\le\|c\|_{L^1(\kappa)}\sup_{i\in I}|(P_N-P)(\Psi_ie)|$. -/)]
theorem abs_empProcess_synthesis_mul_le {c : I → ℝ} (hcm : Measurable c) (hc : Integrable c κ)
    {e : X × ℝ → ℝ} (hem : Measurable e) (he : Integrable e Q) :
    |empProcess Q ω (fun p => (∫ i, c i * Ψ i p ∂κ) * e p)| ≤
      (∫ i, |c i| ∂κ) * ⨆ i, |empProcess Q ω (fun p => Ψ i p * e p)| := by
  rw [empProcess_synthesis_mul Ψ Q κ ω hcm hc hem he]
  set S := ⨆ i, |empProcess Q ω (fun p => Ψ i p * e p)| with hS
  have hle : ∀ i, |empProcess Q ω (fun p => Ψ i p * e p)| ≤ S := fun i =>
    le_ciSup (bddAbove_empProcess_feature_mul Ψ Q ω he) i
  calc |∫ i, c i * empProcess Q ω (fun p => Ψ i p * e p) ∂κ|
      ≤ ∫ i, |c i * empProcess Q ω (fun p => Ψ i p * e p)| ∂κ := abs_integral_le_integral_abs
    _ ≤ ∫ i, |c i| * S ∂κ :=
        integral_mono_of_nonneg (ae_of_all _ fun i => abs_nonneg _) (hc.abs.mul_const S)
          (ae_of_all _ fun i => by
            beta_reduce
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _))
    _ = (∫ i, |c i| ∂κ) * S := integral_mul_const _ _

end EmpiricalProcess

/-! ### The two fixed classes as features on `X × ℝ` -/

section Lifts

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (Φ : Feature X Z)

variable (Q : Measure (X × ℝ)) {N : ℕ} (ω : Fin N → X × ℝ)

/-- `G_N = sup_z |(P_N − P)(φ_z e)|` in terms of the empirical process. -/
theorem residualDev_eq_iSup_empProcess (e : X × ℝ → ℝ) :
    residualDev Φ Q e ω = ⨆ z, |empProcess Q ω (fun p => Φ.fstLift z p * e p)| := rfl

/-- `H_N = sup_{z,z'} |(P_N − P)(φ_z φ_{z'})|` in terms of the empirical process. -/
theorem productDev_eq_iSup_empProcess :
    productDev Φ Q ω = ⨆ q, |empProcess Q ω (fun p => Φ.prodLift q p * (fun _ => (1 : ℝ)) p)| := by
  simp only [mul_one]
  rfl

end Lifts

/-! ### The symmetric identity and the linearization -/

section Deterministic

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  {f : X → ℝ} (hf : IsRegressionFunction Q f) {Ymax : ℝ} (hfC : ∀ x, |f x| ≤ Ymax)
  (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst) (hff' : (f' : X → ℝ) =ᵐ[Q.fst] f)
  (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
  {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] [NeZero N] in
include hY in
/-- The square loss is `Q`-integrable for `a ∈ L¹(ρ)` and bounded labels. -/
theorem integrable_sqLoss (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) : Integrable (sqLoss Φ ρ) Q := by
  have h := (integrable_sq_sub_of_bounded Q (measurable_realization Φ ρ)
    (abs_realization_le Φ ρ hfst) hY).const_mul (1 / 2)
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [sqLoss]
  ring

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] [NeZero N] in
include hY in
/-- The residual `e = F_{ρ*} − y` is `Q`-integrable. -/
theorem integrable_linResidual (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρs) :
    Integrable (linResidual Φ ρs) Q := by
  have h1 : Integrable (fun p : X × ℝ => realization Φ ρs p.1) Q :=
    Integrable.of_bound ((measurable_realization Φ ρs).comp measurable_fst).aestronglyMeasurable
      (∫ θ, |θ.1| ∂ρs) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact abs_realization_le Φ ρs hfst p.1)
  have h2 : Integrable (fun p : X × ℝ => p.2) Q :=
    Integrable.of_bound measurable_snd.aestronglyMeasurable Ymax (by
      filter_upwards [hY] with p hp; rwa [Real.norm_eq_abs])
  exact h1.sub h2

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs] [IsProbabilityMeasure ρN] [NeZero N] in
theorem measurable_linResidual [SFinite ρs] : Measurable (linResidual Φ ρs) :=
  ((measurable_realization Φ ρs).comp measurable_fst).sub measurable_snd

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs] [IsProbabilityMeasure ρN] [NeZero N] in
theorem measurable_linDiff [SFinite ρs] [SFinite ρN] : Measurable (linDiff Φ ρN ρs) :=
  (measurable_realization Φ ρN).sub (measurable_realization Φ ρs)

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs] [IsProbabilityMeasure ρN] [NeZero N] in
/-- `|h| ≤ ∫ |a| dρ_N^* + ∫ |a| dρ*`. -/
theorem abs_linDiff_le [SFinite ρs] [SFinite ρN] (hfsts : Integrable (fun θ : ℝ × Z => θ.1) ρs)
    (hfstN : Integrable (fun θ : ℝ × Z => θ.1) ρN) (x : X) :
    |linDiff Φ ρN ρs x| ≤ ∫ θ, |θ.1| ∂ρN + ∫ θ, |θ.1| ∂ρs :=
  (abs_sub _ _).trans
    (add_le_add (abs_realization_le Φ ρN hfstN x) (abs_realization_le Φ ρs hfsts x))

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs]
  [IsProbabilityMeasure ρN] [NeZero N] in
/-- `h g` is `Q`-integrable for integrable `g`. -/
theorem integrable_linDiff_mul [SFinite ρs] [SFinite ρN]
    (hfsts : Integrable (fun θ : ℝ × Z => θ.1) ρs) (hfstN : Integrable (fun θ : ℝ × Z => θ.1) ρN)
    {g : X × ℝ → ℝ} (hg : Integrable g Q) :
    Integrable (fun p => linDiff Φ ρN ρs p.1 * g p) Q :=
  hg.bdd_mul ((measurable_linDiff Φ ρs ρN).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact abs_linDiff_le Φ ρs ρN hfsts hfstN p.1)

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs] [IsProbabilityMeasure ρN] [NeZero N] in
/-- `h²` is `Q`-integrable. -/
theorem integrable_linDiff_sq [SFinite ρs] [SFinite ρN]
    (hfsts : Integrable (fun θ : ℝ × Z => θ.1) ρs) (hfstN : Integrable (fun θ : ℝ × Z => θ.1) ρN) :
    Integrable (fun p => linDiff Φ ρN ρs p.1 ^ 2) Q := by
  have h := integrable_linDiff_mul Φ Q ρs ρN hfsts hfstN
    (integrable_linDiff_mul Φ Q ρs ρN hfsts hfstN (integrable_const 1))
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [mul_one]
  ring

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs]
  [IsProbabilityMeasure ρN] [NeZero N] in
/-- The empirical process is linear. -/
theorem empProcess_add {g g' : X × ℝ → ℝ} (hg : Integrable g Q) (hg' : Integrable g' Q) :
    empProcess Q ω (fun p => g p + g' p) = empProcess Q ω g + empProcess Q ω g' := by
  unfold empProcess
  rw [sampleMean_add, integral_add hg hg']
  ring

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρs]
  [IsProbabilityMeasure ρN] [NeZero N] in
theorem empProcess_const_mul (c : ℝ) (g : X × ℝ → ℝ) :
    empProcess Q ω (fun p => c * g p) = c * empProcess Q ω g := by
  unfold empProcess
  rw [sampleMean_const_mul, integral_const_mul]
  ring

include hlam hβ hf hfC hY hff' hρs hmins hρN hminN

/-- **`lem:symmetric-identity`.** Deterministically,
`½‖h‖_N² + ½‖h‖² + β𝒦_N = −(P_N − P)[ℓ_{F_{ρ_N^*}} − ℓ_{F_{ρ*}}]`. -/
@[blueprint "lem:symmetric-identity"
  (statement := /-- Under the assumptions of Theorem~\ref{thm:m3}, for every realization of
    the sample, deterministically,
    \[
      \tfrac12\|h\|_N^2+\tfrac12\|h\|^2_{L^2(P_X)}+\beta\,\calK_N
      =-(P_N-P)\bigl[\ell_{F_{\rho_N^*}}-\ell_{F_{\rho^*}}\bigr]
      =-(P_N-P)[he]-\tfrac12(P_N-P)[h^2].
    \]
    (Add the two quadratic expansions of Lemma~\ref{lem:quadratic-expansion}; the entropy terms
    $\beta\KL(\cdot\|\mu_U)$ cancel, and
    $\ell_{F_{\rho_N^*}}-\ell_{F_{\rho^*}}=he+\frac12h^2$.) -/)]
theorem symmetric_identity :
    1 / 2 * empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ^ 2 +
        1 / 2 * ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst + β * jeffreys ρs ρN =
      -empProcess Q ω (fun p => sqLoss Φ ρN p - sqLoss Φ ρs p) := by
  obtain ⟨-, h1⟩ := sampleFreeEnergy_sub_eq Φ ν₀ hlam hβ ω ρN hρN hminN ρs hρs
  obtain ⟨-, h2⟩ := tildeFreeEnergy_sub_eq Φ Q hf hfC hY f' hff' ν₀ hlam hβ ρs hρs hmins ρN hρN
  have hfstN := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρN hρN).1
  have hfsts := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  /-- Step 1: `‖F_{ρ_N^*} − F_{ρ*}‖²_{L²(P_X)} = ∫ h² dP_X`. -/
  have hnorm : ‖realizationLp Φ Q.fst ρN - realizationLp Φ Q.fst ρs‖ ^ 2 =
      ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst := by
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (realizationLp Φ Q.fst ρN) (realizationLp Φ Q.fst ρs),
      coeFn_realizationLp Φ Q.fst ρN hfstN, coeFn_realizationLp Φ Q.fst ρs hfsts] with x hx hN hs
    rw [hx, Pi.sub_apply, hN, hs]
    rfl
  rw [empNorm_sub_comm] at h1
  have hemp : (fun i => realization Φ ρN (ω i).1 - realization Φ ρs (ω i).1) =
      fun i => linDiff Φ ρN ρs (ω i).1 := rfl
  rw [hemp] at h1
  rw [hnorm] at h2
  /-- Step 2: the risks are the means of the square loss. -/
  have hsr : ∀ ρ, sampleRisk Φ ω ρ = sampleMean ω (sqLoss Φ ρ) := fun ρ => by
    unfold sampleRisk empiricalRisk sampleMean sqLoss
    rw [← Finset.mul_sum]
    ring
  have htr : ∀ ρ, tildeRisk Φ Q ρ = ∫ p, sqLoss Φ ρ p ∂Q := fun ρ => by
    unfold tildeRisk sqLoss
    rw [integral_const_mul]
  have e1 : ∀ ρ, sampleFreeEnergy Φ ω lam β ν₀ ρ =
      sampleMean ω (sqLoss Φ ρ) + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal := fun ρ => by
    rw [← hsr]; rfl
  have e2 : ∀ ρ, tildeFreeEnergy Φ Q lam β ν₀ ρ =
      (∫ p, sqLoss Φ ρ p ∂Q) + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal := fun ρ => by
    rw [← htr]; rfl
  rw [e1, e1] at h1
  rw [e2, e2] at h2
  /-- Step 3: add the two expansions; the entropy terms cancel. -/
  unfold empProcess jeffreys
  rw [sampleMean_sub, integral_sub (integrable_sqLoss Φ Q hY ρN hfstN)
    (integrable_sqLoss Φ Q hY ρs hfsts)]
  linarith

/-- **`lem:symmetric-identity`, second form.**
`½‖h‖_N² + ½‖h‖² + β𝒦_N = −(P_N − P)[he] − ½(P_N − P)[h²]`. -/
@[blueprint "lem:symmetric-identity-decomposed"
  (statement := /-- $\tfrac12\|h\|_N^2+\tfrac12\|h\|^2+\beta\calK_N
    =-(P_N-P)[he]-\tfrac12(P_N-P)[h^2]$, since
    $\ell_{F_{\rho_N^*}}-\ell_{F_{\rho^*}}=\frac12(h+e)^2-\frac12e^2=he+\frac12h^2$. -/)]
theorem symmetric_identity' :
    1 / 2 * empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ^ 2 +
        1 / 2 * ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst + β * jeffreys ρs ρN =
      -empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p) -
        1 / 2 * empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 ^ 2) := by
  rw [symmetric_identity Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN]
  have hfstN := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρN hρN).1
  have hfsts := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  have hpt : (fun p => sqLoss Φ ρN p - sqLoss Φ ρs p) =
      fun p => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p + 1 / 2 * linDiff Φ ρN ρs p.1 ^ 2 := by
    funext p
    simp only [sqLoss, linDiff, linResidual]
    ring
  rw [hpt, empProcess_add Q ω
    (integrable_linDiff_mul Φ Q ρs ρN hfsts hfstN (integrable_linResidual Φ Q hY ρs hfsts))
    ((integrable_linDiff_sq Φ Q ρs ρN hfsts hfstN).const_mul _), empProcess_const_mul]
  ring

/-- **`lem:symmetric-identity`, one-sided.** Each direction of the relative entropy alone:
`½‖h‖_N² + β KL(ρ*‖ρ_N^*) ≤ −(P_N − P)[he + ½h²]` and
`½‖h‖² + β KL(ρ_N^*‖ρ*) ≤ −(P_N − P)[he + ½h²]`. -/
@[blueprint "lem:symmetric-identity-one-sided"
  (statement := /-- For each direction separately,
    $\tfrac12\|h\|_N^2+\beta\KL(\rho^*\|\rho_N^*)\le-(P_N-P)[he+\tfrac12h^2]$ and
    $\tfrac12\|h\|^2+\beta\KL(\rho_N^*\|\rho^*)\le-(P_N-P)[he+\tfrac12h^2]$ (drop one of the two
    nonnegative expansions). -/)]
theorem symmetric_identity_one_sided :
    1 / 2 * empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ^ 2 + β * (klDiv ρs ρN).toReal ≤
        -empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p) -
          1 / 2 * empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 ^ 2) ∧
      1 / 2 * ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst + β * (klDiv ρN ρs).toReal ≤
        -empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p) -
          1 / 2 * empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 ^ 2) := by
  have h := symmetric_identity' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN
  unfold jeffreys at h
  have h1 : 0 ≤ ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst := integral_nonneg fun x => sq_nonneg _
  have h2 : 0 ≤ empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (klDiv ρs ρN).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (klDiv ρN ρs).toReal := ENNReal.toReal_nonneg
  constructor <;> nlinarith [hβ]

omit hf hfC hff' in
/-- **`lem:linearization` (2).** `|(P_N − P)[he]| ≤ D_ς G_N`. -/
@[blueprint "lem:linearization-linear"
  (statement := /-- $(P_N-P)[he]=\int_Z[(P_N-P)(\varphi_ze)]\,\Pi\varsigma(\dd z)$ and
    $|(P_N-P)[he]|\le D_\varsigma G_N$. -/)]
theorem abs_empProcess_linDiff_mul_le :
    |empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p)| ≤
      coeffTV ρN ρs * residualDev Φ Q (linResidual Φ ρs) ω := by
  have hfsts := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  have hh : (fun p : X × ℝ => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p) =
      fun p => (∫ z, linDensity Φ Q f' lam ω ρN ρs z * Φ.fstLift z p ∂linMeasure ρN ρs) *
        linResidual Φ ρs p := by
    funext p
    simp only [Feature.fstLift_apply]
    rw [linDiff_eq_integral_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN]
  rw [hh, coeffTV_eq_integral_abs_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN,
    residualDev_eq_iSup_empProcess]
  exact abs_empProcess_synthesis_mul_le Φ.fstLift Q _ ω (measurable_linDensity Φ Q f' ρs ω ρN)
    (integrable_linDensity Φ Q hlam f' ρs ω ρN) (measurable_linResidual Φ ρs)
    (integrable_linResidual Φ Q hY ρs hfsts)

omit hf hfC hY hff' in
/-- **`lem:linearization` (3).** `|(P_N − P)[h²]| ≤ D_ς² H_N`. -/
@[blueprint "lem:linearization-quadratic"
  (statement := /-- $(P_N-P)[h^2]=\iint_{Z\times Z}[(P_N-P)(\varphi_z\varphi_{z'})]\,
    \Pi\varsigma(\dd z)\Pi\varsigma(\dd z')$ and $|(P_N-P)[h^2]|\le D_\varsigma^2H_N$. -/)]
theorem abs_empProcess_linDiff_sq_le :
    |empProcess Q ω (fun p => linDiff Φ ρN ρs p.1 ^ 2)| ≤ coeffTV ρN ρs ^ 2 * productDev Φ Q ω := by
  set ψ := linDensity Φ Q f' lam ω ρN ρs with hψ_def
  set μ := linMeasure ρN ρs with hμ_def
  have hψm : Measurable ψ := measurable_linDensity Φ Q f' ρs ω ρN
  have hψi : Integrable ψ μ := integrable_linDensity Φ Q hlam f' ρs ω ρN
  /-- Step 1: `h(x)² = ∬ ψ(z)ψ(z') φ_z(x)φ_{z'}(x) μ(dz)μ(dz')`. -/
  have hh : (fun p : X × ℝ => linDiff Φ ρN ρs p.1 ^ 2) =
      fun p => (∫ q, (ψ q.1 * ψ q.2) * Φ.prodLift q p ∂μ.prod μ) * (fun _ => (1 : ℝ)) p := by
    funext p
    simp only [mul_one]
    rw [sq, linDiff_eq_integral_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN,
      ← integral_prod_mul]
    congr 1
    funext q
    rw [Feature.prodLift_apply]
    ring
  /-- Step 2: `∫ |ψ(z)ψ(z')| μ(dz)μ(dz') = D_ς²`. -/
  have hD : ∫ q, |ψ q.1 * ψ q.2| ∂μ.prod μ = coeffTV ρN ρs ^ 2 := by
    rw [coeffTV_eq_integral_abs_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN, sq,
      ← integral_prod_mul]
    congr 1
    funext q
    rw [abs_mul]
  rw [hh, productDev_eq_iSup_empProcess, ← hD]
  exact abs_empProcess_synthesis_mul_le Φ.prodLift Q (μ.prod μ) ω
    ((hψm.comp measurable_fst).mul (hψm.comp measurable_snd)) (hψi.mul_prod hψi)
    measurable_const (integrable_const 1)

/-- **`lem:linearization` (4), the self-bounding inequality.** Deterministically,
`½‖h‖_N² + ½‖h‖² + β𝒦_N ≤ D_ς G_N + ½ D_ς² H_N`. -/
@[blueprint "lem:linearization-self-bounding"
  (statement := /-- Deterministically,
    $\tfrac12\|h\|_N^2+\tfrac12\|h\|^2+\beta\calK_N
    \le D_\varsigma G_N+\tfrac12D_\varsigma^2H_N$. -/)]
theorem self_bounding :
    1 / 2 * empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ^ 2 +
        1 / 2 * ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst + β * jeffreys ρs ρN ≤
      coeffTV ρN ρs * residualDev Φ Q (linResidual Φ ρs) ω +
        1 / 2 * (coeffTV ρN ρs ^ 2 * productDev Φ Q ω) := by
  rw [symmetric_identity' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN]
  have h1 := abs_empProcess_linDiff_mul_le Φ Q ν₀ hlam hβ hY f' ρs hρs hmins ω ρN hρN hminN
  have h2 := abs_empProcess_linDiff_sq_le Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN
  have h3 := neg_abs_le (empProcess Q ω fun p => linDiff Φ ρN ρs p.1 * linResidual Φ ρs p)
  have h4 := neg_abs_le (empProcess Q ω fun p => linDiff Φ ρN ρs p.1 ^ 2)
  linarith

end Deterministic

/-! ### `lem:coefficient-tv`: the linear bound on `D_ς` -/

section CoefficientTV

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  {f : X → ℝ} (hf : IsRegressionFunction Q f) {Ymax : ℝ} (hfC : ∀ x, |f x| ≤ Ymax)
  (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst) (hff' : (f' : X → ℝ) =ᵐ[Q.fst] f)
  (hf' : ‖f'‖ ≤ Ymax)
  (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
  {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] [NeZero N] in
include hf hfC hY hff' in
/-- `g*(z) = P(φ_z e)`: the analysis map of the population residual is the population mean of
`φ_z e`, by the tower property of the regression function. -/
@[blueprint "lem:pop-analysis-eq-integral"
  (statement := /-- $g^*(z)=\langle\varphi_z,F_{\rho^*}-f\rangle_{L^2(P_X)}
    =\E[\varphi_z(X)(F_{\rho^*}(X)-Y)]=P(\varphi_ze)$, since $\E[(Y-f(X))\varphi_z(X)]=0$. -/)]
theorem analysis_residualLp_eq_integral_linResidual
    (hfsts : Integrable (fun θ : ℝ × Z => θ.1) ρs) (z : Z) :
    analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z = ∫ p, Φ z p.1 * linResidual Φ ρs p ∂Q := by
  have hfm : Measurable f := hf.1
  /-- Step 1: replace the `L²` residual by `F_{ρ*} − f`. -/
  have h1 : analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z =
      ∫ x, Φ z x * (realization Φ ρs x - f x) ∂Q.fst := by
    unfold analysis
    refine integral_congr_ae ?_
    filter_upwards [coeFn_residualLp Φ Q.fst f' ρs hfsts, hff'] with x hx hx'
    rw [hx, hx']
  /-- Step 2: pull back to `Q`. -/
  have h2 : ∫ x, Φ z x * (realization Φ ρs x - f x) ∂Q.fst =
      ∫ p, Φ z p.1 * (realization Φ ρs p.1 - f p.1) ∂Q := by
    have hm : Measurable fun x => Φ z x * (realization Φ ρs x - f x) :=
      (Φ.measurable_curry z).mul ((measurable_realization Φ ρs).sub hfm)
    rw [Measure.fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  /-- Step 3: the tower property `∫ (y − f(x)) φ_z(x) dQ = 0`. -/
  have h3 : ∫ p, (p.2 - f p.1) * Φ z p.1 ∂Q = 0 :=
    hf.2 (Φ z) (Φ.measurable_curry z) ⟨1, Φ.abs_apply_le_one z⟩
  have hint1 : Integrable (fun p : X × ℝ => Φ z p.1 * (realization Φ ρs p.1 - f p.1)) Q :=
    Integrable.of_bound ((Φ.measurable_curry z).comp measurable_fst |>.mul
      (((measurable_realization Φ ρs).sub hfm).comp measurable_fst)).aestronglyMeasurable
      (∫ θ, |θ.1| ∂ρs + Ymax) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Φ z p.1| * |realization Φ ρs p.1 - f p.1| ≤ 1 * (∫ θ, |θ.1| ∂ρs + Ymax) := by
              gcongr
              · exact Φ.abs_apply_le_one _ _
              · exact (abs_sub _ _).trans
                  (add_le_add (abs_realization_le Φ ρs hfsts p.1) (hfC p.1))
          _ = ∫ θ, |θ.1| ∂ρs + Ymax := one_mul _)
  have hint2 : Integrable (fun p : X × ℝ => (p.2 - f p.1) * Φ z p.1) Q := by
    refine (Integrable.of_bound (measurable_snd.sub (hfm.comp measurable_fst)).aestronglyMeasurable
      (Ymax + Ymax) ?_).mul_bdd (c := 1)
      ((Φ.measurable_curry z).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => Φ.norm_apply_le_one z p.1)
    filter_upwards [hY] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add hp (hfC p.1))
  have hpt : (fun p : X × ℝ => Φ z p.1 * linResidual Φ ρs p) =
      fun p => Φ z p.1 * (realization Φ ρs p.1 - f p.1) - (p.2 - f p.1) * Φ z p.1 := by
    funext p
    simp only [linResidual]
    ring
  rw [h1, h2, hpt, integral_sub hint1 hint2, h3, sub_zero]

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] [NeZero N] in
include hf hfC hY hff' in
/-- The identity `λ(m_N − m*)(z) = −P_N(φ_z h) − (P_N − P)(φ_z e)` (`eq:m-decomposition`). -/
@[blueprint "lem:coefficient-difference"
  (statement := /-- For every $z$,
    $\lambda(m_N-m^*)(z)=-P_N(\varphi_zh)-(P_N-P)(\varphi_ze)$. -/)]
theorem empCoeff_sub_popCoeff_eq (hfsts : Integrable (fun θ : ℝ × Z => θ.1) ρs) (z : Z) :
    empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z =
      -(empAnalysis Φ (fun i => (ω i).1) (fun i => linDiff Φ ρN ρs (ω i).1) z +
        empProcess Q ω (fun p => Φ z p.1 * linResidual Φ ρs p)) / lam := by
  unfold empCoeff popCoeff
  rw [analysis_residualLp_eq_integral_linResidual Φ Q hf hfC hY f' hff' ρs hfsts z]
  unfold empProcess sampleMean
  have hsplit : empAnalysis Φ (fun i => (ω i).1)
      (empResidual Φ (fun i => (ω i).1) (fun i => (ω i).2) ρN) z =
      empAnalysis Φ (fun i => (ω i).1) (fun i => linDiff Φ ρN ρs (ω i).1) z +
        (N : ℝ)⁻¹ * ∑ k, Φ z (ω k).1 * linResidual Φ ρs (ω k) := by
    unfold empAnalysis empResidual linDiff linResidual
    rw [one_div, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  ring

omit [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρN] in
include hlam hf hfC hY hff' in
/-- **`eq:m-difference-linear`.** `sup_z |m_N(z) − m*(z)| ≤ (1/λ)[‖h‖_N + G_N]`. -/
@[blueprint "lem:coefficient-difference-bound"
  (statement := /-- $\sup_z|m_N(z)-m^*(z)|\le\frac1\lambda\bigl[\|h\|_N+G_N\bigr]$, because
    $|P_N(\varphi_zh)|\le\|\Phi_z\|_N\|h\|_N\le\|h\|_N$. -/)]
theorem abs_empCoeff_sub_popCoeff_le (hfsts : Integrable (fun θ : ℝ × Z => θ.1) ρs) (z : Z) :
    |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ≤
      1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) +
        residualDev Φ Q (linResidual Φ ρs) ω) := by
  rw [empCoeff_sub_popCoeff_eq Φ Q hf hfC hY f' hff' ρs ω ρN hfsts z, abs_div, abs_neg,
    abs_of_pos hlam, div_eq_inv_mul, ← one_div]
  gcongr
  refine (abs_add_le _ _).trans (add_le_add (abs_empAnalysis_le_empNorm Φ _ _ z) ?_)
  rw [residualDev_eq_iSup_empProcess]
  exact le_ciSup (bddAbove_empProcess_feature_mul Φ.fstLift Q ω
    (integrable_linResidual Φ Q hY ρs hfsts)) z

include hlam hβ hf hfC hY hff' hf' hρs hmins hρN hminN

omit hf' in
/-- **`lem:coefficient-tv`, general form.** For any pointwise bound `|m*| ≤ M₁` on the
population coefficient, `D_ς ≤ (1/λ)[‖h‖_N + G_N] + M₁ √𝒦_N`; `lem:coefficient-tv` is the
instance `M₁ = M_* = Ymax/λ` (`lem:pop-coeff-bound`). -/
@[blueprint "lem:coefficient-tv-general"
  (statement := /-- Under Theorem~\ref{thm:m1}(c) and Lemma~\ref{lem:empirical-gibbs}(a), if
    $\sup_z|m^*(z)|\le M_1$ then, deterministically,
    $D_\varsigma\le\frac1\lambda\bigl[\|h\|_N+G_N\bigr]+M_1\sqrt{\calK_N}$
    (Lemma~\ref{lem:coefficient-tv} with $M_*$ replaced by $M_1$; the same proof). -/)]
theorem coeffTV_le' {M₁ : ℝ} (hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ M₁) :
    coeffTV ρN ρs ≤
      1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) +
        residualDev Φ Q (linResidual Φ ρs) ω) + M₁ * √(jeffreys ρs ρN) := by
  have hfsts := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  have hM0 : 0 ≤ M₁ := by
    obtain ⟨⟨_, z₀⟩⟩ := Measure.nonempty_of_neZero ρs
    exact (abs_nonneg _).trans (hM z₀)
  set C := 1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) +
    residualDev Φ Q (linResidual Φ ρs) ω) with hC
  /-- Step 1: `D_ς = ∫ |ψ| dμ ≤ ∫ |m_N − m*| dν_N^* + M_* · 2‖ν_N^* − ν*‖_TV`. -/
  have h1 := integral_abs_mixDensity_le (ν₁ := hiddenMarginal ρN) (ν₂ := hiddenMarginal ρs)
    (measurable_empCoeff Φ ω ρN) (measurable_popCoeff Φ Q f' ρs)
    (abs_empCoeff_le Φ hlam ω ρN) hM0 hM
  rw [coeffTV_eq_integral_abs_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN]
  /-- Step 2: `∫ |m_N − m*| dν_N^* ≤ sup |m_N − m*| ≤ C`. -/
  have h2 : ∫ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ∂hiddenMarginal ρN ≤ C := by
    have hint : Integrable (fun z => |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z|)
        (hiddenMarginal ρN) :=
      Integrable.of_bound ((measurable_empCoeff Φ ω ρN).sub
        (measurable_popCoeff Φ Q f' ρs)).abs.aestronglyMeasurable C (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_empCoeff_sub_popCoeff_le Φ Q hlam hf hfC hY f' hff' ρs ω ρN hfsts z)
    calc ∫ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ∂hiddenMarginal ρN
        ≤ ∫ _z, C ∂hiddenMarginal ρN := integral_mono hint (integrable_const C) fun z =>
          abs_empCoeff_sub_popCoeff_le Φ Q hlam hf hfC hY f' hff' ρs ω ρN hfsts z
      _ = C := by simp
  /-- Step 3: `2‖ν_N^* − ν*‖_TV ≤ 2‖ρ_N^* − ρ*‖_TV ≤ √𝒦_N`. -/
  have h3 : 2 * tvDist (hiddenMarginal ρN) (hiddenMarginal ρs) ≤ √(jeffreys ρs ρN) := by
    have hK1 := (sampleFreeEnergy_sub_eq Φ ν₀ hlam hβ ω ρN hρN hminN ρs hρs).1
    have hK2 := (tildeFreeEnergy_sub_eq Φ Q hf hfC hY f' hff' ν₀ hlam hβ ρs hρs hmins ρN hρN).1
    have := two_mul_tvDist_le_sqrt_add_klDiv ρN ρs hK2 hK1
    unfold jeffreys
    rw [add_comm]
    exact (mul_le_mul_of_nonneg_left (tvDist_map_le measurable_snd)
      two_pos.le).trans this
  calc ∫ z, |linDensity Φ Q f' lam ω ρN ρs z| ∂linMeasure ρN ρs
      ≤ ∫ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ∂hiddenMarginal ρN +
        M₁ * (2 * tvDist (hiddenMarginal ρN) (hiddenMarginal ρs)) := h1
    _ ≤ C + M₁ * √(jeffreys ρs ρN) := by
        gcongr

/-- **`lem:coefficient-tv`.**
`D_ς ≤ (1/λ)[‖h‖_N + G_N] + M_* √𝒦_N` with `M_* = Ymax/λ`. -/
@[blueprint "lem:coefficient-tv"
  (statement := /-- Under Theorem~\ref{thm:m1}(c), (d) and Lemma~\ref{lem:empirical-gibbs}(a),
    deterministically,
    \[
      D_\varsigma=|\Pi\rho_N^*-\Pi\rho^*|(Z)\le\sup_z|m_N-m^*|+M_*\,|\nu_N^*-\nu^*|(Z)
      \le\frac1\lambda\bigl[\|h\|_N+G_N\bigr]+M_*\sqrt{\calK_N}.
    \]
    ($\Pi\rho_N^*-\Pi\rho^*=(m_N-m^*)\nu_N^*+m^*(\nu_N^*-\nu^*)$, subadditivity of the total
    variation, $|\nu_N^*-\nu^*|(Z)=2\|\nu_N^*-\nu^*\|_\TV\le2\|\rho_N^*-\rho^*\|_\TV
    \le\sqrt{\calK_N}$ by Lemma~\ref{lem:pinsker-both}.) -/)]
theorem coeffTV_le :
    coeffTV ρN ρs ≤
      1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) +
        residualDev Φ Q (linResidual Φ ρs) ω) + Ymax / lam * √(jeffreys ρs ρN) :=
  coeffTV_le' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN
    (abs_popCoeff_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf')

end CoefficientTV

/-! ### The arithmetic of the self-bounding inequality -/

section Arithmetic

/-- **The closure of the self-bounding inequality** (`thm:m3-double-prime`, Steps 1–3). From
`½u² + ½u_P² + v² ≤ DG + ½D²H`, `D ≤ c(u + v + G)`, `c ≥ 1` and `c²H ≤ 1/8`:
`u + v ≤ 9cG`, `u_P ≤ 6cG` and `D ≤ 10c²G`. -/
@[blueprint "lem:self-bounding-arithmetic"
  (statement := /-- Let $u,u_P,v,D,G,H\ge0$ and $c\ge1$ with $c^2H\le\frac18$,
    $\frac12u^2+\frac12u_P^2+v^2\le DG+\frac12D^2H$ and $D\le c(u+v+G)$. Then
    $u+v\le9cG$, $u_P\le6cG$ and $D\le10c^2G$. (With $s=u+v$: $\frac14s^2\le\frac12u^2+v^2$,
    $D^2H\le\frac18(s+G)^2$, hence $s^2\le8cGs+9cG^2$ and $s\le9cG$.) -/)]
theorem self_bounding_arith {u uP v D G H c : ℝ} (hu : 0 ≤ u) (_huP : 0 ≤ uP) (hv : 0 ≤ v)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hH : 0 ≤ H) (hc : 1 ≤ c) (hcH : c ^ 2 * H ≤ 1 / 8)
    (h1 : 1 / 2 * u ^ 2 + 1 / 2 * uP ^ 2 + v ^ 2 ≤ D * G + 1 / 2 * (D ^ 2 * H))
    (h2 : D ≤ c * (u + v + G)) :
    u + v ≤ 9 * c * G ∧ uP ≤ 6 * c * G ∧ D ≤ 10 * c ^ 2 * G := by
  set s := u + v with hs_def
  have hs : 0 ≤ s := by positivity
  have hc0 : 0 ≤ c := by linarith
  /-- Step 1: `DG ≤ c(s + G)G` and `D²H ≤ (1/8)(s + G)²`. -/
  have hDG : D * G ≤ c * (s + G) * G := mul_le_mul_of_nonneg_right h2 hG
  have hD2 : D ^ 2 ≤ (c * (s + G)) ^ 2 := pow_le_pow_left₀ hD h2 2
  have hD2H : D ^ 2 * H ≤ 1 / 8 * (s + G) ^ 2 := by
    calc D ^ 2 * H ≤ (c * (s + G)) ^ 2 * H := mul_le_mul_of_nonneg_right hD2 hH
      _ = c ^ 2 * H * (s + G) ^ 2 := by ring
      _ ≤ 1 / 8 * (s + G) ^ 2 := mul_le_mul_of_nonneg_right hcH (sq_nonneg _)
  /-- Step 2: the quadratic inequality `s² ≤ 8cGs + 9cG²`. -/
  have hq : s ^ 2 ≤ 8 * c * G * s + 9 * c * G ^ 2 := by
    have hsq : 1 / 4 * s ^ 2 ≤ 1 / 2 * u ^ 2 + v ^ 2 := by
      rw [hs_def]; nlinarith [sq_nonneg (u - v)]
    nlinarith [sq_nonneg uP, sq_nonneg (s - G), mul_nonneg hc0 (sq_nonneg G)]
  /-- Step 3: solve the quadratic inequality. -/
  have hsG : s ≤ 9 * c * G := by
    by_contra hlt'
    have hlt : 9 * c * G < s := not_le.mp hlt'
    have hcG : 0 ≤ c * G := mul_nonneg hc0 hG
    have h9 : 9 * (c * G) ≤ s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h9 hcG,
      mul_lt_mul_of_pos_right hlt (show 0 < s by linarith)]
  refine ⟨hsG, ?_, ?_⟩
  · /-- `u_P² ≤ 2DG + D²H ≤ 20c²G² + (1/8)(10cG)² ≤ 36c²G²`. -/
    have hD10 : D ≤ 10 * c ^ 2 * G := by nlinarith
    have hsg : s + G ≤ 10 * c * G := by nlinarith
    have hsg2 : (s + G) ^ 2 ≤ (10 * c * G) ^ 2 := pow_le_pow_left₀ (by positivity) hsg 2
    have huP2 : uP ^ 2 ≤ (6 * c * G) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' huP2 (by positivity) |>.2
  · nlinarith

end Arithmetic

/-! ### `thm:m3-double-prime` and `cor:m3-convergence-prime` -/

section MainTheorem

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  {f : X → ℝ} (hf : IsRegressionFunction Q f) {Ymax : ℝ} (hfC : ∀ x, |f x| ≤ Ymax)
  (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst) (hff' : (f' : X → ℝ) =ᵐ[Q.fst] f)
  (hf' : ‖f'‖ ≤ Ymax)
  (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
  {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem one_le_cOne (lam β Ymax : ℝ) : 1 ≤ cOne lam β Ymax := le_max_left _ _

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem one_div_le_cOne (lam β Ymax : ℝ) : 1 / lam ≤ cOne lam β Ymax :=
  (le_max_left _ _).trans (le_max_right _ _)

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem div_sqrt_le_cOne (lam β Ymax : ℝ) : Ymax / lam / √β ≤ cOne lam β Ymax :=
  (le_max_right _ _).trans (le_max_right _ _)

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem one_le_cOne' (lam β M₁ : ℝ) : 1 ≤ cOne' lam β M₁ := le_max_left _ _

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem one_div_le_cOne' (lam β M₁ : ℝ) : 1 / lam ≤ cOne' lam β M₁ :=
  (le_max_left _ _).trans (le_max_right _ _)

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem div_sqrt_le_cOne' (lam β M₁ : ℝ) : M₁ / √β ≤ cOne' lam β M₁ :=
  (le_max_right _ _).trans (le_max_right _ _)

include hlam hβ hf hfC hY hff' hf' hρs hmins hρN hminN

omit hf' in
/-- **`thm:m3-double-prime`, general form.** The bounds of `thm:m3-double-prime` with
`c_1 = max{1, 1/λ, M₁/√β}` for any pointwise bound `|m*| ≤ M₁` on the population coefficient
(`thm:m3-double-prime` is the instance `M₁ = M_* = Ymax/λ`; `M₁ = B_∞` under a sup-norm
assumption on `m*`, or `M₁ = c_u/√λ` from `lem:sqrt-lambda-sup`, give the improved joint
schedules). -/
@[blueprint "thm:m3-double-prime-general"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3-double-prime} and
    $\sup_z|m^*(z)|\le M_1$; put $c_1(M_1):=\max\{1,1/\lambda,M_1/\sqrt\beta\}$. For any
    upper bounds $\eta'\ge G_N$, $\eta''\ge H_N$ with $c_1(M_1)^2\eta''\le\frac18$:
    $\|h\|_N+\sqrt{\beta\calK_N}\le9c_1(M_1)\eta'$, $\|h\|\le6c_1(M_1)\eta'$,
    $D_\varsigma\le10c_1(M_1)^2\eta'$, $\calK_N\le\frac{81c_1(M_1)^2}\beta\eta'{}^2$ and
    $\|\rho_N^*-\rho^*\|_\TV\le\frac{9c_1(M_1)}{2\sqrt\beta}\eta'$ (the proof of
    Theorem~\ref{thm:m3-double-prime} with Lemma~\ref{lem:coefficient-tv-general}). -/)]
theorem m3_double_prime' {M₁ : ℝ} (hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ M₁) {η' η'' : ℝ}
    (hG : residualDev Φ Q (linResidual Φ ρs) ω ≤ η')
    (hH : productDev Φ Q ω ≤ η'') (hN : cOne' lam β M₁ ^ 2 * η'' ≤ 1 / 8) :
    empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + √(β * jeffreys ρs ρN) ≤
        9 * cOne' lam β M₁ * η' ∧
      √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) ≤ 6 * cOne' lam β M₁ * η' ∧
      coeffTV ρN ρs ≤ 10 * cOne' lam β M₁ ^ 2 * η' ∧
      jeffreys ρs ρN ≤ 81 * cOne' lam β M₁ ^ 2 * η' ^ 2 / β ∧
      tvDist ρN ρs ≤ 9 * cOne' lam β M₁ / (2 * √β) * η' := by
  set c := cOne' lam β M₁ with hc_def
  set u := empNorm (fun i => linDiff Φ ρN ρs (ω i).1) with hu_def
  set uP := √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) with huP_def
  set K := jeffreys ρs ρN with hK_def
  set v := √(β * K) with hv_def
  set D := coeffTV ρN ρs with hD_def
  set G := residualDev Φ Q (linResidual Φ ρs) ω with hG_def
  set H := productDev Φ Q ω with hH_def
  have hc1 : 1 ≤ c := one_le_cOne' lam β M₁
  have hc0 : 0 ≤ c := by linarith
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have huP : 0 ≤ uP := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hK : 0 ≤ K := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hG0 : 0 ≤ G := Real.iSup_nonneg fun z => abs_nonneg _
  have hH0 : 0 ≤ H := Real.iSup_nonneg fun q => abs_nonneg _
  have hη' : 0 ≤ η' := hG0.trans hG
  have hD0 : 0 ≤ D := measureReal_nonneg
  have hsqβ : 0 < √β := Real.sqrt_pos.mpr hβ
  /-- Step 1: the self-bounding inequality with `u_P² = ‖h‖²` and `v² = β𝒦_N`. -/
  have hint : 0 ≤ ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst := integral_nonneg fun x => sq_nonneg _
  have huP2 : uP ^ 2 = ∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst := Real.sq_sqrt hint
  have hv2 : v ^ 2 = β * K := Real.sq_sqrt (by positivity)
  have h1 : 1 / 2 * u ^ 2 + 1 / 2 * uP ^ 2 + v ^ 2 ≤ D * G + 1 / 2 * (D ^ 2 * H) := by
    rw [huP2, hv2]
    exact self_bounding Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN
  /-- Step 2: `lem:coefficient-tv` in the form `D ≤ c(u + v + G)`. -/
  have h2 : D ≤ c * (u + v + G) := by
    have hD := coeffTV_le' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN hM
    have hsqK : √(β * K) = √β * √K := Real.sqrt_mul hβ.le K
    have hMv : M₁ * √K = M₁ / √β * v := by
      rw [hv_def, hsqK, ← mul_assoc, div_mul_cancel₀ _ hsqβ.ne']
    have hl : 1 / lam ≤ c := one_div_le_cOne' lam β M₁
    have hM' : M₁ / √β ≤ c := div_sqrt_le_cOne' lam β M₁
    calc D ≤ 1 / lam * (u + G) + M₁ * √K := hD
      _ = 1 / lam * (u + G) + M₁ / √β * v := by rw [hMv]
      _ ≤ c * (u + G) + c * v := by gcongr
      _ = c * (u + v + G) := by ring
  /-- Step 3: the arithmetic closure. -/
  have hcH : c ^ 2 * H ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hH (sq_nonneg c)).trans hN
  obtain ⟨hs, huPb, hDb⟩ := self_bounding_arith hu huP hv hD0 hG0 hH0 hc1 hcH h1 h2
  have hcG : c * G ≤ c * η' := mul_le_mul_of_nonneg_left hG hc0
  have hs' : u + v ≤ 9 * c * η' := by linarith
  refine ⟨hs', huPb.trans (by linarith),
    hDb.trans (mul_le_mul_of_nonneg_left hG (by positivity)), ?_, ?_⟩
  · /-- (b): `𝒦_N = v²/β ≤ (9 c η')²/β`. -/
    have hvb : v ≤ 9 * c * η' := by linarith
    have hv2' : v ^ 2 ≤ (9 * c * η') ^ 2 := pow_le_pow_left₀ hv hvb 2
    rw [hv2] at hv2'
    rw [le_div_iff₀ hβ]
    nlinarith
  · /-- (b): `‖ρ_N^* − ρ*‖_TV ≤ ½√𝒦_N = v/(2√β)`. -/
    have hK1 := (sampleFreeEnergy_sub_eq Φ ν₀ hlam hβ ω ρN hρN hminN ρs hρs).1
    have hK2 := (tildeFreeEnergy_sub_eq Φ Q hf hfC hY f' hff' ν₀ hlam hβ ρs hρs hmins ρN hρN).1
    have hP := two_mul_tvDist_le_sqrt_add_klDiv ρN ρs hK2 hK1
    have hKeq : √((klDiv ρN ρs).toReal + (klDiv ρs ρN).toReal) = v / √β := by
      rw [hv_def, Real.sqrt_mul hβ.le, mul_div_cancel_left₀ _ hsqβ.ne', hK_def, jeffreys, add_comm]
    rw [hKeq] at hP
    have hvb : v ≤ 9 * c * η' := by linarith
    calc tvDist ρN ρs = (2 * tvDist ρN ρs) / 2 := by ring
      _ ≤ (v / √β) / 2 := by gcongr
      _ ≤ (9 * c * η' / √β) / 2 := by gcongr
      _ = 9 * c / (2 * √β) * η' := by ring

/-- **`thm:m3-double-prime` (coefficient-measure route: relative entropy of order `1/N`).**
Let `η', η''` be upper bounds of `G_N` and `H_N` (on `Ω_δ`: `η' = η'_N`, `η'' = η''_N`) with
`c_1² η'' ≤ 1/8` (i.e. `N ≥ N_B(δ)`). Then, with `c_1 = max{1, 1/λ, M_*/√β}`:
(a) `‖h‖_N + √(β𝒦_N) ≤ 9 c_1 η'`, `‖h‖_{L²(P_X)} ≤ 6 c_1 η'`, `D_ς ≤ 10 c_1² η'`;
(b) `𝒦_N ≤ 81 c_1² η'²/β` and `‖ρ_N^* − ρ*‖_TV ≤ 9 c_1 η'/(2√β)`. -/
@[blueprint "thm:m3-double-prime"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}. Put
    $c_1:=\max\{1,1/\lambda,M_*/\sqrt\beta\}$ and $N_B(\delta):=\lceil64c_1^4D''(\delta)^2\rceil$
    ($\Leftrightarrow c_1^2\eta_N''\le\frac18$). Let $\delta\in(0,1)$ and $N\ge N_B(\delta)$. On the
    event $\Omega_\delta$ the following hold simultaneously.
    \begin{enumerate}
    \item[(a)] $\|h\|_N+\sqrt{\beta\calK_N}\le9c_1\eta_N'$, $\|h\|_{L^2(P_X)}\le6c_1\eta_N'$,
      $D_\varsigma\le10c_1^2\eta_N'$.
    \item[(b)] $\calK_N\le\frac{81c_1^2}\beta\eta_N'{}^2$ and
      $\|\rho_N^*-\rho^*\|_\TV\le\frac{9c_1}{2\sqrt\beta}\eta_N'$.
    \end{enumerate}
    (In Lean the statement is deterministic: for any upper bounds $\eta'\ge G_N$, $\eta''\ge H_N$
    with $c_1^2\eta''\le\frac18$.) -/)]
theorem m3_double_prime {η' η'' : ℝ} (hG : residualDev Φ Q (linResidual Φ ρs) ω ≤ η')
    (hH : productDev Φ Q ω ≤ η'') (hN : cOne lam β Ymax ^ 2 * η'' ≤ 1 / 8) :
    empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + √(β * jeffreys ρs ρN) ≤
        9 * cOne lam β Ymax * η' ∧
      √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) ≤ 6 * cOne lam β Ymax * η' ∧
      coeffTV ρN ρs ≤ 10 * cOne lam β Ymax ^ 2 * η' ∧
      jeffreys ρs ρN ≤ 81 * cOne lam β Ymax ^ 2 * η' ^ 2 / β ∧
      tvDist ρN ρs ≤ 9 * cOne lam β Ymax / (2 * √β) * η' :=
  m3_double_prime' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN
    (abs_popCoeff_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf') hG hH hN

omit hf' in
/-- **`cor:m3-convergence-prime`, general form.** The bounds of `cor:m3-convergence-prime` with
`c_1 = max{1, 1/λ, M₁/√β}` for any pointwise bound `|m*| ≤ M₁` (`cor:m3-convergence-prime` is
the instance `M₁ = Ymax/λ`). -/
@[blueprint "cor:m3-convergence-prime-general"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3-double-prime-general}. For any
    upper bounds $\eta'\ge G_N$, $\eta''\ge H_N$ with $c_1(M_1)^2\eta''\le\frac18$:
    $\|\rho_N^*-\rho^*\|_\TV,\|\nu_N^*-\nu^*\|_\TV\le\frac{9c_1(M_1)}{2\sqrt\beta}\eta'$,
    $\sup_z|m_N-m^*|\le\frac1\lambda[\|h\|_N+\eta']\le\frac{10c_1(M_1)}\lambda\eta'$,
    $\sup_x|h|\le D_\varsigma\le10c_1(M_1)^2\eta'$ and
    $\|\Pi\rho_N^*-\Pi\rho^*\|_\TV=\frac12D_\varsigma\le5c_1(M_1)^2\eta'$. -/)]
theorem m3_convergence_prime' {M₁ : ℝ} (hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ M₁)
    {η' η'' : ℝ} (hG : residualDev Φ Q (linResidual Φ ρs) ω ≤ η')
    (hH : productDev Φ Q ω ≤ η'') (hN : cOne' lam β M₁ ^ 2 * η'' ≤ 1 / 8) :
    tvDist ρN ρs ≤ 9 * cOne' lam β M₁ / (2 * √β) * η' ∧
      tvDist (hiddenMarginal ρN) (hiddenMarginal ρs) ≤ 9 * cOne' lam β M₁ / (2 * √β) * η' ∧
      (∀ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ≤
        1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η') ∧
        1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η') ≤
          10 * cOne' lam β M₁ / lam * η') ∧
      (∀ x, |linDiff Φ ρN ρs x| ≤ coeffTV ρN ρs ∧
        |linDiff Φ ρN ρs x| ≤ 10 * cOne' lam β M₁ ^ 2 * η') ∧
      coeffTV ρN ρs / 2 ≤ 5 * cOne' lam β M₁ ^ 2 * η' := by
  obtain ⟨ha, -, hD, -, htv⟩ := m3_double_prime' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins
    ω ρN hρN hminN hM hG hH hN
  have hfsts := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  set c := cOne' lam β M₁ with hc_def
  have hc1 : 1 ≤ c := one_le_cOne' lam β M₁
  have hG0 : 0 ≤ residualDev Φ Q (linResidual Φ ρs) ω := Real.iSup_nonneg fun z => abs_nonneg _
  have hη' : 0 ≤ η' := hG0.trans hG
  have hv : 0 ≤ √(β * jeffreys ρs ρN) := Real.sqrt_nonneg _
  have hu : empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ≤ 9 * c * η' := by linarith
  refine ⟨htv, (tvDist_map_le measurable_snd).trans htv, fun z => ⟨?_, ?_⟩,
    fun x => ⟨?_, ?_⟩, ?_⟩
  · exact (abs_empCoeff_sub_popCoeff_le Φ Q hlam hf hfC hY f' hff' ρs ω ρN hfsts z).trans
      (by gcongr)
  · have hl : 0 ≤ 1 / lam := by positivity
    calc 1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η')
        ≤ 1 / lam * (9 * c * η' + c * η') := by
          gcongr
          exact le_mul_of_one_le_left hη' hc1
      _ = 10 * c / lam * η' := by ring
  · /-- (c): `|h(x)| = |∫ ψ φ_z(x) dμ| ≤ ∫ |ψ| dμ = D_ς`. -/
    rw [linDiff_eq_integral_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN,
      coeffTV_eq_integral_abs_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun z => abs_nonneg _) (integrable_linDensity Φ Q hlam f' ρs ω ρN).abs
      (ae_of_all _ fun z => ?_))
    beta_reduce
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Φ.abs_apply_le_one _ _)
  · have hx : |linDiff Φ ρN ρs x| ≤ coeffTV ρN ρs := by
      rw [linDiff_eq_integral_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN,
        coeffTV_eq_integral_abs_linDensity Φ Q ν₀ hlam hβ f' ρs hρs hmins ω ρN hρN hminN]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun z => abs_nonneg _) (integrable_linDensity Φ Q hlam f' ρs ω ρN).abs
        (ae_of_all _ fun z => ?_))
      beta_reduce
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Φ.abs_apply_le_one _ _)
    exact hx.trans hD
  · linarith

/-- **`cor:m3-convergence-prime` (convergence of the learned quantities at rate `N^{-1/2}`).**
Under the hypotheses of `thm:m3-double-prime`:
(a) `‖ρ_N^* − ρ*‖_TV ≤ 9c_1η'/(2√β)` and `‖ν_N^* − ν*‖_TV ≤ 9c_1η'/(2√β)`;
(b) `sup_z |m_N(z) − m*(z)| ≤ (1/λ)[‖h‖_N + η'] ≤ 10 c_1 η'/λ`;
(c) `sup_x |F_{ρ_N^*}(x) − F_{ρ*}(x)| ≤ D_ς ≤ 10 c_1² η'`;
(d) `‖Πρ_N^* − Πρ*‖_TV = ½ D_ς ≤ 5 c_1² η'`. -/
@[blueprint "cor:m3-convergence-prime"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3-double-prime}, $\delta\in(0,1)$ and
    $N\ge N_B(\delta)$. On the event $\Omega_\delta$ the following hold simultaneously.
    \begin{enumerate}
    \item[(a)] $\|\rho_N^*-\rho^*\|_\TV\le\frac{9c_1}{2\sqrt\beta}\eta_N'$ and
      $\|\nu_N^*-\nu^*\|_\TV\le\frac{9c_1}{2\sqrt\beta}\eta_N'$.
    \item[(b)] $\sup_z|(R^N_{\lambda,\nu_N^*}y)(z)-(\Rlam{\nu^*}f)(z)|=\sup_z|m_N(z)-m^*(z)|
      \le\frac1\lambda[\|h\|_N+\eta_N']\le\frac{10c_1}\lambda\eta_N'$.
    \item[(c)] $\sup_x|F_{\rho_N^*}(x)-F_{\rho^*}(x)|\le D_\varsigma\le10c_1^2\eta_N'$, since
      $|h(x)|=|\int\varphi_z(x)\dd\Pi\varsigma|\le D_\varsigma$.
    \item[(d)] $\|\Pi\rho_N^*-\Pi\rho^*\|_\TV=\frac12D_\varsigma\le5c_1^2\eta_N'$.
    \end{enumerate} -/)]
theorem m3_convergence_prime {η' η'' : ℝ} (hG : residualDev Φ Q (linResidual Φ ρs) ω ≤ η')
    (hH : productDev Φ Q ω ≤ η'') (hN : cOne lam β Ymax ^ 2 * η'' ≤ 1 / 8) :
    tvDist ρN ρs ≤ 9 * cOne lam β Ymax / (2 * √β) * η' ∧
      tvDist (hiddenMarginal ρN) (hiddenMarginal ρs) ≤ 9 * cOne lam β Ymax / (2 * √β) * η' ∧
      (∀ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ≤
        1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η') ∧
        1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η') ≤
          10 * cOne lam β Ymax / lam * η') ∧
      (∀ x, |linDiff Φ ρN ρs x| ≤ coeffTV ρN ρs ∧
        |linDiff Φ ρN ρs x| ≤ 10 * cOne lam β Ymax ^ 2 * η') ∧
      coeffTV ρN ρs / 2 ≤ 5 * cOne lam β Ymax ^ 2 * η' :=
  m3_convergence_prime' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs hmins ω ρN hρN hminN
    (abs_popCoeff_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf') hG hH hN

end MainTheorem

end LeanTends2Ridgelet
