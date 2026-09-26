import Mathlib
import Architect
import FoML.Rademacher.Symmetrization
import FoML.Rademacher.Expectation
import FoML.Generalization.Countable
import FoML.ForMathlib.Topology.SeparableSpace
import LeanTends2Ridgelet.ToFoML.Contraction
import LeanTends2Ridgelet.ToFoML.McDiarmid

/-!
# One-sided symmetrization and separable classes (material for FoML)

General material for FoML (lean-rademacher), independent of this project's definitions.

## One-sided symmetrization for countable classes

FoML's symmetrization (`expectation_le_rademacher`, `uniform_deviation_expectation_le_...`)
bounds the *absolute* uniform deviation `𝔼 sup_i |P_N f_i − P f_i|` by `2 \Rad_N(f)` in the
absolute convention.  For the constants of the paper one needs the *one-sided* form

  `𝔼 sup_i (P f_i − P_N f_i) ≤ 2 𝔼 \hatRad⁺_N(f)`,   `𝔼 sup_i (P_N f_i − P f_i) ≤ 2 𝔼 \hatRad⁺_N(f)`

with the one-sided complexity `\hatRad⁺_N = empiricalRademacherComplexity_without_abs`
(`integral_iSup_integral_sub_mean_le`, `integral_iSup_mean_sub_integral_le`), obtained from
FoML's `symmetrization_equation` for countable classes.

## Separable classes: relaxing the countability requirement

FoML's symmetrization and tail bounds need a countable class (measurability of the suprema);
the separable-class API of FoML (`FoML.Generalization.Separable`, through `denseRestriction`)
requires a topology on the index type `H` (separable, first countable) and the continuity of
`h ↦ F h x`.  We introduce the weaker, purely pointwise notion of a **separable class**
(`IsSeparableClass f`): there is a countable subclass `D ⊆ ι` such that every `f i` is the
pointwise limit of a sequence `f (u n)` with `u n ∈ D` (the "pointwise separable" classes of
empirical process theory).  It holds for

* countable classes (`IsSeparableClass.of_countable`), and
* classes continuous in the index over a separable first countable space
  (`IsSeparableClass.of_continuous`, the hypothesis of FoML's separable API),

and it implies that every supremum entering the theory (empirical Rademacher complexities,
uniform deviations, one-sided deviations) equals the supremum over an enumeration
`e : ℕ → ι` of the dense subclass (`IsPointwiseDenseSeq.iSup_eq` and its instances).  The
main results for separable classes over an *arbitrary* index type are

* `integral_iSup_integral_sub_mean_le_of_separable` (and `..._mean_sub_integral_...`): the
  one-sided symmetrization bounds;
* `iSup_integral_sub_mean_tail_bound_of_separable` (and the other sign): the one-sided tail
  bound `P(sup_i (P f_i − P_N f_i) ≥ 2 𝔼\hatRad⁺_N(f) + ε) ≤ exp(−N ε²/(2b²))` (McDiarmid);
* `uniform_deviation_tail_bound_of_separable`: FoML's
  `uniform_deviation_tail_bound_separable_of_pos` with the topological hypotheses replaced by
  `IsSeparableClass f`,

with the countable and the continuous cases as corollaries.

Everything is stated in the top-level namespace, as in FoML.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators

/-! ### Measurability and bounds for the Rademacher average -/

section Measurability

variable {ι 𝒵 : Type*} [MeasurableSpace 𝒵]

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_measurable_of_abs_le {μ : Measure 𝒵} [IsFiniteMeasure μ] {g : 𝒵 → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω)

/-- The unnormalized Rademacher average of a bounded countable class, as a function of the
sample, is measurable. -/
theorem measurable_rademacherAverage [Countable ι] {N : ℕ} (f : ι → 𝒵 → ℝ)
    (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω : Fin N → 𝒵 =>
      (2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k) := by
  refine Measurable.const_mul (Finset.measurable_sum _ fun σ _ => Measurable.iSup fun i => ?_) _
  exact Finset.measurable_sum _ fun k _ => ((hf i).comp (measurable_pi_apply k)).const_mul _

/-- The one-sided empirical Rademacher complexity of a countable class of measurable functions
is a measurable function of the sample. -/
theorem measurable_empiricalRademacherComplexity_without_abs_comp [Countable ι] {N : ℕ}
    (f : ι → 𝒵 → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω : Fin N → 𝒵 => empiricalRademacherComplexity_without_abs N f ω := by
  unfold empiricalRademacherComplexity_without_abs
  refine Measurable.const_mul (Finset.measurable_sum _ fun σ _ => Measurable.iSup fun i =>
    Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _) _
  exact ((hf i).comp (measurable_pi_apply k)).const_mul _

end Measurability

/-! ### One-sided symmetrization for countable classes -/

section Countable

variable {ι 𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ} {μ : Measure 𝒵} [IsProbabilityMeasure μ]

local notation "μⁿ" => Measure.pi (fun _ : Fin N => μ)

/-- The marginal of the sample law under a coordinate is `μ`. -/
theorem integral_eq_integral_pi_eval (i : ι) (f : ι → 𝒵 → ℝ) (hf : ∀ i, Measurable (f i))
    (k : Fin N) : ∫ z, f i z ∂μ = ∫ ω : Fin N → 𝒵, f i (ω k) ∂μⁿ :=
  calc ∫ z, f i z ∂μ = ∫ z, f i z ∂((Measure.pi fun _ : Fin N => μ).map (Function.eval k)) := by
        rw [pi_map_eval]
    _ = ∫ ω : Fin N → 𝒵, f i (ω k) ∂μⁿ :=
        integral_map (measurable_pi_apply k).aemeasurable (hf i).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
/-- Measurability of the symmetrized supremum on pairs of samples. -/
theorem measurable_iSup_sum_signs_sub [Countable ι] (f : ι → 𝒵 → ℝ)
    (hf : ∀ i, Measurable (f i)) (σ : Signs N) :
    Measurable fun ω : Fin N → 𝒵 × 𝒵 =>
      ⨆ i, ∑ k : Fin N, (σ k : ℝ) * (f i (ω k).1 - f i (ω k).2) := by
  refine Measurable.iSup fun i => Finset.measurable_sum _ fun k _ => Measurable.const_mul ?_ _
  exact ((hf i).comp (measurable_fst.comp (measurable_pi_apply k))).sub
    ((hf i).comp (measurable_snd.comp (measurable_pi_apply k)))


/-- **One-sided symmetrization** (unnormalized form): for a countable class bounded by `b`,
`𝔼 sup_i ∑_k (P f_i − f_i(ω_k)) ≤ 2 𝔼 [2⁻ᴺ ∑_σ sup_i ∑_k σ_k f_i(ω_k)]`.  This is the
one-sided analogue of FoML's `expectation_le_rademacher`, obtained from FoML's
`symmetrization_equation`. -/
theorem integral_iSup_sum_integral_sub_le [Countable ι] [Nonempty ι]
    (f : ι → 𝒵 → ℝ) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hf' : ∀ i z, |f i z| ≤ b) :
    ∫ ω, (⨆ i, ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k))) ∂μⁿ ≤
      2 * ∫ ω, ((2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k)) ∂μⁿ := by
  classical
  /-- The Rademacher average `A` and the symmetrized supremum `G` on pairs of samples. -/
  set A : (Fin N → 𝒵) → ℝ :=
    fun ω => (2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k) with hA
  set G : (Fin N → 𝒵) × (Fin N → 𝒵) → ℝ :=
    fun p => ⨆ i, ∑ k : Fin N, (f i (p.1 k) - f i (p.2 k)) with hG
  have hsum_bdd : ∀ (ω ω' : Fin N → 𝒵) (i : ι),
      |∑ k : Fin N, (f i (ω' k) - f i (ω k))| ≤ N * (b + b) := fun ω ω' i => by
    calc |∑ k : Fin N, (f i (ω' k) - f i (ω k))| ≤ ∑ k : Fin N, |f i (ω' k) - f i (ω k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin N, (b + b) := Finset.sum_le_sum fun k _ =>
          (abs_sub _ _).trans (add_le_add (hf' _ _) (hf' _ _))
      _ = N * (b + b) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hGb : ∀ p, |G p| ≤ N * (b + b) := fun p => abs_iSup_le fun i => hsum_bdd p.2 p.1 i
  have hGm : Measurable G := Measurable.iSup fun i => Finset.measurable_sum _ fun k _ =>
    ((hf i).comp ((measurable_pi_apply k).comp measurable_fst)).sub
      ((hf i).comp ((measurable_pi_apply k).comp measurable_snd))
  have hGint : Integrable G (μⁿ.prod μⁿ) := integrable_of_measurable_of_abs_le hGm hGb
  have hAm : Measurable A := measurable_rademacherAverage f hf
  have hAb : ∀ ω, |A ω| ≤ N * b := abs_rademacherAverage_le f hf' 
  have hAint : Integrable A μⁿ := integrable_of_measurable_of_abs_le hAm hAb
  have hfk : ∀ (i : ι) (k : Fin N), Integrable (fun ω : Fin N → 𝒵 => f i (ω k)) μⁿ :=
    fun i k => integrable_of_measurable_of_abs_le ((hf i).comp (measurable_pi_apply k))
      fun ω => hf' i (ω k)
  /-- Step 1: for every sample `ω`, `sup_i ∑_k (P f_i − f_i(ω_k)) ≤ 𝔼_{ω'} sup_i ∑_k
  (f_i(ω'_k) − f_i(ω_k))`, by the marginal identity and the exchange of `sup` and `𝔼`. -/
  have hpt : ∀ ω : Fin N → 𝒵,
      (⨆ i, ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k))) ≤ ∫ ω', G (ω', ω) ∂μⁿ := by
    intro ω
    have hbdd : ∀ ω' : Fin N → 𝒵,
        BddAbove (Set.range fun i => ∑ k : Fin N, (f i (ω' k) - f i (ω k))) := fun ω' =>
      ⟨N * (b + b), by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hsum_bdd ω ω' i)⟩
    have hGsec : Integrable (fun ω' => G (ω', ω)) μⁿ :=
      integrable_of_measurable_of_abs_le (hGm.comp (measurable_id.prodMk measurable_const))
        fun ω' => hGb (ω', ω)
    refine ciSup_le fun i => ?_
    calc ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k))
        = ∑ k : Fin N, ∫ ω', (f i (ω' k) - f i (ω k)) ∂μⁿ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_sub (hfk i k) (integrable_const _), integral_const, probReal_univ,
            one_smul, integral_eq_integral_pi_eval i f hf k]
      _ = ∫ ω', ∑ k : Fin N, (f i (ω' k) - f i (ω k)) ∂μⁿ :=
          (integral_finsetSum _ fun k _ => (hfk i k).sub (integrable_const _)).symm
      _ ≤ ∫ ω', G (ω', ω) ∂μⁿ :=
          integral_mono (integrable_finsetSum _ fun k _ => (hfk i k).sub (integrable_const _))
            hGsec fun ω' => le_ciSup (hbdd ω') i
  /-- Step 2: integrate over `ω`, identify the double integral with an integral over pairs of
  samples, and apply FoML's symmetrization identity. -/
  have hLm : Measurable fun ω : Fin N → 𝒵 =>
      ⨆ i, ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k)) :=
    Measurable.iSup fun i => Finset.measurable_sum _ fun k _ =>
      measurable_const.sub ((hf i).comp (measurable_pi_apply k))
  have hLb : ∀ ω : Fin N → 𝒵,
      |⨆ i, ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k))| ≤ N * (b + b) := fun ω =>
    abs_iSup_le fun i => by
      calc |∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k))|
          ≤ ∑ k : Fin N, |∫ z, f i z ∂μ - f i (ω k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin N, (b + b) := Finset.sum_le_sum fun k _ => (abs_sub _ _).trans
            (add_le_add (by
              have h : ‖∫ z, f i z ∂μ‖ ≤ b * μ.real Set.univ :=
                norm_integral_le_of_norm_le_const (ae_of_all _ fun z => by
                  rw [Real.norm_eq_abs]; exact hf' i z)
              rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h) (hf' _ _))
        _ = N * (b + b) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRm : Measurable fun ω : Fin N → 𝒵 => ∫ ω', G (ω', ω) ∂μⁿ :=
    (hGm.stronglyMeasurable.comp_measurable measurable_swap).integral_prod_right'.measurable
  have hRb : ∀ ω : Fin N → 𝒵, |∫ ω', G (ω', ω) ∂μⁿ| ≤ N * (b + b) := fun ω => by
    have h : ‖∫ ω', G (ω', ω) ∂μⁿ‖ ≤ N * (b + b) * μⁿ.real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun ω' => by
        rw [Real.norm_eq_abs]; exact hGb _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  let mp := measurePreserving_arrowProdEquivProdArrow 𝒵 𝒵 (Fin N) (fun _ => μ) (fun _ => μ)
  have hSm : Measurable fun ω : Fin N → 𝒵 × 𝒵 =>
      (2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * (f i (ω k).1 - f i (ω k).2) :=
    Measurable.const_mul (Finset.measurable_sum _ fun σ _ =>
      measurable_iSup_sum_signs_sub f hf σ) _
  have hSb : ∀ ω : Fin N → 𝒵 × 𝒵, |(2 : ℝ)⁻¹ ^ N *
      ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * (f i (ω k).1 - f i (ω k).2)| ≤
        N * (b + b) := fun ω => by
    have h := abs_rademacherAverage_le (N := N) (fun i (p : 𝒵 × 𝒵) => f i p.1 - f i p.2)
      (b := b + b) (fun i p => (abs_sub _ _).trans (add_le_add (hf' _ _) (hf' _ _))) ω
    simpa using h
  have hpair_m : Measurable fun ω : Fin N → 𝒵 × 𝒵 =>
      A (fun k => (ω k).1) + A (fun k => (ω k).2) :=
    (hAm.comp (measurable_pi_lambda _ fun k => measurable_fst.comp (measurable_pi_apply k))).add
      (hAm.comp (measurable_pi_lambda _ fun k => measurable_snd.comp (measurable_pi_apply k)))
  have hpair_b : ∀ ω : Fin N → 𝒵 × 𝒵,
      |A (fun k => (ω k).1) + A (fun k => (ω k).2)| ≤ N * b + N * b := fun ω =>
    (abs_add_le _ _).trans (add_le_add (hAb _) (hAb _))
  calc ∫ ω, (⨆ i, ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k))) ∂μⁿ
      ≤ ∫ ω, ∫ ω', G (ω', ω) ∂μⁿ ∂μⁿ :=
        integral_mono (integrable_of_measurable_of_abs_le hLm hLb)
          (integrable_of_measurable_of_abs_le hRm hRb) hpt
    _ = ∫ p, G p ∂(μⁿ.prod μⁿ) := (integral_prod_symm G hGint).symm
    _ = ∫ ω : Fin N → 𝒵 × 𝒵, (⨆ i, ∑ k : Fin N, (f i (ω k).1 - f i (ω k).2))
          ∂(Measure.pi fun _ : Fin N => μ.prod μ) := by
        rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hGm.aestronglyMeasurable]
        rfl
    _ = ∫ ω : Fin N → 𝒵 × 𝒵, ((2 : ℝ)⁻¹ ^ N *
          ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * (f i (ω k).1 - f i (ω k).2))
          ∂(Measure.pi fun _ : Fin N => μ.prod μ) :=
        symmetrization_equation (X := id) (μ := μ) (n := N)
          (fun i => (hf i).comp measurable_id) hf'
    _ ≤ ∫ ω : Fin N → 𝒵 × 𝒵, (A (fun k => (ω k).1) + A (fun k => (ω k).2))
          ∂(Measure.pi fun _ : Fin N => μ.prod μ) := by
        /-- Step 3:
        `sup_i ∑_k σ_k (a_{ik} − b_{ik}) ≤ sup_i ∑_k σ_k a_{ik} + sup_i ∑_k (−σ_k) b_{ik}`,
        and `σ ↦ −σ` is a bijection of the sign vectors. -/
        refine integral_mono (integrable_of_measurable_of_abs_le hSm hSb)
          (integrable_of_measurable_of_abs_le hpair_m hpair_b) fun ω => ?_
        simp only [hA]
        rw [← mul_add, ← sum_signs_neg (fun σ => ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k).2),
          ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
        have h1 : ∀ i, ∑ k : Fin N, (σ k : ℝ) * (f i (ω k).1 - f i (ω k).2) =
            ∑ k : Fin N, (σ k : ℝ) * f i (ω k).1 +
              ∑ k : Fin N, (negSigns N σ k : ℝ) * f i (ω k).2 := by
          intro i
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [negSigns_apply_coe]
          ring
        simp_rw [h1]
        refine ciSup_add_le_add_ciSup ⟨N * b, ?_⟩ ⟨N * b, ?_⟩
        · rintro _ ⟨i, rfl⟩
          exact (le_abs_self _).trans (abs_sum_signs_mul_le f hf' σ i _)
        · rintro _ ⟨i, rfl⟩
          exact (le_abs_self _).trans (abs_sum_signs_mul_le f hf' (negSigns N σ) i _)
    _ = ∫ p : (Fin N → 𝒵) × (Fin N → 𝒵), (A p.1 + A p.2) ∂(μⁿ.prod μⁿ) := by
        rw [← mp.map_eq, integral_map (f := fun p : (Fin N → 𝒵) × (Fin N → 𝒵) => A p.1 + A p.2)
          mp.measurable.aemeasurable
          ((hAm.comp measurable_fst).add (hAm.comp measurable_snd)).aestronglyMeasurable]
        rfl
    _ = 2 * ∫ ω, A ω ∂μⁿ := by
        /-- Step 4: both marginals of a pair of independent samples are the sample law. -/
        rw [integral_prod (fun p : (Fin N → 𝒵) × (Fin N → 𝒵) => A p.1 + A p.2)
          (integrable_of_measurable_of_abs_le
          ((hAm.comp measurable_fst).add (hAm.comp measurable_snd))
          (fun p => (abs_add_le _ _).trans (add_le_add (hAb _) (hAb _))))]
        simp_rw [integral_add (integrable_const _) hAint, integral_const, probReal_univ,
          one_smul]
        rw [integral_add hAint (integrable_const _), integral_const, probReal_univ, one_smul]
        ring

/-- **One-sided symmetrization** (normalized form): for `N ≥ 1` and a countable class bounded
by `b`, `𝔼 sup_i (P f_i − P_N f_i) ≤ 2 𝔼 \hatRad⁺_N(f)`. -/
theorem integral_iSup_integral_sub_mean_le [Countable ι] [Nonempty ι] (hN : 0 < N)
    (f : ι → 𝒵 → ℝ) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hf' : ∀ i z, |f i z| ≤ b) :
    ∫ ω, (⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))) ∂μⁿ ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂μⁿ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ ω : Fin N → 𝒵, (⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))) =
      (N : ℝ)⁻¹ * ⨆ i, ∑ k : Fin N, (∫ z, f i z ∂μ - f i (ω k)) := by
    intro ω
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    refine iSup_congr fun i => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have h2 : ∀ ω : Fin N → 𝒵, empiricalRademacherComplexity_without_abs N f ω =
      (N : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k)) := by
    intro ω
    rw [two_inv_pow_sum_iSup_eq, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  simp_rw [h1, h2]
  rw [integral_const_mul, integral_const_mul, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_iSup_sum_integral_sub_le f hf hf') (by positivity)

/-- The one-sided symmetrization bound for the other sign,
`𝔼 sup_i (P_N f_i − P f_i) ≤ 2 𝔼 \hatRad⁺_N(f)` (apply the previous bound to `−f`). -/
theorem integral_iSup_mean_sub_integral_le [Countable ι] [Nonempty ι] (hN : 0 < N)
    (f : ι → 𝒵 → ℝ) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hf' : ∀ i z, |f i z| ≤ b) :
    ∫ ω, (⨆ i, ((N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k) - ∫ z, f i z ∂μ)) ∂μⁿ ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂μⁿ := by
  have h := integral_iSup_integral_sub_mean_le (μ := μ) hN (fun i z => -f i z)
    (fun i => (hf i).neg) (b := b) fun i z => by rw [abs_neg]; exact hf' i z
  simp only [empiricalRademacherComplexity_without_abs_neg N f] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine iSup_congr fun i => ?_
  rw [integral_neg, Finset.sum_neg_distrib, mul_neg]
  ring

end Countable

/-! ### Separable classes -/

section Separable

variable {ι 𝒳 Ω : Type*}

/-- A class `f : ι → 𝒳 → ℝ` is **separable** (pointwise sequentially separable) if there is a
countable set `D ⊆ ι` such that every `f i` is the pointwise limit of a sequence `f (u n)` with
`u n ∈ D`.  Countable classes and classes continuous in the index over a separable first
countable space (the hypothesis of FoML's `denseRestriction` API) are separable
(`IsSeparableClass.of_countable`, `IsSeparableClass.of_continuous`). -/
@[blueprint "def:tofoml-separable-class"
  (statement := /-- A class $F=\{f_i:i\in\iota\}$ of real functions on $\calX$ is
    \emph{separable} if there is a countable $D\subseteq\iota$ such that every $f_i$ is the
    pointwise limit of a sequence $(f_{u_n})_n$ with $u_n\in D$. Countable classes are
    separable, and so are classes with $\iota$ a separable first countable topological space
    and $i\mapsto f_i(x)$ continuous for every $x$. -/)]
def IsSeparableClass (f : ι → 𝒳 → ℝ) : Prop :=
  ∃ D : Set ι, D.Countable ∧ ∀ i, ∃ u : ℕ → ι, (∀ n, u n ∈ D) ∧
    ∀ x, Tendsto (fun n => f (u n) x) atTop (𝓝 (f i x))

/-- `e : ℕ → ι` is a **pointwise dense sequence** for the class `f`: every `f i` is the pointwise
limit of a sequence `f (e (v n))` of members of the enumerated subclass. -/
def IsPointwiseDenseSeq (f : ι → 𝒳 → ℝ) (e : ℕ → ι) : Prop :=
  ∀ i, ∃ v : ℕ → ℕ, ∀ x, Tendsto (fun n => f (e (v n)) x) atTop (𝓝 (f i x))

/-- A class with a pointwise dense sequence is separable. -/
theorem IsPointwiseDenseSeq.isSeparableClass {f : ι → 𝒳 → ℝ} {e : ℕ → ι}
    (he : IsPointwiseDenseSeq f e) : IsSeparableClass f :=
  ⟨Set.range e, Set.countable_range e, fun i => by
    obtain ⟨v, hv⟩ := he i
    exact ⟨fun n => e (v n), fun n => Set.mem_range_self _, hv⟩⟩

/-- A separable class over a nonempty index type has a pointwise dense sequence (an enumeration
of the countable dense subclass). -/
theorem IsSeparableClass.exists_pointwiseDenseSeq [Nonempty ι] {f : ι → 𝒳 → ℝ}
    (h : IsSeparableClass f) : ∃ e : ℕ → ι, IsPointwiseDenseSeq f e := by
  obtain ⟨D, hDc, hD⟩ := h
  have hne : D.Nonempty := by
    obtain ⟨u, hu, -⟩ := hD (Classical.arbitrary ι)
    exact ⟨u 0, hu 0⟩
  obtain ⟨e, he⟩ := hDc.exists_eq_range hne
  refine ⟨e, fun i => ?_⟩
  obtain ⟨u, hu, hlim⟩ := hD i
  have hu' : ∀ n, ∃ m, e m = u n := fun n => by
    have := hu n
    rw [he] at this
    exact this
  choose v hv using hu'
  refine ⟨v, fun x => ?_⟩
  have : (fun n => f (e (v n)) x) = fun n => f (u n) x := funext fun n => by rw [hv n]
  rw [this]
  exact hlim x

/-- A countable class is separable. -/
theorem IsSeparableClass.of_countable [Countable ι] (f : ι → 𝒳 → ℝ) : IsSeparableClass f :=
  ⟨Set.univ, Set.countable_univ, fun i =>
    ⟨fun _ => i, fun _ => Set.mem_univ _, fun _ => tendsto_const_nhds⟩⟩

/-- A class continuous in the index over a separable first countable space is separable (the
hypothesis of FoML's separable-class API, `denseRestriction`). -/
theorem IsSeparableClass.of_continuous [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    [FirstCountableTopology ι] (f : ι → 𝒳 → ℝ) (hf : ∀ x, Continuous fun i => f i x) :
    IsSeparableClass f := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  refine ⟨D, hDc, fun i => ?_⟩
  have hi : i ∈ closure D := by rw [hDd.closure_eq]; exact Set.mem_univ i
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hi
  exact ⟨u, hu, fun x => ((hf x).tendsto i).comp hlim⟩

/-- A real family every value of which is a limit of values along `e : ℕ → ι` has the same
supremum over `ι` as over `ℕ` (both suprema are `0` if the family is unbounded). -/
theorem Real.iSup_eq_iSup_comp_of_tendsto {Φ : ι → ℝ} {e : ℕ → ι}
    (h : ∀ i, ∃ v : ℕ → ℕ, Tendsto (fun n => Φ (e (v n))) atTop (𝓝 (Φ i))) :
    ⨆ i, Φ i = ⨆ n, Φ (e n) := by
  have hsub : Set.range (fun n => Φ (e n)) ⊆ Set.range Φ := by
    rintro _ ⟨n, rfl⟩; exact ⟨e n, rfl⟩
  have hcl : Set.range Φ ⊆ closure (Set.range fun n => Φ (e n)) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := h i
    exact mem_closure_of_tendsto hv (Eventually.of_forall fun n => ⟨v n, rfl⟩)
  have hcleq : closure (Set.range Φ) = closure (Set.range fun n => Φ (e n)) :=
    le_antisymm (closure_minimal hcl isClosed_closure) (closure_mono hsub)
  by_cases hbdd : BddAbove (Set.range Φ)
  · haveI : Nonempty ι := ⟨e 0⟩
    calc ⨆ i, Φ i = sSup (closure (Set.range Φ)) :=
          sSup_eq_closure_sSup (Set.range_nonempty Φ) hbdd
      _ = sSup (closure (Set.range fun n => Φ (e n))) := by rw [hcleq]
      _ = ⨆ n, Φ (e n) :=
          (sSup_eq_closure_sSup (Set.range_nonempty _) (hbdd.mono hsub)).symm
  · have hbdd' : ¬ BddAbove (Set.range fun n => Φ (e n)) := fun h' =>
      hbdd (bddAbove_closure.mp (hcleq ▸ bddAbove_closure.mpr h'))
    rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hbdd']

/-- **Suprema over a separable class are suprema over the dense sequence**: for a functional
`Φ` of the index which is continuous along pointwise convergent sequences of the class,
`⨆ i, Φ i = ⨆ n, Φ (e n)`. -/
@[blueprint "lem:tofoml-separable-sup"
  (statement := /-- Let $F=\{f_i\}$ be a class with a pointwise dense sequence
    $(f_{e_n})_n$ and let $\Phi\colon\iota\to\R$ be such that $\Phi(u_n)\to\Phi(i)$ whenever
    $f_{u_n}\to f_i$ pointwise. Then $\sup_{i\in\iota}\Phi(i)=\sup_n\Phi(e_n)$ (with the
    convention that both sides are $0$ if $\Phi$ is unbounded). In particular the empirical
    Rademacher complexities and the uniform deviations of a bounded separable class are those
    of the countable subclass $\{f_{e_n}\}$. -/)]
theorem IsPointwiseDenseSeq.iSup_eq {f : ι → 𝒳 → ℝ} {e : ℕ → ι} (he : IsPointwiseDenseSeq f e)
    {Φ : ι → ℝ}
    (hΦ : ∀ (i : ι) (u : ℕ → ι), (∀ x, Tendsto (fun n => f (u n) x) atTop (𝓝 (f i x))) →
      Tendsto (fun n => Φ (u n)) atTop (𝓝 (Φ i))) :
    ⨆ i, Φ i = ⨆ n, Φ (e n) :=
  Real.iSup_eq_iSup_comp_of_tendsto fun i => by
    obtain ⟨v, hv⟩ := he i
    exact ⟨v, hΦ i (fun n => e (v n)) hv⟩

/-- Pointwise convergence of a bounded measurable class implies convergence of the integrals
(dominated convergence). -/
theorem tendsto_integral_of_tendsto_pointwise [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ι → 𝒳 → ℝ} (X : Ω → 𝒳) (hf : ∀ i, Measurable (f i ∘ X)) {b : ℝ}
    (hf' : ∀ i x, |f i x| ≤ b) {i : ι} {u : ℕ → ι}
    (hu : ∀ x, Tendsto (fun n => f (u n) x) atTop (𝓝 (f i x))) :
    Tendsto (fun n => ∫ ω, f (u n) (X ω) ∂μ) atTop (𝓝 (∫ ω, f i (X ω) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => b)
    (fun n => (hf (u n)).aestronglyMeasurable) (integrable_const b)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hf' (u n) (X ω))
    (ae_of_all _ fun ω => hu (X ω))

variable {f : ι → 𝒳 → ℝ} {e : ℕ → ι} (he : IsPointwiseDenseSeq f e)
include he

/-- The one-sided empirical Rademacher complexity of a class with a pointwise dense sequence
`e` is that of the countable class `f ∘ e`. -/
theorem IsPointwiseDenseSeq.empiricalRademacherComplexity_without_abs_eq (N : ℕ)
    (S : Fin N → 𝒳) :
    empiricalRademacherComplexity_without_abs N f S =
      empiricalRademacherComplexity_without_abs N (fun n => f (e n)) S := by
  unfold empiricalRademacherComplexity_without_abs
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine he.iSup_eq fun i u hu => ?_
  exact (tendsto_finsetSum _ fun k _ => (hu (S k)).const_mul _).const_mul _

/-- The absolute empirical Rademacher complexity of a class with a pointwise dense sequence
`e` is that of the countable class `f ∘ e` (FoML's `empiricalRademacherComplexity_denseRestriction`
for separable classes). -/
theorem IsPointwiseDenseSeq.empiricalRademacherComplexity_eq (N : ℕ) (S : Fin N → 𝒳) :
    empiricalRademacherComplexity N f S = empiricalRademacherComplexity N (fun n => f (e n)) S := by
  unfold empiricalRademacherComplexity
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine he.iSup_eq fun i u hu => ?_
  exact ((tendsto_finsetSum _ fun k _ => (hu (S k)).const_mul _).const_mul _).abs

/-- The expected Rademacher complexity of a class with a pointwise dense sequence `e` is that
of the countable class `f ∘ e` (FoML's `rademacherComplexity_denseRestriction`). -/
theorem IsPointwiseDenseSeq.rademacherComplexity_eq [MeasurableSpace Ω] (N : ℕ) (μ : Measure Ω)
    (X : Ω → 𝒳) :
    rademacherComplexity N f μ X = rademacherComplexity N (fun n => f (e n)) μ X := by
  unfold rademacherComplexity
  exact integral_congr_ae (ae_of_all _ fun ω => he.empiricalRademacherComplexity_eq N (X ∘ ω))

/-- The uniform deviation of a bounded class with a pointwise dense sequence `e` is that of the
countable class `f ∘ e` (FoML's `uniformDeviation_denseRestriction`). -/
theorem IsPointwiseDenseSeq.uniformDeviation_eq [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (N : ℕ) {X : Ω → 𝒳} (hf : ∀ i, Measurable (f i ∘ X)) {b : ℝ}
    (hf' : ∀ i x, |f i x| ≤ b) (S : Fin N → 𝒳) :
    uniformDeviation N f μ X S = uniformDeviation N (fun n => f (e n)) μ X S := by
  unfold uniformDeviation
  refine he.iSup_eq fun i u hu => ?_
  exact (((tendsto_finsetSum _ fun k _ => hu (S k)).const_mul _).sub
    (tendsto_integral_of_tendsto_pointwise X hf hf' hu)).abs

/-- The one-sided deviation `sup_i (P f_i − P_N f_i)` of a bounded measurable class with a
pointwise dense sequence `e` is that of the countable class `f ∘ e`. -/
theorem IsPointwiseDenseSeq.iSup_integral_sub_mean_eq [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsFiniteMeasure μ] {N : ℕ} (hf : ∀ i, Measurable (f i)) {b : ℝ}
    (hf' : ∀ i x, |f i x| ≤ b) (ω : Fin N → 𝒳) :
    (⨆ i, (∫ x, f i x ∂μ - (N : ℝ)⁻¹ * ∑ k, f i (ω k))) =
      ⨆ n, (∫ x, f (e n) x ∂μ - (N : ℝ)⁻¹ * ∑ k, f (e n) (ω k)) := by
  refine he.iSup_eq fun i u hu => ?_
  exact (tendsto_integral_of_tendsto_pointwise id hf hf' hu).sub
    ((tendsto_finsetSum _ fun k _ => hu (ω k)).const_mul _)

/-- The one-sided deviation `sup_i (P_N f_i − P f_i)` of a bounded measurable class with a
pointwise dense sequence `e` is that of the countable class `f ∘ e`. -/
theorem IsPointwiseDenseSeq.iSup_mean_sub_integral_eq [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsFiniteMeasure μ] {N : ℕ} (hf : ∀ i, Measurable (f i)) {b : ℝ}
    (hf' : ∀ i x, |f i x| ≤ b) (ω : Fin N → 𝒳) :
    (⨆ i, ((N : ℝ)⁻¹ * ∑ k, f i (ω k) - ∫ x, f i x ∂μ)) =
      ⨆ n, ((N : ℝ)⁻¹ * ∑ k, f (e n) (ω k) - ∫ x, f (e n) x ∂μ) := by
  refine he.iSup_eq fun i u hu => ?_
  exact ((tendsto_finsetSum _ fun k _ => hu (ω k)).const_mul _).sub
    (tendsto_integral_of_tendsto_pointwise id hf hf' hu)

end Separable

/-! ### Symmetrization and tail bounds for separable classes -/

section SeparableBounds

variable {ι 𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ} {μ : Measure 𝒵} [IsProbabilityMeasure μ]
  {f : ι → 𝒵 → ℝ}

local notation "μⁿ" => Measure.pi (fun _ : Fin N => μ)

/-- The one-sided empirical Rademacher complexity of a separable class of measurable functions
is a measurable function of the sample. -/
theorem measurable_empiricalRademacherComplexity_without_abs_comp_of_separable [Nonempty ι]
    (hsep : IsSeparableClass f) (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω : Fin N → 𝒵 => empiricalRademacherComplexity_without_abs N f ω := by
  obtain ⟨e, he⟩ := hsep.exists_pointwiseDenseSeq
  have : (fun ω : Fin N → 𝒵 => empiricalRademacherComplexity_without_abs N f ω) =
      fun ω => empiricalRademacherComplexity_without_abs N (fun n => f (e n)) ω :=
    funext fun ω => he.empiricalRademacherComplexity_without_abs_eq N ω
  rw [this]
  exact measurable_empiricalRademacherComplexity_without_abs_comp _ fun n => hf (e n)

omit [IsProbabilityMeasure μ] in
/-- The one-sided deviation `sup_i (P f_i − P_N f_i)` of a bounded separable class of measurable
functions is a measurable function of the sample. -/
theorem measurable_iSup_integral_sub_mean_of_separable [Nonempty ι] [IsFiniteMeasure μ]
    (hsep : IsSeparableClass f) (hf : ∀ i, Measurable (f i)) {b : ℝ}
    (hf' : ∀ i x, |f i x| ≤ b) :
    Measurable fun ω : Fin N → 𝒵 => ⨆ i, (∫ x, f i x ∂μ - (N : ℝ)⁻¹ * ∑ k, f i (ω k)) := by
  obtain ⟨e, he⟩ := hsep.exists_pointwiseDenseSeq
  have : (fun ω : Fin N → 𝒵 => ⨆ i, (∫ x, f i x ∂μ - (N : ℝ)⁻¹ * ∑ k, f i (ω k))) =
      fun ω => ⨆ n, (∫ x, f (e n) x ∂μ - (N : ℝ)⁻¹ * ∑ k, f (e n) (ω k)) :=
    funext fun ω => he.iSup_integral_sub_mean_eq hf hf' ω
  rw [this]
  exact Measurable.iSup fun n => measurable_const.sub
    ((Finset.measurable_sum _ fun k _ => (hf (e n)).comp (measurable_pi_apply k)).const_mul _)

omit [IsProbabilityMeasure μ] in
/-- The one-sided deviation `sup_i (P_N f_i − P f_i)` of a bounded separable class of measurable
functions is a measurable function of the sample. -/
theorem measurable_iSup_mean_sub_integral_of_separable [Nonempty ι] [IsFiniteMeasure μ]
    (hsep : IsSeparableClass f) (hf : ∀ i, Measurable (f i)) {b : ℝ}
    (hf' : ∀ i x, |f i x| ≤ b) :
    Measurable fun ω : Fin N → 𝒵 => ⨆ i, ((N : ℝ)⁻¹ * ∑ k, f i (ω k) - ∫ x, f i x ∂μ) := by
  obtain ⟨e, he⟩ := hsep.exists_pointwiseDenseSeq
  have : (fun ω : Fin N → 𝒵 => ⨆ i, ((N : ℝ)⁻¹ * ∑ k, f i (ω k) - ∫ x, f i x ∂μ)) =
      fun ω => ⨆ n, ((N : ℝ)⁻¹ * ∑ k, f (e n) (ω k) - ∫ x, f (e n) x ∂μ) :=
    funext fun ω => he.iSup_mean_sub_integral_eq hf hf' ω
  rw [this]
  exact Measurable.iSup fun n =>
    ((Finset.measurable_sum _ fun k _ => (hf (e n)).comp (measurable_pi_apply k)).const_mul _).sub
      measurable_const

/-- **One-sided symmetrization for separable classes**: for `N ≥ 1` and a bounded separable
class of measurable functions over an arbitrary index type,
`𝔼 sup_i (P f_i − P_N f_i) ≤ 2 𝔼 \hatRad⁺_N(f)`. -/
@[blueprint "lem:tofoml-symmetrization"
  (statement := /-- Let $F=\{f_i:i\in\iota\}$ be a nonempty separable class of measurable
    functions on $\mathcal Z$ with $|f_i|\le b$, let $\mu\in\calP(\mathcal Z)$, $N\ge1$, and let
    $\omega_1,\dots,\omega_N\sim\mu$ be i.i.d. Then, in the one-sided convention,
    \[
      \E\sup_{i\in\iota}\bigl(\mu(f_i)-\tfrac1N\textstyle\sum_k f_i(\omega_k)\bigr)
        \le2\,\E\,\hatRad_N(F),\qquad
      \E\sup_{i\in\iota}\bigl(\tfrac1N\textstyle\sum_k f_i(\omega_k)-\mu(f_i)\bigr)
        \le2\,\E\,\hatRad_N(F).
    \]
    This is the one-sided form of FoML's symmetrization (`expectation\_le\_rademacher`,
    from `symmetrization\_equation`) with the countability of the class relaxed to
    separability: all suprema are computed on a pointwise dense sequence. -/)]
theorem integral_iSup_integral_sub_mean_le_of_separable [Nonempty ι] (hsep : IsSeparableClass f)
    (hN : 0 < N) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hf' : ∀ i z, |f i z| ≤ b) :
    ∫ ω, (⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))) ∂μⁿ ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂μⁿ := by
  obtain ⟨e, he⟩ := hsep.exists_pointwiseDenseSeq
  calc ∫ ω, (⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))) ∂μⁿ
      = ∫ ω, (⨆ n, (∫ z, f (e n) z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f (e n) (ω k))) ∂μⁿ :=
        integral_congr_ae (ae_of_all _ fun ω => he.iSup_integral_sub_mean_eq hf hf' ω)
    _ ≤ 2 * ∫ ω, empiricalRademacherComplexity_without_abs N (fun n => f (e n)) ω ∂μⁿ :=
        integral_iSup_integral_sub_mean_le hN (fun n => f (e n)) (fun n => hf (e n))
          fun n z => hf' (e n) z
    _ = 2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂μⁿ := by
        congr 1
        exact integral_congr_ae (ae_of_all _ fun ω =>
          (he.empiricalRademacherComplexity_without_abs_eq N ω).symm)

/-- **One-sided symmetrization for separable classes**, the other sign:
`𝔼 sup_i (P_N f_i − P f_i) ≤ 2 𝔼 \hatRad⁺_N(f)`. -/
theorem integral_iSup_mean_sub_integral_le_of_separable [Nonempty ι] (hsep : IsSeparableClass f)
    (hN : 0 < N) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hf' : ∀ i z, |f i z| ≤ b) :
    ∫ ω, (⨆ i, ((N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k) - ∫ z, f i z ∂μ)) ∂μⁿ ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂μⁿ := by
  obtain ⟨e, he⟩ := hsep.exists_pointwiseDenseSeq
  calc ∫ ω, (⨆ i, ((N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k) - ∫ z, f i z ∂μ)) ∂μⁿ
      = ∫ ω, (⨆ n, ((N : ℝ)⁻¹ * ∑ k : Fin N, f (e n) (ω k) - ∫ z, f (e n) z ∂μ)) ∂μⁿ :=
        integral_congr_ae (ae_of_all _ fun ω => he.iSup_mean_sub_integral_eq hf hf' ω)
    _ ≤ 2 * ∫ ω, empiricalRademacherComplexity_without_abs N (fun n => f (e n)) ω ∂μⁿ :=
        integral_iSup_mean_sub_integral_le hN (fun n => f (e n)) (fun n => hf (e n))
          fun n z => hf' (e n) z
    _ = 2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂μⁿ := by
        congr 1
        exact integral_congr_ae (ae_of_all _ fun ω =>
          (he.empiricalRademacherComplexity_without_abs_eq N ω).symm)

/-- The integral of a function bounded by `b` against a probability measure is bounded by
`b`. -/
theorem abs_integral_le_of_abs_le {g : 𝒵 → ℝ} {b : ℝ} (hg : ∀ z, |g z| ≤ b) :
    |∫ z, g z ∂μ| ≤ b := by
  have h : ‖∫ z, g z ∂μ‖ ≤ b * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hg z)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- The exponent of McDiarmid's inequality with bounded differences `2b/N` at level `ε` is
`−N ε²/(2b²)`. -/
theorem neg_two_mul_sq_div_mul_sq_eq {b ε : ℝ} (hb : 0 < b) (hN : 0 < N) :
    -2 * ε ^ 2 / (N * (2 * b / N) ^ 2) = -(N : ℝ) * ε ^ 2 / (2 * b ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  field_simp

/-- **One-sided uniform deviation tail bound for separable classes.** For a bounded separable
class of measurable functions over an arbitrary index type, with probability at most
`exp(−N ε²/(2b²))` the one-sided deviation `sup_i (P f_i − P_N f_i)` exceeds
`2 𝔼 \hatRad⁺_N(f) + ε` (symmetrization and McDiarmid's inequality with bounded differences
`2b/N`). -/
@[blueprint "lem:tofoml-tail-bound-one-sided"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:tofoml-symmetrization} with $b>0$,
    for every $\varepsilon\ge0$,
    \[
      \Prob\Bigl(\sup_{i\in\iota}\bigl(\mu(f_i)-\tfrac1N\textstyle\sum_kf_i(\omega_k)\bigr)
        \ge2\,\E\,\hatRad_N(F)+\varepsilon\Bigr)\le\exp\Bigl(-\frac{N\varepsilon^2}{2b^2}\Bigr),
    \]
    and the same for $\sup_i(\frac1N\sum_kf_i(\omega_k)-\mu(f_i))$. The one-sided deviation
    is measurable (as a supremum over the dense sequence) and has bounded differences
    $2b/N$, so McDiarmid's inequality (Lemma~\ref{lem:tofoml-mcdiarmid}) applies. -/)]
theorem iSup_integral_sub_mean_tail_bound_of_separable [Nonempty ι] [Nonempty 𝒵]
    (hsep : IsSeparableClass f) (hN : 0 < N) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hb : 0 < b)
    (hf' : ∀ i z, |f i z| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    (μⁿ {ω | 2 * (∫ ω', empiricalRademacherComplexity_without_abs N f ω' ∂μⁿ) + ε ≤
      ⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))}).toReal ≤
        Real.exp (-(N : ℝ) * ε ^ 2 / (2 * b ^ 2)) := by
  set G : (Fin N → 𝒵) → ℝ :=
    fun ω => ⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k)) with hG
  have hGm : Measurable G := measurable_iSup_integral_sub_mean_of_separable hsep hf hf'
  have hdiff : ∀ (j : Fin N) (ω : Fin N → 𝒵) (z : 𝒵),
      |G ω - G (Function.update ω j z)| ≤ 2 * b / N := fun j ω z =>
    abs_iSup_const_sub_mean_update_le f hf' (c := fun i => ∫ z, f i z ∂μ)
      (fun i => abs_integral_le_of_abs_le (hf' i)) j ω z
  have hmc := measure_sub_integral_ge_le_of_bounded_difference (μ := μ) hGm
    (c := 2 * b / N) (by positivity) hdiff hε hN
  rw [neg_two_mul_sq_div_mul_sq_eq hb hN] at hmc
  refine le_trans ?_ hmc
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq] at hω ⊢
  have h := integral_iSup_integral_sub_mean_le_of_separable (μ := μ) hsep hN hf hf'
  change 2 * (∫ ω', empiricalRademacherComplexity_without_abs N f ω' ∂μⁿ) + ε ≤ G ω at hω
  linarith

/-- **One-sided uniform deviation tail bound for separable classes**, the other sign. -/
theorem iSup_mean_sub_integral_tail_bound_of_separable [Nonempty ι] [Nonempty 𝒵]
    (hsep : IsSeparableClass f) (hN : 0 < N) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hb : 0 < b)
    (hf' : ∀ i z, |f i z| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    (μⁿ {ω | 2 * (∫ ω', empiricalRademacherComplexity_without_abs N f ω' ∂μⁿ) + ε ≤
      ⨆ i, ((N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k) - ∫ z, f i z ∂μ)}).toReal ≤
        Real.exp (-(N : ℝ) * ε ^ 2 / (2 * b ^ 2)) := by
  set G : (Fin N → 𝒵) → ℝ :=
    fun ω => ⨆ i, ((N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k) - ∫ z, f i z ∂μ) with hG
  have hGm : Measurable G := measurable_iSup_mean_sub_integral_of_separable hsep hf hf'
  have hdiff : ∀ (j : Fin N) (ω : Fin N → 𝒵) (z : 𝒵),
      |G ω - G (Function.update ω j z)| ≤ 2 * b / N := fun j ω z =>
    abs_iSup_mean_sub_const_update_le f hf' (c := fun i => ∫ z, f i z ∂μ)
      (fun i => abs_integral_le_of_abs_le (hf' i)) j ω z
  have hmc := measure_sub_integral_ge_le_of_bounded_difference (μ := μ) hGm
    (c := 2 * b / N) (by positivity) hdiff hε hN
  rw [neg_two_mul_sq_div_mul_sq_eq hb hN] at hmc
  refine le_trans ?_ hmc
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq] at hω ⊢
  have h := integral_iSup_mean_sub_integral_le_of_separable (μ := μ) hsep hN hf hf'
  change 2 * (∫ ω', empiricalRademacherComplexity_without_abs N f ω' ∂μⁿ) + ε ≤ G ω at hω
  linarith

/-- The one-sided tail bound for a countable class (the countable case of
`iSup_integral_sub_mean_tail_bound_of_separable`). -/
theorem iSup_integral_sub_mean_tail_bound_of_countable [Nonempty ι] [Countable ι] [Nonempty 𝒵]
    (hN : 0 < N) (hf : ∀ i, Measurable (f i)) {b : ℝ} (hb : 0 < b)
    (hf' : ∀ i z, |f i z| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    (μⁿ {ω | 2 * (∫ ω', empiricalRademacherComplexity_without_abs N f ω' ∂μⁿ) + ε ≤
      ⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))}).toReal ≤
        Real.exp (-(N : ℝ) * ε ^ 2 / (2 * b ^ 2)) :=
  iSup_integral_sub_mean_tail_bound_of_separable (IsSeparableClass.of_countable f) hN hf hb hf' hε

/-- The one-sided tail bound for a class continuous in the index over a separable first
countable space (the topological case of `iSup_integral_sub_mean_tail_bound_of_separable`). -/
theorem iSup_integral_sub_mean_tail_bound_of_continuous [Nonempty ι] [TopologicalSpace ι]
    [TopologicalSpace.SeparableSpace ι] [FirstCountableTopology ι] [Nonempty 𝒵]
    (hcont : ∀ z, Continuous fun i => f i z) (hN : 0 < N) (hf : ∀ i, Measurable (f i)) {b : ℝ}
    (hb : 0 < b) (hf' : ∀ i z, |f i z| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    (μⁿ {ω | 2 * (∫ ω', empiricalRademacherComplexity_without_abs N f ω' ∂μⁿ) + ε ≤
      ⨆ i, (∫ z, f i z ∂μ - (N : ℝ)⁻¹ * ∑ k : Fin N, f i (ω k))}).toReal ≤
        Real.exp (-(N : ℝ) * ε ^ 2 / (2 * b ^ 2)) :=
  iSup_integral_sub_mean_tail_bound_of_separable (IsSeparableClass.of_continuous f hcont) hN hf
    hb hf' hε

end SeparableBounds

/-! ### FoML's absolute tail bound for separable classes -/

section AbsoluteBound

variable {ι 𝒳 Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {n : ℕ} {μ : Measure Ω}
  {f : ι → 𝒳 → ℝ}

local notation "μⁿ" => Measure.pi (fun _ : Fin n => μ)

/-- **FoML's uniform deviation tail bound for separable classes** (arbitrary index type):
`P(UD_n(f) ≥ 2 \Rad_n(f) + ε) ≤ exp(−ε² n/(2b²))` for a bounded separable class of measurable
functions.  This is FoML's `uniform_deviation_tail_bound_separable_of_pos` with the
topological hypotheses (`SeparableSpace`, `FirstCountableTopology`, continuity in the index)
replaced by `IsSeparableClass f`; the proof reduces to the countable case
`uniform_deviation_tail_bound_countable_of_pos` along a pointwise dense sequence. -/
@[blueprint "lem:tofoml-tail-bound"
  (statement := /-- Let $F=\{f_i:i\in\iota\}$ be a nonempty separable class of measurable
    functions on $\calX$ with $|f_i|\le b$, $b>0$, let $X\colon\Omega\to\calX$ be measurable,
    $\mu\in\calP(\Omega)$ and $\omega_1,\dots,\omega_n\sim\mu$ i.i.d. Then for every
    $\varepsilon\ge0$,
    \[
      \Prob\Bigl(\sup_{i\in\iota}\Bigl|\tfrac1n\textstyle\sum_kf_i(X(\omega_k))
        -\E f_i(X)\Bigr|\ge2\,\Rad_n(F)+\varepsilon\Bigr)
        \le\exp\Bigl(-\frac{n\varepsilon^2}{2b^2}\Bigr).
    \]
    This is FoML's `uniform\_deviation\_tail\_bound\_separable\_of\_pos` with its topological
    hypotheses replaced by the separability of the class. -/)]
theorem uniform_deviation_tail_bound_of_separable [Nonempty 𝒳] [Nonempty ι]
    [IsProbabilityMeasure μ] (hsep : IsSeparableClass f) (hf : ∀ i, Measurable (f i))
    {X : Ω → 𝒳} (hX : Measurable X) {b : ℝ} (hb : 0 < b) (hf' : ∀ i x, |f i x| ≤ b) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (μⁿ {S | 2 * rademacherComplexity n f μ X + ε ≤ uniformDeviation n f μ X (X ∘ S)}).toReal ≤
      Real.exp (-ε ^ 2 * n / (2 * b ^ 2)) := by
  obtain ⟨e, he⟩ := hsep.exists_pointwiseDenseSeq
  have hfX : ∀ i, Measurable (f i ∘ X) := fun i => (hf i).comp hX
  have hset : {S : Fin n → Ω | 2 * rademacherComplexity n f μ X + ε ≤
      uniformDeviation n f μ X (X ∘ S)} =
      {S | 2 * rademacherComplexity n (fun m => f (e m)) μ X + ε ≤
        uniformDeviation n (fun m => f (e m)) μ X (X ∘ S)} := by
    ext S
    simp only [Set.mem_setOf_eq]
    rw [he.rademacherComplexity_eq n μ X, he.uniformDeviation_eq n hfX hf' (X ∘ S)]
  rw [hset]
  exact uniform_deviation_tail_bound_countable_of_pos (μ := μ) (fun m => f (e m))
    (fun m => hf (e m)) X hX hb (fun m x => hf' (e m) x) hε

/-- FoML's separable-class tail bound (`uniform_deviation_tail_bound_separable_of_pos`),
recovered from `uniform_deviation_tail_bound_of_separable`. -/
theorem uniform_deviation_tail_bound_of_continuous [Nonempty 𝒳] [Nonempty ι]
    [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] [FirstCountableTopology ι]
    [IsProbabilityMeasure μ] (hcont : ∀ x, Continuous fun i => f i x)
    (hf : ∀ i, Measurable (f i)) {X : Ω → 𝒳} (hX : Measurable X) {b : ℝ} (hb : 0 < b)
    (hf' : ∀ i x, |f i x| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    (μⁿ {S | 2 * rademacherComplexity n f μ X + ε ≤ uniformDeviation n f μ X (X ∘ S)}).toReal ≤
      Real.exp (-ε ^ 2 * n / (2 * b ^ 2)) :=
  uniform_deviation_tail_bound_of_separable (IsSeparableClass.of_continuous f hcont) hf hX hb
    hf' hε

end AbsoluteBound
