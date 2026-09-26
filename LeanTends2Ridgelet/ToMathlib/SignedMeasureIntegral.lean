import Mathlib
import Architect

/-!
# Integral of a real function against a signed measure

Mathlib integrates against vector measures through a pairing
(`MeasureTheory.VectorMeasure.integral`, notation `∫ᵛ`), whose API is still thin. For finite
signed measures the elementary definition through the Jordan decomposition,
`∫ f dγ := ∫ f dγ⁺ − ∫ f dγ⁻`, is all the project needs: the synthesis of a coefficient measure,
`(Sγ)(x) = ∫ φ_z(x) γ(dz)`, and the quadratic functional of the regularization limit. The lemmas
below are candidates for Mathlib.
-/

namespace MeasureTheory

open scoped ENNReal BoundedContinuousFunction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-! ### Push-forwards of signed measures -/

/-- The signed measure of a push-forward is the push-forward of the signed measure. -/
theorem Measure.toSignedMeasure_map (μ : Measure α) [IsFiniteMeasure μ] {φ : α → β}
    (hφ : Measurable φ) : (μ.map φ).toSignedMeasure = μ.toSignedMeasure.map φ := by
  refine VectorMeasure.ext fun A hA => ?_
  rw [VectorMeasure.map_apply _ hφ hA, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable (hφ hA), measureReal_def, measureReal_def,
    Measure.map_apply hφ hA]

/-- The push-forward of a difference of signed measures. -/
theorem SignedMeasure.map_sub (v w : SignedMeasure α) (φ : α → β) :
    (v - w).map φ = v.map φ - w.map φ := by
  by_cases hφ : Measurable φ
  · refine VectorMeasure.ext fun A hA => ?_
    rw [VectorMeasure.map_apply _ hφ hA, sub_apply, sub_apply, VectorMeasure.map_apply _ hφ hA,
      VectorMeasure.map_apply _ hφ hA]
  · simp [VectorMeasure.map_not_measurable _ hφ]

namespace SignedMeasure

/-- The integral of a real function against a signed measure, through its Jordan decomposition:
`∫ f dγ = ∫ f dγ⁺ − ∫ f dγ⁻`. -/
@[blueprint "def:signed-integral"
  (statement := /-- For a finite signed measure $\gamma=\gamma^+-\gamma^-$ (Jordan
    decomposition) and $f$ integrable for $|\gamma|=\gamma^++\gamma^-$,
    $\int f\,\dd\gamma:=\int f\,\dd\gamma^+-\int f\,\dd\gamma^-$. -/)]
noncomputable def integral (γ : SignedMeasure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x ∂γ.toJordanDecomposition.posPart - ∫ x, f x ∂γ.toJordanDecomposition.negPart

/-- The total mass `‖γ‖_ℳ = |γ|(α)` of a signed measure, as a real number. -/
@[blueprint "def:mass-norm"
  (statement := /-- The total mass of a finite signed measure is
    $\|\gamma\|_{\calM}:=|\gamma|(Z)=\gamma^+(Z)+\gamma^-(Z)$; it equals $2\|\gamma\|_{TV}$ for the
    convention $\|\gamma\|_{TV}=\sup_A|\gamma(A)|$ when $\gamma(Z)=0$. -/)]
noncomputable def massNorm (γ : SignedMeasure α) : ℝ :=
  γ.totalVariation.real Set.univ

theorem integral_def (γ : SignedMeasure α) (f : α → ℝ) :
    γ.integral f = ∫ x, f x ∂γ.toJordanDecomposition.posPart -
      ∫ x, f x ∂γ.toJordanDecomposition.negPart := rfl

theorem massNorm_nonneg (γ : SignedMeasure α) : 0 ≤ γ.massNorm := by
  unfold massNorm; positivity

/-! ### Basic properties of the signed integral -/

instance instIsFiniteMeasureTotalVariation (γ : SignedMeasure α) :
    IsFiniteMeasure γ.totalVariation := by
  unfold totalVariation; infer_instance

/-- Integrability for the total variation is integrability for both Jordan parts. -/
theorem integrable_totalVariation_iff (γ : SignedMeasure α) {f : α → ℝ} :
    Integrable f γ.totalVariation ↔
      Integrable f γ.toJordanDecomposition.posPart ∧
        Integrable f γ.toJordanDecomposition.negPart := by
  unfold totalVariation; exact integrable_add_measure

theorem integral_zero (γ : SignedMeasure α) : γ.integral (0 : α → ℝ) = 0 := by
  simp [integral]

theorem integral_add (γ : SignedMeasure α) {f g : α → ℝ} (hf : Integrable f γ.totalVariation)
    (hg : Integrable g γ.totalVariation) : γ.integral (f + g) = γ.integral f + γ.integral g := by
  rw [integrable_totalVariation_iff] at hf hg
  simp only [integral, Pi.add_apply, MeasureTheory.integral_add hf.1 hg.1,
    MeasureTheory.integral_add hf.2 hg.2]
  ring

theorem integral_smul (γ : SignedMeasure α) (c : ℝ) (f : α → ℝ) :
    γ.integral (c • f) = c * γ.integral f := by
  simp only [integral, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

theorem integral_neg (γ : SignedMeasure α) (f : α → ℝ) : γ.integral (-f) = -γ.integral f := by
  simp only [integral, Pi.neg_apply, MeasureTheory.integral_neg]
  ring

theorem integral_sub (γ : SignedMeasure α) {f g : α → ℝ} (hf : Integrable f γ.totalVariation)
    (hg : Integrable g γ.totalVariation) : γ.integral (f - g) = γ.integral f - γ.integral g := by
  rw [sub_eq_add_neg, integral_add γ hf hg.neg, integral_neg, sub_eq_add_neg]

/-- The Jordan positive part of `μ₁ - μ₂` is at most `μ₁`. -/
theorem posPart_le_of_eq_sub {γ : SignedMeasure α} {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (hγ : γ = μ₁.toSignedMeasure - μ₂.toSignedMeasure) :
    γ.toJordanDecomposition.posPart ≤ μ₁ := by
  obtain ⟨i, hi₁, hi₂, -, hpos, -⟩ := γ.toJordanDecomposition_spec
  rw [Measure.le_iff]
  intro s hs
  rw [hpos, ← ENNReal.ofReal_toReal (measure_ne_top _ s), ← measureReal_def,
    toMeasureOfZeroLE_real_apply _ hi₂ hi₁ hs, hγ, Measure.toSignedMeasure_sub_apply (hi₁.inter hs),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₁ s), ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  have := measureReal_nonneg (μ := μ₂) (s := i ∩ s)
  have := measureReal_mono (μ := μ₁) (Set.inter_subset_right (s := i) (t := s))
  linarith

/-- The Jordan negative part of `μ₁ - μ₂` is at most `μ₂`. -/
theorem negPart_le_of_eq_sub {γ : SignedMeasure α} {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (hγ : γ = μ₁.toSignedMeasure - μ₂.toSignedMeasure) :
    γ.toJordanDecomposition.negPart ≤ μ₂ := by
  have h : -γ = μ₂.toSignedMeasure - μ₁.toSignedMeasure := by rw [hγ]; abel
  have := posPart_le_of_eq_sub h
  rwa [toJordanDecomposition_neg, JordanDecomposition.neg_posPart] at this

/-- Integrability for `μ₁` and `μ₂` gives integrability for the total variation of `μ₁ - μ₂`. -/
theorem integrable_totalVariation_of_eq_sub {γ : SignedMeasure α} {μ₁ μ₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (hγ : γ = μ₁.toSignedMeasure - μ₂.toSignedMeasure)
    {f : α → ℝ} (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    Integrable f γ.totalVariation :=
  (integrable_totalVariation_iff γ).2
    ⟨h₁.mono_measure (posPart_le_of_eq_sub hγ), h₂.mono_measure (negPart_le_of_eq_sub hγ)⟩

/-- The integral against `μ₁ - μ₂` is the difference of the integrals. -/
@[blueprint "lem:signed-integral-sub"
  (statement := /-- If $\gamma=\mu_1-\mu_2$ with $\mu_1,\mu_2$ finite measures and $f$ is
    integrable for $\mu_1$ and $\mu_2$, then
    $\int f\,\dd\gamma=\int f\,\dd\mu_1-\int f\,\dd\mu_2$. -/)]
theorem integral_eq_of_eq_sub {γ : SignedMeasure α} {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (hγ : γ = μ₁.toSignedMeasure - μ₂.toSignedMeasure) {f : α → ℝ}
    (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    γ.integral f = ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ := by
  /-- Step 1: `γ⁺ + μ₂ = γ⁻ + μ₁` as (finite) measures. -/
  have hmeas : γ.toJordanDecomposition.posPart + μ₂ = γ.toJordanDecomposition.negPart + μ₁ := by
    ext s hs
    have h := congrArg (fun m : SignedMeasure α => m s)
      (γ.toSignedMeasure_toJordanDecomposition.trans hγ)
    simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs,
      measureReal_def] at h
    simp only [Measure.add_apply]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    linarith
  /-- Step 2: integrate `f` against both sides and rearrange. -/
  have hp := h₁.mono_measure (posPart_le_of_eq_sub hγ)
  have hn := h₂.mono_measure (negPart_le_of_eq_sub hγ)
  have h := congrArg (fun m : Measure α => ∫ x, f x ∂m) hmeas
  simp only [integral_add_measure hp h₂, integral_add_measure hn h₁] at h
  rw [integral]
  linarith

/-- The integral against the signed measure associated to a finite measure. -/
theorem integral_toSignedMeasure (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) : μ.toSignedMeasure.integral f = ∫ x, f x ∂μ := by
  rw [integral_eq_of_eq_sub (μ₁ := μ) (μ₂ := 0) (by simp), integral_zero_measure, sub_zero]
  · exact hf
  · exact integrable_zero_measure

/-- The integral against `h ν` is the integral of `g h` against `ν`. -/
@[blueprint "lem:signed-integral-withDensity"
  (statement := /-- For $h\in L^1(\nu)$ and $g$ measurable with $gh\in L^1(\nu)$,
    $\int g\,\dd(h\nu)=\int gh\,\dd\nu$. -/)]
theorem integral_withDensityᵥ {ν : Measure α} {h : α → ℝ} (hh : Integrable h ν) {g : α → ℝ}
    (hg : AEStronglyMeasurable g ν) (hgh : Integrable (fun x => g x * h x) ν) :
    SignedMeasure.integral (ν.withDensityᵥ h) g = ∫ x, g x * h x ∂ν := by
  have hh' : AEMeasurable (fun x => (h x).toNNReal) ν :=
    hh.1.aemeasurable.real_toNNReal
  have hh'' : AEMeasurable (fun x => (-h x).toNNReal) ν :=
    hh.neg.1.aemeasurable.real_toNNReal
  have hpos : Integrable (fun x => (h x).toNNReal • g x) ν := by
    refine hgh.mono ((hh'.coe_nnreal_real.aestronglyMeasurable).smul hg) (ae_of_all _ fun x => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rw [mul_comm, abs_of_nonneg (le_max_right (h x) 0)]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hneg : Integrable (fun x => (-h x).toNNReal • g x) ν := by
    refine hgh.mono ((hh''.coe_nnreal_real.aestronglyMeasurable).smul hg) (ae_of_all _ fun x => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rw [mul_comm, abs_of_nonneg (le_max_right (-h x) 0)]
    gcongr
    exact max_le (neg_le_abs _) (abs_nonneg _)
  haveI := isFiniteMeasure_withDensity_ofReal hh.2
  haveI := isFiniteMeasure_withDensity_ofReal hh.neg.2
  have e₁ : (fun x => ENNReal.ofReal (h x)) = fun x => ((h x).toNNReal : ℝ≥0∞) := rfl
  have e₂ : (fun x => ENNReal.ofReal (-h x)) = fun x => ((-h x).toNNReal : ℝ≥0∞) := rfl
  rw [integral_eq_of_eq_sub (withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hh)]
  · rw [e₁, e₂, integral_withDensity_eq_integral_smul₀ hh',
      integral_withDensity_eq_integral_smul₀ hh'', ← MeasureTheory.integral_sub hpos hneg]
    congr 1
    ext x
    simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul]
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  · rw [e₁]; exact (integrable_withDensity_iff_integrable_smul₀ hh').2 hpos
  · rw [e₂]; exact (integrable_withDensity_iff_integrable_smul₀ hh'').2 hneg

/-- Bounded continuous functions are integrable for the total variation of a signed measure. -/
theorem _root_.BoundedContinuousFunction.integrable_totalVariation [TopologicalSpace α]
    [OpensMeasurableSpace α] (γ : SignedMeasure α) (g : BoundedContinuousFunction α ℝ) :
    Integrable g γ.totalVariation :=
  BoundedContinuousFunction.integrable _ g

/-- A finite signed measure on a space with `HasOuterApproxClosed` (e.g. a metrizable space) is
determined by its integrals of bounded continuous functions. -/
@[blueprint "lem:signed-ext-bounded-continuous"
  (statement := /-- On a metrizable space, two finite signed measures with the same integrals
    $\int g\,\dd\gamma=\int g\,\dd\gamma'$ for every $g\in C_b$ are equal. -/)]
theorem ext_of_forall_integral_eq [TopologicalSpace α] [HasOuterApproxClosed α] [BorelSpace α]
    {γ γ' : SignedMeasure α}
    (h : ∀ g : BoundedContinuousFunction α ℝ, γ.integral g = γ'.integral g) : γ = γ' := by
  /-- Step 1: the finite measures `γ⁺ + γ'⁻` and `γ'⁺ + γ⁻` have the same integrals of bounded
  continuous functions, hence are equal. -/
  have hmeas : γ.toJordanDecomposition.posPart + γ'.toJordanDecomposition.negPart =
      γ'.toJordanDecomposition.posPart + γ.toJordanDecomposition.negPart := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_add_measure (BoundedContinuousFunction.integrable _ g)
      (BoundedContinuousFunction.integrable _ g),
      integral_add_measure (BoundedContinuousFunction.integrable _ g)
      (BoundedContinuousFunction.integrable _ g)]
    have := h g
    simp only [integral] at this
    linarith
  /-- Step 2: evaluate on a measurable set. -/
  ext s hs
  have h₁ := congrArg (fun m : SignedMeasure α => m s) γ.toSignedMeasure_toJordanDecomposition
  have h₂ := congrArg (fun m : SignedMeasure α => m s) γ'.toSignedMeasure_toJordanDecomposition
  simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs,
    measureReal_def] at h₁ h₂
  have h₃ := congrArg (fun m : Measure α => (m s).toReal) hmeas
  simp only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₃
  linarith


/-! ### The total mass, linearity in the measure, push-forwards -/

variable (γ : SignedMeasure α)

/-- `‖γ‖_ℳ = γ⁺(univ) + γ⁻(univ)`. -/
theorem massNorm_eq_add : γ.massNorm = γ.toJordanDecomposition.posPart.real Set.univ +
    γ.toJordanDecomposition.negPart.real Set.univ := by
  unfold massNorm totalVariation
  exact measureReal_add_apply

/-- `|γ|(univ) = ofReal ‖γ‖_ℳ`. -/
theorem totalVariation_univ_eq : γ.totalVariation Set.univ = ENNReal.ofReal γ.massNorm := by
  rw [massNorm, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The Jordan decomposition as a difference of signed measures. -/
theorem eq_toSignedMeasure_sub : γ = γ.toJordanDecomposition.posPart.toSignedMeasure -
    γ.toJordanDecomposition.negPart.toSignedMeasure :=
  γ.toSignedMeasure_toJordanDecomposition.symm

/-- `γ(A) = γ⁺(A) − γ⁻(A)` for measurable `A`. -/
theorem apply_eq_sub_real {A : Set α} (hA : MeasurableSet A) :
    γ A = γ.toJordanDecomposition.posPart.real A - γ.toJordanDecomposition.negPart.real A := by
  conv_lhs => rw [γ.eq_toSignedMeasure_sub]
  exact Measure.toSignedMeasure_sub_apply hA

/-- If `‖γ‖_ℳ = 0` then `γ = 0`. -/
theorem massNorm_pos_of_ne_zero {γ : SignedMeasure α} (hγ : γ ≠ 0) : 0 < γ.massNorm := by
  refine lt_of_le_of_ne (massNorm_nonneg γ) fun h0 => hγ ?_
  have hTV : γ.totalVariation Set.univ = 0 := by
    have h := h0.symm
    rw [massNorm, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top _ _)
  refine VectorMeasure.ext fun A _ => ?_
  rw [zero_apply]
  exact γ.null_of_totalVariation_zero (measure_mono_null (Set.subset_univ A) hTV)

variable {γ} {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- For a decomposition `γ = μ₁ − μ₂` into finite measures, `‖γ‖_ℳ ≤ μ₁(univ) + μ₂(univ)`. -/
theorem massNorm_le_of_eq_sub (h : γ = μ₁.toSignedMeasure - μ₂.toSignedMeasure) :
    γ.massNorm ≤ μ₁.real Set.univ + μ₂.real Set.univ := by
  rw [massNorm_eq_add]
  refine add_le_add ?_ ?_
  · exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_iff'.1 (posPart_le_of_eq_sub h) _)
  · exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_iff'.1 (negPart_le_of_eq_sub h) _)

variable (γ)

/-- `|∫ g dγ| ≤ C ‖γ‖_ℳ` when `|g| ≤ C`. -/
theorem abs_integral_le_massNorm {g : α → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) :
    |γ.integral g| ≤ C * γ.massNorm := by
  have h1 : ∀ (μ : Measure α) [IsFiniteMeasure μ], |∫ x, g x ∂μ| ≤ C * μ.real Set.univ :=
    fun μ _ => norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x => (Real.norm_eq_abs (g x)).trans_le (hg x))
  rw [integral_def, massNorm_eq_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add (h1 _) (h1 _))

/-- The sum of two signed measures as a difference of finite measures. -/
theorem add_eq_toSignedMeasure_sub (γ₁ γ₂ : SignedMeasure α) :
    γ₁ + γ₂ =
      (γ₁.toJordanDecomposition.posPart + γ₂.toJordanDecomposition.posPart).toSignedMeasure -
        (γ₁.toJordanDecomposition.negPart + γ₂.toJordanDecomposition.negPart).toSignedMeasure := by
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  calc γ₁ + γ₂ = (γ₁.toJordanDecomposition.posPart.toSignedMeasure -
        γ₁.toJordanDecomposition.negPart.toSignedMeasure) +
      (γ₂.toJordanDecomposition.posPart.toSignedMeasure -
        γ₂.toJordanDecomposition.negPart.toSignedMeasure) := by
        rw [← γ₁.eq_toSignedMeasure_sub, ← γ₂.eq_toSignedMeasure_sub]
    _ = _ := by abel

/-- Additivity of the integral in the signed measure, for `g` integrable against both total
variations. -/
theorem integral_add_measure (γ₁ γ₂ : SignedMeasure α) {g : α → ℝ}
    (h₁ : Integrable g γ₁.totalVariation) (h₂ : Integrable g γ₂.totalVariation) :
    SignedMeasure.integral (γ₁ + γ₂) g = γ₁.integral g + γ₂.integral g := by
  have hp₁ : Integrable g γ₁.toJordanDecomposition.posPart :=
    h₁.mono_measure (Measure.le_add_right le_rfl)
  have hn₁ : Integrable g γ₁.toJordanDecomposition.negPart :=
    h₁.mono_measure (Measure.le_add_left le_rfl)
  have hp₂ : Integrable g γ₂.toJordanDecomposition.posPart :=
    h₂.mono_measure (Measure.le_add_right le_rfl)
  have hn₂ : Integrable g γ₂.toJordanDecomposition.negPart :=
    h₂.mono_measure (Measure.le_add_left le_rfl)
  rw [integral_eq_of_eq_sub (add_eq_toSignedMeasure_sub γ₁ γ₂) (hp₁.add_measure hp₂)
    (hn₁.add_measure hn₂), MeasureTheory.integral_add_measure hp₁ hp₂,
    MeasureTheory.integral_add_measure hn₁ hn₂, integral_def, integral_def]
  ring

/-- Homogeneity of the integral in the signed measure. -/
theorem integral_smul_measure (c : ℝ) (g : α → ℝ) :
    SignedMeasure.integral (c • γ) g = c * γ.integral g := by
  rw [integral_def, integral_def, toJordanDecomposition_smul_real]
  rcases le_or_gt 0 c with hc | hc
  · rw [JordanDecomposition.real_smul_posPart_nonneg _ _ hc,
      JordanDecomposition.real_smul_negPart_nonneg _ _ hc, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hc,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [JordanDecomposition.real_smul_posPart_neg _ _ hc,
      JordanDecomposition.real_smul_negPart_neg _ _ hc, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
      Real.coe_toNNReal _ (neg_nonneg.mpr hc.le), smul_eq_mul, smul_eq_mul]
    ring

/-- Subadditivity of the total mass. -/
theorem massNorm_add_le (γ₁ γ₂ : SignedMeasure α) :
    (γ₁ + γ₂).massNorm ≤ γ₁.massNorm + γ₂.massNorm := by
  refine (massNorm_le_of_eq_sub (add_eq_toSignedMeasure_sub γ₁ γ₂)).trans (le_of_eq ?_)
  rw [massNorm_eq_add, massNorm_eq_add, measureReal_add_apply, measureReal_add_apply]
  ring

/-- Homogeneity of the total mass. -/
theorem massNorm_smul (c : ℝ) : (c • γ).massNorm = |c| * γ.massNorm := by
  rw [massNorm_eq_add, massNorm_eq_add, toJordanDecomposition_smul_real]
  rcases le_or_gt 0 c with hc | hc
  · rw [JordanDecomposition.real_smul_posPart_nonneg _ _ hc,
      JordanDecomposition.real_smul_negPart_nonneg _ _ hc, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hc, abs_of_nonneg hc]
    ring
  · rw [JordanDecomposition.real_smul_posPart_neg _ _ hc,
      JordanDecomposition.real_smul_negPart_neg _ _ hc, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (neg_nonneg.mpr hc.le), abs_of_neg hc]
    ring

/-- The total mass of the zero measure. -/
theorem massNorm_zero : (0 : SignedMeasure α).massNorm = 0 := by
  rw [massNorm, totalVariation_zero]
  simp

/-- The integral against a push-forward: `∫ g d(φ_* γ) = ∫ g ∘ φ dγ` for measurable `φ`, `g`
with `g ∘ φ` integrable against `|γ|`. -/
theorem integral_map {φ : α → β} (hφ : Measurable φ) {g : β → ℝ} (hg : Measurable g)
    (hint : Integrable (fun x => g (φ x)) γ.totalVariation) :
    SignedMeasure.integral (γ.map φ) g = γ.integral fun x => g (φ x) := by
  have hp : Integrable (fun x => g (φ x)) γ.toJordanDecomposition.posPart :=
    hint.mono_measure (Measure.le_add_right le_rfl)
  have hn : Integrable (fun x => g (φ x)) γ.toJordanDecomposition.negPart :=
    hint.mono_measure (Measure.le_add_left le_rfl)
  have h : γ.map φ = (γ.toJordanDecomposition.posPart.map φ).toSignedMeasure -
      (γ.toJordanDecomposition.negPart.map φ).toSignedMeasure := by
    rw [Measure.toSignedMeasure_map _ hφ, Measure.toSignedMeasure_map _ hφ, ← map_sub,
      ← γ.eq_toSignedMeasure_sub]
  rw [integral_eq_of_eq_sub h
      ((integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable).2 hp)
      ((integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable).2 hn),
    MeasureTheory.integral_map hφ.aemeasurable hg.aestronglyMeasurable,
    MeasureTheory.integral_map hφ.aemeasurable hg.aestronglyMeasurable, integral_def]

/-- Linearity of the integral in the signed measure: `∫ g d(γ₁ − γ₂) = ∫ g dγ₁ − ∫ g dγ₂`, for
`g` integrable against both total variations. -/
theorem integral_sub_measure (γ₁ γ₂ : SignedMeasure α) {g : α → ℝ}
    (h₁ : Integrable g γ₁.totalVariation) (h₂ : Integrable g γ₂.totalVariation) :
    SignedMeasure.integral (γ₁ - γ₂) g = γ₁.integral g - γ₂.integral g := by
  have h₂' : Integrable g (-γ₂).totalVariation := by rwa [totalVariation_neg]
  rw [sub_eq_add_neg, integral_add_measure γ₁ (-γ₂) h₁ h₂', ← neg_one_smul ℝ γ₂,
    integral_smul_measure]
  ring

end SignedMeasure

end MeasureTheory
