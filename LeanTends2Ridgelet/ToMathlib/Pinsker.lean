import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.SignedMeasureIntegral

/-!
# Total variation distance and Pinsker's inequality

The total variation distance `tvDist μ ν = sup_A |μ(A) - ν(A)|` (supremum over measurable sets,
without the factor `1/2` of some authors) and Pinsker's inequality
`tvDist ρ μ ≤ √(KL(ρ ‖ μ) / 2)` for probability measures, for Mathlib's Kullback–Leibler
divergence `InformationTheory.klDiv`.

* `tvDist`: the total variation distance of two measures, a real number (the convention of the
  paper: `‖ρ - μ‖_TV = sup_A |ρ(A) - μ(A)|`, so that Pinsker reads `‖ρ - μ‖_TV ≤ √(KL/2)`).
  It is meant for finite measures (`Measure.real` of an infinite set is `0`).
* `abs_integral_sub_integral_le_tvDist`: `|∫ g dμ - ∫ g dν| ≤ 2 C tvDist μ ν` for measurable
  `|g| ≤ C`, by the Hahn decomposition of the signed measure `μ - ν`.
* `two_mul_sq_sub_le_binaryKL`: the binary Pinsker inequality
  `2 (p - q)² ≤ p log(p/q) + (1 - p) log((1 - p)/(1 - q))`.
* `tvDist_le_sqrt_klDiv` (Pinsker): the proof restricts the divergence to a measurable set `A`
  and its complement by Jensen's inequality for the convex function `klFun` (the data
  processing inequality along the indicator of `A`), which reduces the bound to the binary case;
  `two_mul_tvDist_le_sqrt_add_klDiv` is Pinsker in both directions.
* Signed measures (`SignedMeasure.totalVariation`): the total variation norm `signedTV μ = ½|μ|(α)`
  of the paper and its bound through the Hahn decomposition (`signedTV_le`), the total variation
  of a signed measure with a density (`totalVariation_withDensityᵥ_real_univ`), the bound
  `∫ |dν₁/dμ − dν₂/dμ| dμ ≤ 2 tvDist ν₁ ν₂` for `μ = ν₁ + ν₂`
  (`integral_abs_toReal_rnDeriv_sub_le`), and the data processing inequality `tvDist_map_le`.
* `measureReal_inter_ge`: the union bound `P(s ∩ t) ≥ P(s) + P(t) − 1`.

This material belongs upstream (Mathlib, `Mathlib/InformationTheory/KullbackLeibler`).
-/

open MeasureTheory Real Set
open scoped ENNReal

/-- `ofReal a + ofReal (−a) = ofReal |a|`. -/
theorem ENNReal.ofReal_add_ofReal_neg (a : ℝ) :
    ENNReal.ofReal a + ENNReal.ofReal (-a) = ENNReal.ofReal |a| := by
  rcases le_total 0 a with h | h
  · rw [ENNReal.ofReal_of_nonpos (p := -a) (by linarith), add_zero, abs_of_nonneg h]
  · rw [ENNReal.ofReal_of_nonpos (p := a) h, zero_add, abs_of_nonpos h]

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-! ### Total variation distance -/

section TotalVariation

variable {μ ν : Measure α}

/-- The total variation distance `‖μ - ν‖_TV = sup_A |μ(A) - ν(A)|` of two measures, the supremum
over measurable sets `A` of `|μ.real A - ν.real A|`. The convention is the one without the factor
`1/2`, so that Pinsker's inequality reads `tvDist ρ μ ≤ √(KL(ρ ‖ μ) / 2)`. The definition is
meant for finite measures (on an infinite-measure set, `Measure.real` is `0`). -/
@[blueprint "def:tv-distance"
  (statement := /-- The total variation distance of two (finite) measures $\mu, \nu$ is
  $\|\mu - \nu\|_{\mathrm{TV}} := \sup_{A} |\mu(A) - \nu(A)|$, the supremum over measurable
  sets $A$. -/)]
noncomputable def tvDist (μ ν : Measure α) : ℝ :=
  ⨆ s : {s : Set α // MeasurableSet s}, |μ.real s - ν.real s|

/-- The family `|μ.real s - ν.real s|` over measurable sets is bounded (by the total masses). -/
theorem bddAbove_range_abs_measureReal_sub [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (range fun s : {s : Set α // MeasurableSet s} => |μ.real s - ν.real s|) := by
  refine ⟨μ.real univ + ν.real univ, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 := measureReal_mono (μ := μ) (subset_univ s.1)
  have h2 := measureReal_mono (μ := ν) (subset_univ s.1)
  have h3 := measureReal_nonneg (μ := μ) (s := s.1)
  have h4 := measureReal_nonneg (μ := ν) (s := s.1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Every measurable set witnesses a lower bound of the total variation distance. -/
theorem abs_measureReal_sub_le_tvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set α}
    (hs : MeasurableSet s) : |μ.real s - ν.real s| ≤ tvDist μ ν :=
  le_ciSup bddAbove_range_abs_measureReal_sub ⟨s, hs⟩

/-- An upper bound on every measurable set is an upper bound on the total variation distance. -/
theorem tvDist_le {C : ℝ} (h : ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ C) :
    tvDist μ ν ≤ C :=
  haveI : Nonempty {s : Set α // MeasurableSet s} := ⟨⟨∅, .empty⟩⟩
  ciSup_le fun s => h s.1 s.2

/-- The total variation distance is nonnegative. -/
theorem tvDist_nonneg : 0 ≤ tvDist μ ν := Real.iSup_nonneg fun _ => abs_nonneg _

/-- The total variation distance is symmetric. -/
theorem tvDist_comm (μ ν : Measure α) : tvDist μ ν = tvDist ν μ := by
  simp only [tvDist, abs_sub_comm]

/-- The total variation distance of a measure to itself is `0`. -/
theorem tvDist_self (μ : Measure α) : tvDist μ μ = 0 := by
  haveI : Nonempty {s : Set α // MeasurableSet s} := ⟨⟨∅, .empty⟩⟩
  simp [tvDist]

/-- The total variation distance of two probability measures is at most `1`. -/
theorem tvDist_le_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDist μ ν ≤ 1 :=
  tvDist_le fun s _ => by
    have h1 := measureReal_le_one (μ := μ) (s := s)
    have h2 := measureReal_le_one (μ := ν) (s := s)
    have h3 := measureReal_nonneg (μ := μ) (s := s)
    have h4 := measureReal_nonneg (μ := ν) (s := s)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two finite measures at total variation distance `0` are equal. -/
theorem tvDist_eq_zero_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h => Measure.ext fun s hs => ?_, fun h => h ▸ tvDist_self μ⟩
  have h1 := abs_measureReal_sub_le_tvDist (μ := μ) (ν := ν) hs
  rw [h] at h1
  have h0 : μ.real s - ν.real s = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
  rw [measureReal_def, measureReal_def] at h0
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (sub_eq_zero.1 h0)

/-- The Hahn decomposition of `μ - ν` for finite measures: a measurable set `P` on which `ν ≤ μ`
and off which `μ ≤ ν` (as restricted measures). -/
theorem exists_restrict_le_restrict_of_isFiniteMeasure [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ P : Set α, MeasurableSet P ∧ ν.restrict P ≤ μ.restrict P ∧ μ.restrict Pᶜ ≤ ν.restrict Pᶜ := by
  obtain ⟨P, hP, hpos, hneg⟩ :=
    (μ.toSignedMeasure - ν.toSignedMeasure).exists_compl_positive_negative
  refine ⟨P, hP, Measure.le_iff.2 fun j hj => ?_, Measure.le_iff.2 fun j hj => ?_⟩
  · rw [Measure.restrict_apply hj, Measure.restrict_apply hj]
    have h := (VectorMeasure.restrict_le_restrict_iff _ _ hP).1 hpos (hj.inter hP)
      inter_subset_right
    rw [zero_apply, Measure.toSignedMeasure_sub_apply (hj.inter hP), measureReal_def,
      measureReal_def] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (sub_nonneg.1 h)
  · rw [Measure.restrict_apply hj, Measure.restrict_apply hj]
    have h := (VectorMeasure.restrict_le_restrict_iff _ _ hP.compl).1 hneg (hj.inter hP.compl)
      inter_subset_right
    rw [zero_apply, Measure.toSignedMeasure_sub_apply (hj.inter hP.compl), measureReal_def,
      measureReal_def] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (sub_nonpos.1 h)

/-- The integral of a bounded function against the "positive part" `μ.restrict P - ν.restrict P`
of `μ - ν` is bounded by `C` times the total variation distance. -/
theorem abs_integral_restrict_sub_restrict_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (hC0 : 0 ≤ C) {P : Set α} (hP : MeasurableSet P)
    (hle : ν.restrict P ≤ μ.restrict P) :
    |∫ x, g x ∂(μ.restrict P - ν.restrict P)| ≤ C * tvDist μ ν := by
  refine (norm_integral_le_of_norm_le_const (μ := μ.restrict P - ν.restrict P) (f := g) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hle' : ν P ≤ μ P := by
    simpa [Measure.restrict_apply_univ] using Measure.le_iff'.1 hle univ
  rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hle, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, ENNReal.toReal_sub_of_le hle' (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def]
  exact (le_abs_self _).trans (abs_measureReal_sub_le_tvDist hP)

/-- **Total variation bound on integrals.** For finite measures `μ ν` and a measurable function
`g` with `|g| ≤ C`, `|∫ g dμ - ∫ g dν| ≤ 2 C ‖μ - ν‖_TV`. -/
@[blueprint "lem:tv-integral-bound"
  (statement := /-- Let $\mu, \nu$ be finite measures and $g$ a measurable function with
  $|g| \le C$. Then $\left|\int g \, d\mu - \int g \, d\nu\right|
  \le 2 C \, \|\mu - \nu\|_{\mathrm{TV}}$. -/)]
theorem abs_integral_sub_integral_le_tvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ 2 * C * tvDist μ ν := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν, tvDist_self]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary α))
  /-- Step 1: the Hahn decomposition `P` of `μ - ν`. -/
  obtain ⟨P, hP, h1, h2⟩ := exists_restrict_le_restrict_of_isFiniteMeasure (μ := μ) (ν := ν)
  have hgi : ∀ (κ : Measure α) [IsFiniteMeasure κ], Integrable g κ := fun κ _ =>
    Integrable.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  /-- Step 2: `∫ g dμ - ∫ g dν = ∫ g d(μ - ν)|_P - ∫ g d(ν - μ)|_{Pᶜ}`. -/
  have eμ : ∫ x, g x ∂μ =
      ∫ x, g x ∂(μ.restrict P - ν.restrict P) + ∫ x in P, g x ∂ν + ∫ x in Pᶜ, g x ∂μ := by
    rw [← integral_add_compl hP (hgi μ),
      ← integral_add_measure (hgi (μ.restrict P - ν.restrict P)) (hgi (ν.restrict P)),
      Measure.sub_add_cancel_of_le h1]
  have eν : ∫ x, g x ∂ν =
      ∫ x in P, g x ∂ν + (∫ x, g x ∂(ν.restrict Pᶜ - μ.restrict Pᶜ) + ∫ x in Pᶜ, g x ∂μ) := by
    rw [← integral_add_compl hP (hgi ν),
      ← integral_add_measure (hgi (ν.restrict Pᶜ - μ.restrict Pᶜ)) (hgi (μ.restrict Pᶜ)),
      Measure.sub_add_cancel_of_le h2]
  /-- Step 3: each of the two integrals is bounded by `C ‖μ - ν‖_TV`. -/
  have b1 := abs_integral_restrict_sub_restrict_le hC hC0 hP h1
  have b2 := abs_integral_restrict_sub_restrict_le hC hC0 hP.compl h2
  rw [tvDist_comm] at b2
  calc |∫ x, g x ∂μ - ∫ x, g x ∂ν|
      = |∫ x, g x ∂(μ.restrict P - ν.restrict P) - ∫ x, g x ∂(ν.restrict Pᶜ - μ.restrict Pᶜ)| := by
        rw [eμ, eν]; ring_nf
    _ ≤ |∫ x, g x ∂(μ.restrict P - ν.restrict P)| + |∫ x, g x ∂(ν.restrict Pᶜ - μ.restrict Pᶜ)| :=
        abs_sub _ _
    _ ≤ C * tvDist μ ν + C * tvDist μ ν := add_le_add b1 b2
    _ = 2 * C * tvDist μ ν := by ring

/-- For finite measures of equal total mass (e.g. probability measures), the total variation
distance is half the total variation (in Mathlib's sense, `SignedMeasure.totalVariation`) of the
signed measure `μ - ν`: `tvDist μ ν = ‖μ - ν‖_var / 2`. -/
theorem tvDist_eq_totalVariation_div_two [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ univ = ν univ) :
    tvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ / 2 := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure with hs
  set j := s.toJordanDecomposition with hj
  have hsj : j.toSignedMeasure = s := s.toSignedMeasure_toJordanDecomposition
  /-- Step 1: `μ(A) - ν(A) = j⁺(A) - j⁻(A)` for the Jordan decomposition `j` of `μ - ν`. -/
  have hsA : ∀ A, MeasurableSet A → μ.real A - ν.real A = j.posPart.real A - j.negPart.real A := by
    intro A hA
    have hA' : s A = j.toSignedMeasure A := by rw [hsj]
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hA,
      Measure.toSignedMeasure_sub_apply hA] at hA'
    exact hA'
  have hmass : j.posPart.real univ = j.negPart.real univ := by
    have := hsA univ MeasurableSet.univ
    rw [measureReal_def, measureReal_def, h, sub_self] at this
    linarith
  have htv : (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ =
      j.posPart.real univ + j.negPart.real univ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
  rw [htv, ← hmass]
  /-- Step 2: `|j⁺(A) - j⁻(A)| ≤ j⁺(univ)` for every `A`, since `j⁺(univ) = j⁻(univ)`. -/
  refine le_antisymm (tvDist_le fun A hA => ?_) ?_
  · rw [hsA A hA]
    have h1 := measureReal_mono (μ := j.posPart) (subset_univ A)
    have h2 := measureReal_mono (μ := j.negPart) (subset_univ A)
    have h3 := measureReal_nonneg (μ := j.posPart) (s := A)
    have h4 := measureReal_nonneg (μ := j.negPart) (s := A)
    rw [abs_le]
    constructor <;> linarith
  /-- Step 3: equality is attained on the Hahn set `Sᶜ` of `j`, where `j⁻` vanishes. -/
  · obtain ⟨S, hS, -, -, hpS, hnS⟩ := j.exists_compl_positive_negative
    have h1 := abs_measureReal_sub_le_tvDist (μ := μ) (ν := ν) hS.compl
    rw [hsA _ hS.compl, measureReal_def (μ := j.negPart), hnS, ENNReal.toReal_zero, sub_zero] at h1
    have h2 : j.posPart.real univ = j.posPart.real Sᶜ := by
      rw [← measureReal_add_measureReal_compl (μ := j.posPart) hS,
        measureReal_def (μ := j.posPart) S, hpS, ENNReal.toReal_zero, zero_add]
    rw [h2]
    linarith [le_abs_self (j.posPart.real Sᶜ)]

end TotalVariation

/-! ### Pushforward, intersections and signed measures -/

section SignedMeasures

/-- The total variation distance of the images of two finite measures under a measurable map
is at most that of the measures (data processing inequality; the hidden marginals of the
paper are images under `Prod.snd`). -/
@[blueprint "lem:tv-map-le"
  (statement := /-- For finite measures $\mu,\nu$ and a measurable map $g$,
    $\|g_*\mu-g_*\nu\|_\TV\le\|\mu-\nu\|_\TV$, since $g_*\mu(A)-g_*\nu(A)
    =\mu(g^{-1}A)-\nu(g^{-1}A)$. -/)]
theorem tvDist_map_le {β : Type*} [MeasurableSpace β] {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {g : α → β} (hg : Measurable g) :
    tvDist (μ.map g) (ν.map g) ≤ tvDist μ ν :=
  tvDist_le fun s hs => by
    have h := abs_measureReal_sub_le_tvDist (μ := μ) (ν := ν) (hg hs)
    rw [measureReal_def, measureReal_def] at h
    rw [measureReal_def, measureReal_def, Measure.map_apply hg hs, Measure.map_apply hg hs]
    exact h

/-- The intersection of two events, one of them measurable, has probability at least
`P(s) + P(t) − 1` (the union bound for the complements). -/
theorem measureReal_inter_ge {μ : Measure α} [IsProbabilityMeasure μ] (s : Set α) {t : Set α}
    (ht : MeasurableSet t) : μ.real s + μ.real t - 1 ≤ μ.real (s ∩ t) := by
  have h1 := measureReal_union_add_inter₀ (μ := μ) (s := s) ht.nullMeasurableSet
  have h2 := measureReal_le_one (μ := μ) (s := s ∪ t)
  linarith

/-- **The total variation of a signed measure on a Hahn set.** For a finite signed measure `μ`
there is a measurable set `S` (a negative set of the Jordan decomposition) with
`|μ|(univ) = μ(Sᶜ) − μ(S)`. -/
theorem SignedMeasure.exists_totalVariation_real_univ_eq (μ : SignedMeasure α) :
    ∃ S : Set α, MeasurableSet S ∧ μ.totalVariation.real univ = μ Sᶜ - μ S := by
  set j := μ.toJordanDecomposition with hj
  have hsj : j.toSignedMeasure = μ := μ.toSignedMeasure_toJordanDecomposition
  /-- Step 1: `μ(A) = j⁺(A) − j⁻(A)` for the Jordan decomposition `j` of `μ`. -/
  have hA : ∀ A, MeasurableSet A → μ A = j.posPart.real A - j.negPart.real A := by
    intro A hA
    have hA' : μ A = j.toSignedMeasure A := by rw [hsj]
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hA] at hA'
    exact hA'
  have htv : μ.totalVariation.real univ = j.posPart.real univ + j.negPart.real univ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
  /-- Step 2: on a Hahn set `S` (`j⁺(S) = 0`, `j⁻(Sᶜ) = 0`), `|μ|(univ) = μ(Sᶜ) − μ(S)`. -/
  obtain ⟨S, hS, -, -, hpS, hnS⟩ := j.exists_compl_positive_negative
  have h2 : j.posPart.real univ = j.posPart.real Sᶜ := by
    rw [← measureReal_add_measureReal_compl (μ := j.posPart) hS, measureReal_def (μ := j.posPart) S,
      hpS, ENNReal.toReal_zero, zero_add]
  have h3 : j.negPart.real univ = j.negPart.real S := by
    rw [← measureReal_add_measureReal_compl (μ := j.negPart) hS,
      measureReal_def (μ := j.negPart) Sᶜ, hnS, ENNReal.toReal_zero, add_zero]
  have hp0 : j.posPart.real S = 0 := by
    rw [measureReal_def, hpS, ENNReal.toReal_zero]
  have hn0 : j.negPart.real Sᶜ = 0 := by
    rw [measureReal_def, hnS, ENNReal.toReal_zero]
  refine ⟨S, hS, ?_⟩
  rw [hA Sᶜ hS.compl, hA S hS, htv, h2, h3, hp0, hn0]
  ring

/-- A bound `μ(A) − μ(Aᶜ) ≤ C` for every measurable `A` bounds the total variation
`|μ|(univ)`. -/
theorem SignedMeasure.totalVariation_real_univ_le {μ : SignedMeasure α} {C : ℝ}
    (h : ∀ A, MeasurableSet A → μ A - μ Aᶜ ≤ C) : μ.totalVariation.real univ ≤ C := by
  obtain ⟨S, hS, hSeq⟩ := SignedMeasure.exists_totalVariation_real_univ_eq μ
  rw [hSeq]
  simpa only [compl_compl] using h Sᶜ hS.compl

/-- The total variation norm `‖μ‖_TV = ½|μ|(α)` of a signed measure (half the total mass of
Mathlib's `SignedMeasure.totalVariation`), the convention of the paper; for the difference of
two probability measures it is `tvDist` (`tvDist_eq_totalVariation_div_two`). -/
@[blueprint "def:signed-tv-norm"
  (statement := /-- For a finite signed measure $\mu$ on $Z$,
    $\|\mu\|_\TV:=\tfrac12|\mu|(Z)$, where $|\mu|=\mu^++\mu^-$ is the total variation
    measure. For $\mu=\rho-\rho'$ with $\rho,\rho'$ probability measures this is
    $\sup_A|\rho(A)-\rho'(A)|$. -/)]
noncomputable def signedTV (μ : SignedMeasure α) : ℝ :=
  μ.totalVariation.real univ / 2

/-- A bound `μ(A) − μ(Aᶜ) ≤ 2C` for every measurable `A` gives `‖μ‖_TV ≤ C` (equality is attained
on a Hahn set). -/
@[blueprint "lem:signed-tv-le"
  (statement := /-- If $\mu(A)-\mu(A^c)\le2C$ for every measurable $A$ then
    $\|\mu\|_\TV\le C$: on a Hahn set $S$ of $\mu$, $|\mu|(Z)=\mu(S^c)-\mu(S)$. -/)]
theorem signedTV_le {μ : SignedMeasure α} {C : ℝ}
    (h : ∀ A, MeasurableSet A → μ A - μ Aᶜ ≤ 2 * C) : signedTV μ ≤ C := by
  unfold signedTV
  linarith [SignedMeasure.totalVariation_real_univ_le h]

/-- **Total variation of a signed measure with a density.** For a finite measure `μ` and an
integrable measurable `φ`, `|φ μ|(univ) = ∫ |φ| dμ`. -/
@[blueprint "lem:total-variation-with-density"
  (statement := /-- For a finite measure $\mu$ and $\varphi\in L^1(\mu)$ measurable, the total
    variation of the signed measure $\varphi\,\mu$ is $\int|\varphi|\dd\mu$ (its Jordan
    decomposition is $(\varphi^+\mu,\varphi^-\mu)$). -/)]
theorem totalVariation_withDensityᵥ_real_univ {μ : Measure α} [IsFiniteMeasure μ] {φ : α → ℝ}
    (hφ : Measurable φ) (hφi : Integrable φ μ) :
    (SignedMeasure.totalVariation (μ.withDensityᵥ φ)).real univ = ∫ x, |φ x| ∂μ := by
  have hj := SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity (t := 0) hφ hφi
    VectorMeasure.MutuallySingular.zero_left (by rw [zero_add])
  rw [SignedMeasure.totalVariation, hj]
  simp only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart,
    JordanDecomposition.zero_negPart, zero_add]
  rw [measureReal_def, Measure.add_apply, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_add_left hφ.ennreal_ofReal]
  simp_rw [ENNReal.ofReal_add_ofReal_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal hφi.abs (ae_of_all _ fun x => abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)]

/-- `∫ |w₁ − w₂| d(ν₁ + ν₂) ≤ 2 ‖ν₁ − ν₂‖_TV` for the densities `w_i = dν_i/d(ν₁ + ν₂)`. -/
@[blueprint "lem:rn-deriv-sub-tv"
  (statement := /-- With $w_i=\dd\nu_i/\dd(\nu_1+\nu_2)$,
    $\int|w_1-w_2|\dd(\nu_1+\nu_2)\le2\|\nu_1-\nu_2\|_\TV$ (split on $\{w_1\ge w_2\}$). -/)]
theorem integral_abs_toReal_rnDeriv_sub_le {ν₁ ν₂ : Measure α} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] :
    ∫ x, |(ν₁.rnDeriv (ν₁ + ν₂) x).toReal - (ν₂.rnDeriv (ν₁ + ν₂) x).toReal| ∂(ν₁ + ν₂) ≤
      2 * tvDist ν₁ ν₂ := by
  set μ := ν₁ + ν₂ with hμ
  set w₁ : α → ℝ := fun x => (ν₁.rnDeriv μ x).toReal with hw₁
  set w₂ : α → ℝ := fun x => (ν₂.rnDeriv μ x).toReal with hw₂
  have hac₁ : ν₁ ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hac₂ : ν₂ ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw₁m : Measurable w₁ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hw₂m : Measurable w₂ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hw₁i : Integrable w₁ μ := Measure.integrable_toReal_rnDeriv
  have hw₂i : Integrable w₂ μ := Measure.integrable_toReal_rnDeriv
  have hsub : Integrable (fun x => w₁ x - w₂ x) μ := hw₁i.sub hw₂i
  set A : Set α := {x | w₂ x ≤ w₁ x} with hA
  have hAm : MeasurableSet A := measurableSet_le hw₂m hw₁m
  /-- Step 1: `∫ |w₁ − w₂| = ∫_A (w₁ − w₂) + ∫_{Aᶜ} (w₂ − w₁)`. -/
  have h1 : ∫ x, |w₁ x - w₂ x| ∂μ = ∫ x in A, (w₁ x - w₂ x) ∂μ + ∫ x in Aᶜ, (w₂ x - w₁ x) ∂μ := by
    rw [← integral_add_compl hAm hsub.abs]
    congr 1
    · exact setIntegral_congr_fun hAm fun x hx => abs_of_nonneg (sub_nonneg.mpr hx)
    · refine setIntegral_congr_fun hAm.compl fun x hx => ?_
      rw [hA, Set.mem_compl_iff, Set.mem_setOf_eq] at hx
      rw [abs_of_neg (sub_neg.mpr (not_le.mp hx))]; ring
  /-- Step 2: each piece is a difference of masses, bounded by the total variation distance. -/
  have h2 : ∫ x in A, (w₁ x - w₂ x) ∂μ = ν₁.real A - ν₂.real A := by
    rw [integral_sub hw₁i.integrableOn hw₂i.integrableOn, Measure.setIntegral_toReal_rnDeriv hac₁,
      Measure.setIntegral_toReal_rnDeriv hac₂]
  have h3 : ∫ x in Aᶜ, (w₂ x - w₁ x) ∂μ = ν₂.real Aᶜ - ν₁.real Aᶜ := by
    rw [integral_sub hw₂i.integrableOn hw₁i.integrableOn, Measure.setIntegral_toReal_rnDeriv hac₁,
      Measure.setIntegral_toReal_rnDeriv hac₂]
  have h4 := abs_measureReal_sub_le_tvDist (μ := ν₁) (ν := ν₂) hAm
  have h5 := abs_measureReal_sub_le_tvDist (μ := ν₁) (ν := ν₂) hAm.compl
  rw [abs_le] at h4 h5
  change ∫ x, |w₁ x - w₂ x| ∂μ ≤ 2 * tvDist ν₁ ν₂
  rw [h1, h2, h3]
  linarith [h4.2, h5.1]

/-- **A difference of two measures with a common density.** For probability measures
`ν = w ν₀` with `w ≥ 0` measurable, `ν − ν₀ = (w − 1) ν₀` as signed measures, with mass norm
`∫ |w − 1| dν₀`. -/
theorem toSignedMeasure_sub_eq_withDensityᵥ {ν₀ ν : Measure α} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν] {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (hν : ν = ν₀.withDensity fun z => ENNReal.ofReal (w z)) :
    ν.toSignedMeasure - ν₀.toSignedMeasure = ν₀.withDensityᵥ (fun z => w z - 1) ∧
      SignedMeasure.massNorm (ν.toSignedMeasure - ν₀.toSignedMeasure) = ∫ z, |w z - 1| ∂ν₀ := by
  subst hν
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hw.ennreal_ofReal
  have hfin : ∫⁻ z, ENNReal.ofReal (w z) ∂ν₀ ≠ ⊤ := by
    have h := withDensity_apply (fun z => ENNReal.ofReal (w z)) (MeasurableSet.univ (α := α))
      (μ := ν₀)
    rw [Measure.restrict_univ] at h
    rw [← h, measure_univ]
    exact ENNReal.one_ne_top
  have hwint : Integrable w ν₀ := by
    refine (integrable_toReal_of_lintegral_ne_top hwm.aemeasurable hfin).congr
      (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_ofReal (hw0 z)]
  /-- `w ν₀ = ν` and `1 ν₀ = ν₀` as signed measures. -/
  have h1 : ν₀.withDensityᵥ w =
      (ν₀.withDensity fun z => ENNReal.ofReal (w z)).toSignedMeasure := by
    have h := withDensityᵥ_toReal (μ := ν₀) (f := fun z => ENNReal.ofReal (w z))
      hwm.aemeasurable hfin
    have hfun : (fun z => (ENNReal.ofReal (w z)).toReal) = w :=
      funext fun z => ENNReal.toReal_ofReal (hw0 z)
    rw [hfun] at h
    exact h
  have h2 : ν₀.withDensityᵥ (fun _ => (1 : ℝ)) = ν₀.toSignedMeasure := by
    refine VectorMeasure.ext fun s hs => ?_
    rw [withDensityᵥ_apply (integrable_const 1) hs, setIntegral_const,
      Measure.toSignedMeasure_apply_measurable hs, smul_eq_mul, mul_one]
  have heq : (ν₀.withDensity fun z => ENNReal.ofReal (w z)).toSignedMeasure -
      ν₀.toSignedMeasure = ν₀.withDensityᵥ (fun z => w z - 1) := by
    rw [withDensityᵥ_sub' hwint (integrable_const 1), h1, h2]
  refine ⟨heq, ?_⟩
  rw [heq, SignedMeasure.massNorm]
  exact totalVariation_withDensityᵥ_real_univ (hw.sub_const 1) (hwint.sub (integrable_const 1))

end SignedMeasures

/-! ### The binary Kullback–Leibler divergence -/

section Binary

/-- The derivative of `p ↦ p log p - p log q + (1 - p) log (1 - p) - (1 - p) log (1 - q)
- 2 (p - q)²` on `(0, 1)`. -/
theorem hasDerivAt_binaryKL_sub {q p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p : ℝ => p * log p - p * log q + (1 - p) * log (1 - p) - (1 - p) * log (1 - q)
      - 2 * (p - q) ^ 2) (log p - log q - log (1 - p) + log (1 - q) - 4 * (p - q)) p := by
  have h1 : HasDerivAt (fun p : ℝ => (1 - p) * log (1 - p)) ((log (1 - p) + 1) * (-1)) p :=
    (Real.hasDerivAt_mul_log (sub_ne_zero.2 hp.2.ne')).comp p ((hasDerivAt_id p).const_sub 1)
  have h := ((((Real.hasDerivAt_mul_log hp.1.ne').sub ((hasDerivAt_id' p).mul_const (log q))).add
    h1).sub ((hasDerivAt_id' p).const_sub 1 |>.mul_const (log (1 - q)))).sub
    ((((hasDerivAt_id' p).sub_const q).pow 2).const_mul 2)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  norm_num
  ring

/-- The derivative of `p ↦ log p - log q - log (1 - p) + log (1 - q) - 4 (p - q)` on `(0, 1)`. -/
theorem hasDerivAt_binaryKL_sub_deriv {q p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p : ℝ => log p - log q - log (1 - p) + log (1 - q) - 4 * (p - q))
      (p⁻¹ + (1 - p)⁻¹ - 4) p := by
  have h1 : HasDerivAt (fun p : ℝ => log (1 - p)) ((1 - p)⁻¹ * (-1)) p :=
    (Real.hasDerivAt_log (sub_ne_zero.2 hp.2.ne')).comp p ((hasDerivAt_id p).const_sub 1)
  have h := ((((Real.hasDerivAt_log hp.1.ne').sub_const (log q)).sub h1).add_const
    (log (1 - q))).sub (((hasDerivAt_id' p).sub_const q).const_mul 4)
  refine h.congr_deriv ?_
  ring

/-- `p ↦ log p - log q - log (1 - p) + log (1 - q) - 4 (p - q)` is monotone on `(0, 1)`: its
derivative `1/p + 1/(1 - p) - 4 = 1/(p (1 - p)) - 4` is nonnegative there. -/
theorem monotoneOn_binaryKL_sub_deriv (q : ℝ) :
    MonotoneOn (fun p : ℝ => log p - log q - log (1 - p) + log (1 - q) - 4 * (p - q))
      (Ioo 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun p hp => (hasDerivAt_binaryKL_sub_deriv hp).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun p hp => (hasDerivAt_binaryKL_sub_deriv hp).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    rw [(hasDerivAt_binaryKL_sub_deriv hp).deriv]
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1 - p := sub_pos.2 hp.2
    rw [← one_div, ← one_div, div_add_div _ _ hp0.ne' hp1.ne', sub_nonneg,
      le_div_iff₀ (mul_pos hp0 hp1)]
    nlinarith [sq_nonneg (2 * p - 1)]

/-- **Binary Pinsker inequality.** For `p ∈ [0, 1]` and `q ∈ (0, 1)`, the Kullback–Leibler
divergence of the Bernoulli laws `Ber(p)` and `Ber(q)` is at least `2 (p - q)²`:
`p log (p / q) + (1 - p) log ((1 - p) / (1 - q)) ≥ 2 (p - q)²` (with the convention
`0 * log 0 = 0` of `Real.log`). -/
@[blueprint "lem:binary-kl-lower-bound"
  (statement := /-- For $p \in [0,1]$ and $q \in (0,1)$,
  $p \log\frac{p}{q} + (1-p) \log\frac{1-p}{1-q} \ge 2 (p - q)^2$. -/)]
theorem two_mul_sq_sub_le_binaryKL {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    2 * (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)) := by
  /-- Step 1: the difference `h p` of the two sides, in a form continuous on `[0, 1]`. -/
  set h : ℝ → ℝ := fun p => p * log p - p * log q + (1 - p) * log (1 - p) - (1 - p) * log (1 - q)
    - 2 * (p - q) ^ 2 with hh
  have hq0 : 0 < q := hq.1
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  have hval : h p = p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)) - 2 * (p - q) ^ 2 := by
    have e1 : p * log (p / q) = p * log p - p * log q := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · rw [log_div hp0 hq0.ne', mul_sub]
    have e2 : (1 - p) * log ((1 - p) / (1 - q)) =
        (1 - p) * log (1 - p) - (1 - p) * log (1 - q) := by
      rcases eq_or_ne (1 - p) 0 with h0 | hp1
      · rw [h0]; simp
      · rw [log_div hp1 hq1.ne', mul_sub]
    rw [e1, e2, hh]
    ring
  suffices 0 ≤ h p by linarith
  /-- Step 2: `h` is continuous on `[0, 1]`, differentiable on `(0, 1)` with derivative
  `h'(p) = log p - log q - log (1 - p) + log (1 - q) - 4 (p - q)`, which is monotone on `(0, 1)`
  and vanishes at `q`. -/
  have hcont : Continuous h := by
    have : Continuous fun p : ℝ => (1 - p) * log (1 - p) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    rw [hh]; fun_prop
  set h' : ℝ → ℝ := fun p => log p - log q - log (1 - p) + log (1 - q) - 4 * (p - q) with hh'
  have hderiv : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' p) p := fun p hp =>
    hasDerivAt_binaryKL_sub hp
  have hmono : MonotoneOn h' (Ioo 0 1) := monotoneOn_binaryKL_sub_deriv q
  have hq' : h' q = 0 := by simp [hh']
  /-- Step 3: `h` is antitone on `[0, q]` and monotone on `[q, 1]`, hence `h p ≥ h q = 0`. -/
  have hq0' : h q = 0 := by simp [hh]
  have hanti : AntitoneOn h (Icc 0 q) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 q) hcont.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun p hp => (hderiv p ⟨hp.1, hp.2.trans hq.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro p hp
      have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hq.2⟩
      rw [(hderiv p hp').deriv, ← hq']
      exact hmono hp' hq hp.2.le
  have hmono' : MonotoneOn h (Icc q 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc q 1) hcont.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun p hp => (hderiv p ⟨hq.1.trans hp.1, hp.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro p hp
      have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans hp.1, hp.2⟩
      rw [(hderiv p hp').deriv, ← hq']
      exact hmono hq hp' hp.1.le
  rcases le_total p q with hpq | hpq
  · have := hanti ⟨hp.1, hpq⟩ ⟨hq.1.le, le_rfl⟩ hpq
    linarith
  · have := hmono' ⟨le_rfl, hq.2.le⟩ ⟨hpq, hp.2⟩ hpq
    linarith

end Binary

/-! ### Pinsker's inequality -/

section Pinsker

variable {ρ μ : Measure α}

/-- Jensen's inequality for `klFun` on a measurable set `A`: for finite measures `μ ≪ ν` with
`klFun ∘ dμ/dν` integrable, `ν(A) klFun (μ(A) / ν(A)) ≤ ∫_A klFun (dμ/dν) dν`. -/
theorem measureReal_mul_klFun_le_setIntegral_klFun_rnDeriv {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hac : μ ≪ ν)
    (hint : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν) {A : Set α}
    (hA : MeasurableSet A) :
    ν.real A * klFun (μ.real A / ν.real A) ≤ ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  by_cases hq : ν.real A = 0
  · rw [hq, zero_mul]
    exact setIntegral_nonneg hA fun x _ => klFun_nonneg ENNReal.toReal_nonneg
  have hq' : 0 < ν.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq)
  haveI : NeZero (ν.restrict A) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    intro h
    exact hq (by simp [measureReal_def, h])⟩
  have hJ := convexOn_klFun.map_average_le (μ := ν.restrict A)
    (f := fun x => (μ.rnDeriv ν x).toReal) continuous_klFun.continuousOn isClosed_Ici
    (ae_of_all _ fun x => ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv.restrict
    hint.restrict
  rw [setAverage_eq, setAverage_eq, Measure.setIntegral_toReal_rnDeriv hac, smul_eq_mul,
    smul_eq_mul, ← div_eq_inv_mul] at hJ
  calc ν.real A * klFun (μ.real A / ν.real A)
      ≤ ν.real A * ((ν.real A)⁻¹ * ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν) :=
        mul_le_mul_of_nonneg_left hJ hq'.le
    _ = ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν := by field_simp

/-- **Pinsker's inequality, set version.** For probability measures `ρ μ` with finite
Kullback–Leibler divergence and a measurable set `A`, `|ρ(A) - μ(A)| ≤ √(KL(ρ ‖ μ) / 2)`. -/
@[blueprint "lem:pinsker-set"
  (statement := /-- Let $\rho, \mu$ be probability measures with
  $\mathrm{KL}(\rho \| \mu) < \infty$. Then for every measurable set $A$,
  $|\rho(A) - \mu(A)| \le \sqrt{\mathrm{KL}(\rho \| \mu) / 2}$. -/)]
theorem abs_measureReal_sub_le_sqrt_klDiv [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hkl : klDiv ρ μ ≠ ⊤) {A : Set α} (hA : MeasurableSet A) :
    |ρ.real A - μ.real A| ≤ √((klDiv ρ μ).toReal / 2) := by
  /-- Step 1: `ρ ≪ μ`, `llr ρ μ` is `ρ`-integrable and `KL(ρ ‖ μ) = ∫ klFun (dρ/dμ) dμ`. -/
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hint : Integrable (fun x => klFun (ρ.rnDeriv μ x).toReal) μ :=
    (integrable_klFun_rnDeriv_iff hac).2 hllr
  have hKL : (klDiv ρ μ).toReal = ∫ x, klFun (ρ.rnDeriv μ x).toReal ∂μ :=
    toReal_klDiv_eq_integral_klFun hac
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ two_pos, hKL, ← integral_add_compl hA hint]
  set p := ρ.real A with hp
  set q := μ.real A with hq
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hpc : ρ.real Aᶜ = 1 - p := by rw [measureReal_compl hA, probReal_univ]
  have hqc : μ.real Aᶜ = 1 - q := by rw [measureReal_compl hA, probReal_univ]
  /-- Step 2: Jensen's inequality on `A` and on `Aᶜ` (data processing along the indicator
  of `A`): `∫ klFun (dρ/dμ) dμ ≥ q klFun (p/q) + (1 - q) klFun ((1 - p)/(1 - q))`. -/
  have hJ1 := measureReal_mul_klFun_le_setIntegral_klFun_rnDeriv hac hint hA
  have hJ2 := measureReal_mul_klFun_le_setIntegral_klFun_rnDeriv hac hint hA.compl
  rw [hpc, hqc] at hJ2
  /-- Step 3: the edge cases `q = 0` (then `p = 0`) and `q = 1` (then `p = 1`) are trivial;
  otherwise the binary Pinsker inequality applies. -/
  rcases eq_or_ne p q with hpq | hpq
  · rw [hpq, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact add_nonneg (setIntegral_nonneg hA fun x _ => klFun_nonneg ENNReal.toReal_nonneg)
      (setIntegral_nonneg hA.compl fun x _ => klFun_nonneg ENNReal.toReal_nonneg)
  have hq0 : q ≠ 0 := by
    intro h0
    apply hpq
    have hμA : μ A = 0 := by
      rw [hq, measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)
    rw [hp, hq, measureReal_def, measureReal_def, hac hμA, hμA]
  have hq1 : q ≠ 1 := by
    intro h1
    apply hpq
    have hμA : μ Aᶜ = 0 := by
      have : μ.real Aᶜ = 0 := by rw [hqc, h1, sub_self]
      rw [measureReal_def] at this
      exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (measure_ne_top _ _)
    have hρA : ρ.real Aᶜ = 0 := by rw [measureReal_def, hac hμA, ENNReal.toReal_zero]
    rw [hpc] at hρA
    linarith
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hq01.1 (Ne.symm hq0), lt_of_le_of_ne hq01.2 hq1⟩
  have hbin := two_mul_sq_sub_le_binaryKL hp01 hq'
  have hq1' : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  have hid : q * klFun (p / q) + (1 - q) * klFun ((1 - p) / (1 - q)) =
      p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)) := by
    simp only [klFun]
    field_simp
    ring
  linarith

/-- **Pinsker's inequality.** For probability measures `ρ μ` with finite Kullback–Leibler
divergence, `‖ρ - μ‖_TV ≤ √(KL(ρ ‖ μ) / 2)`. -/
@[blueprint "lem:pinsker"
  (statement := /-- Let $\rho, \mu$ be probability measures with
  $\mathrm{KL}(\rho \| \mu) < \infty$. Then
  $\|\rho - \mu\|_{\mathrm{TV}} \le \sqrt{\mathrm{KL}(\rho \| \mu) / 2}$. -/)]
theorem tvDist_le_sqrt_klDiv [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hkl : klDiv ρ μ ≠ ⊤) : tvDist ρ μ ≤ √((klDiv ρ μ).toReal / 2) :=
  tvDist_le fun _ hA => abs_measureReal_sub_le_sqrt_klDiv hkl hA

/-- **Pinsker's inequality, integral version.** For probability measures `ρ μ` with finite
Kullback–Leibler divergence and a measurable function `g` with `|g| ≤ C`,
`|∫ g dρ - ∫ g dμ| ≤ 2 C √(KL(ρ ‖ μ) / 2)`. -/
@[blueprint "lem:pinsker-integral"
  (statement := /-- Let $\rho, \mu$ be probability measures with
  $\mathrm{KL}(\rho \| \mu) < \infty$ and $g$ a measurable function with $|g| \le C$. Then
  $\left|\int g \, d\rho - \int g \, d\mu\right| \le 2 C \sqrt{\mathrm{KL}(\rho \| \mu) / 2}$. -/)]
theorem abs_integral_sub_integral_le_sqrt_klDiv [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hkl : klDiv ρ μ ≠ ⊤) {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂ρ - ∫ x, g x ∂μ| ≤ 2 * C * √((klDiv ρ μ).toReal / 2) := by
  haveI := nonempty_of_isProbabilityMeasure ρ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary α))
  refine (abs_integral_sub_integral_le_tvDist hg hC).trans ?_
  exact mul_le_mul_of_nonneg_left (tvDist_le_sqrt_klDiv hkl) (by positivity)

/-- **Pinsker's inequality in both directions.** For probability measures `ρ, ρ'` with both
relative entropies finite, `2 ‖ρ − ρ'‖_TV ≤ √(KL(ρ‖ρ') + KL(ρ'‖ρ))`. -/
@[blueprint "lem:pinsker-both"
  (statement := /-- For probability measures $\rho,\rho'$ with $\KL(\rho\|\rho')$ and
    $\KL(\rho'\|\rho)$ finite, $\|\rho-\rho'\|_\TV^2
    \le\frac12\min\{\KL(\rho\|\rho'),\KL(\rho'\|\rho)\}$, hence
    $2\|\rho-\rho'\|_\TV\le\sqrt{\KL(\rho\|\rho')+\KL(\rho'\|\rho)}$. -/)]
theorem two_mul_tvDist_le_sqrt_add_klDiv (ρ ρ' : Measure α) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] (h : klDiv ρ ρ' ≠ ⊤) (h' : klDiv ρ' ρ ≠ ⊤) :
    2 * tvDist ρ ρ' ≤ √((klDiv ρ ρ').toReal + (klDiv ρ' ρ).toReal) := by
  have h1 := tvDist_le_sqrt_klDiv h
  have h2 := tvDist_le_sqrt_klDiv h'
  rw [tvDist_comm] at h2
  have ht : 0 ≤ tvDist ρ ρ' := tvDist_nonneg
  have h1' := (Real.le_sqrt ht (by positivity)).mp h1
  have h2' := (Real.le_sqrt ht (by positivity)).mp h2
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

end Pinsker

end InformationTheory
