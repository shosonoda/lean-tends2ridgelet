import Mathlib
import Architect
import FoML.Probability.McDiarmid

/-!
# McDiarmid's inequality in the bounded-difference form (material for FoML)

A wrapper around FoML's `mcdiarmid_inequality_pos_iid_of_const` /
`mcdiarmid_inequality_neg_iid_of_const` in the form used in textbooks: for a measurable
function `G` of `N` i.i.d. samples whose value changes by at most `c` when one sample point is
replaced,

  `P(G − 𝔼G ≥ ε) ≤ exp(−2ε²/(N c²))`  and  `P(G − 𝔼G ≤ −ε) ≤ exp(−2ε²/(N c²))`

(`measure_sub_integral_ge_le_of_bounded_difference`,
`measure_sub_integral_le_neg_le_of_bounded_difference`), together with the elementary
bounded-difference lemmas for suprema of empirical means (`abs_ciSup_sub_ciSup_le`,
`abs_iSup_const_sub_mean_update_le`, `abs_iSup_mean_sub_const_update_le`) which give the
bounded differences `2b/N` of the one-sided uniform deviations `sup_i (P f_i − P_N f_i)` of a
class bounded by `b`.

Everything is stated in the top-level namespace, as in FoML.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Bounded differences of suprema of empirical means -/

section BoundedDifference

variable {ι 𝒵 : Type*}

/-- Two suprema whose terms differ by at most `c` differ by at most `c`. -/
theorem abs_ciSup_sub_ciSup_le [Nonempty ι] {h h' : ι → ℝ} {c : ℝ}
    (hbdd : BddAbove (Set.range h)) (hbdd' : BddAbove (Set.range h'))
    (hd : ∀ i, |h i - h' i| ≤ c) : |(⨆ i, h i) - ⨆ i, h' i| ≤ c := by
  rw [abs_le]
  constructor
  · have : (⨆ i, h' i) ≤ (⨆ i, h i) + c := ciSup_le fun i => by
      linarith [(abs_le.mp (hd i)).1, le_ciSup hbdd i]
    linarith
  · have : (⨆ i, h i) ≤ (⨆ i, h' i) + c := ciSup_le fun i => by
      linarith [(abs_le.mp (hd i)).2, le_ciSup hbdd' i]
    linarith

/-- Replacing one sample point changes the sample mean of a function bounded by `b` by at most
`2b/N`. -/
theorem abs_mean_sub_mean_update_le_of_abs_le {N : ℕ} {g : 𝒵 → ℝ} {b : ℝ}
    (hb : ∀ z, |g z| ≤ b) (i : Fin N) (ω : Fin N → 𝒵) (z : 𝒵) :
    |(N : ℝ)⁻¹ * ∑ k, g (ω k) - (N : ℝ)⁻¹ * ∑ k, g (Function.update ω i z k)| ≤ 2 * b / N := by
  rw [← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk, sub_self])
      (fun h => absurd (Finset.mem_univ i) h),
    Function.update_self, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_sub _ _).trans (by linarith [hb (ω i), hb z])

/-- **Bounded differences of `sup_i (c_i − P_N f_i)`**: for a class bounded by `b` and constants
`|c_i| ≤ b`, replacing one sample point changes `sup_i (c_i − (1/N) ∑_k f_i(ω_k))` by at most
`2b/N`. -/
theorem abs_iSup_const_sub_mean_update_le [Nonempty ι] {N : ℕ} (f : ι → 𝒵 → ℝ) {b : ℝ}
    (hf' : ∀ i z, |f i z| ≤ b) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ b) (j : Fin N) (ω : Fin N → 𝒵)
    (z : 𝒵) :
    |(⨆ i, (c i - (N : ℝ)⁻¹ * ∑ k, f i (ω k))) -
      ⨆ i, (c i - (N : ℝ)⁻¹ * ∑ k, f i (Function.update ω j z k))| ≤ 2 * b / N := by
  have hmean : ∀ (i : ι) (ω : Fin N → 𝒵), |(N : ℝ)⁻¹ * ∑ k, f i (ω k)| ≤ b := by
    intro i ω
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    calc (N : ℝ)⁻¹ * |∑ k, f i (ω k)| ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, b :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hf' i (ω k))) (by positivity)
      _ ≤ b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos N with hN | hN
          · subst hN
            simp only [CharP.cast_eq_zero, inv_zero, zero_mul]
            exact (abs_nonneg _).trans (hc (Classical.arbitrary ι))
          · rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hbdd : ∀ ω : Fin N → 𝒵, BddAbove (Set.range fun i => c i - (N : ℝ)⁻¹ * ∑ k, f i (ω k)) :=
    fun ω => ⟨b + b, by
      rintro _ ⟨i, rfl⟩
      linarith [(abs_le.mp (hc i)).2, (abs_le.mp (hmean i ω)).1]⟩
  refine abs_ciSup_sub_ciSup_le (hbdd ω) (hbdd _) fun i => ?_
  rw [show (c i - (N : ℝ)⁻¹ * ∑ k, f i (ω k)) -
      (c i - (N : ℝ)⁻¹ * ∑ k, f i (Function.update ω j z k)) =
      -((N : ℝ)⁻¹ * ∑ k, f i (ω k) - (N : ℝ)⁻¹ * ∑ k, f i (Function.update ω j z k)) by ring,
    abs_neg]
  exact abs_mean_sub_mean_update_le_of_abs_le (hf' i) j ω z

/-- **Bounded differences of `sup_i (P_N f_i − c_i)`** (the other sign). -/
theorem abs_iSup_mean_sub_const_update_le [Nonempty ι] {N : ℕ} (f : ι → 𝒵 → ℝ) {b : ℝ}
    (hf' : ∀ i z, |f i z| ≤ b) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ b) (j : Fin N) (ω : Fin N → 𝒵)
    (z : 𝒵) :
    |(⨆ i, ((N : ℝ)⁻¹ * ∑ k, f i (ω k) - c i)) -
      ⨆ i, ((N : ℝ)⁻¹ * ∑ k, f i (Function.update ω j z k) - c i)| ≤ 2 * b / N := by
  have h := abs_iSup_const_sub_mean_update_le (fun i z => -f i z) (b := b)
    (fun i z => by rw [abs_neg]; exact hf' i z) (c := fun i => -c i)
    (fun i => by rw [abs_neg]; exact hc i) j ω z
  simp only [Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add, neg_add_eq_sub] at h
  exact h

end BoundedDifference

/-! ### McDiarmid's inequality for i.i.d. samples -/

section McDiarmid

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {N : ℕ} {μ : Measure 𝒵} [IsProbabilityMeasure μ]

local notation "μⁿ" => Measure.pi (fun _ : Fin N => μ)

/-- **McDiarmid's inequality** (upper tail) for a measurable function `G` of `N` i.i.d. samples
with bounded differences `c`: `P(G − 𝔼G ≥ ε) ≤ exp(−2ε²/(N c²))` (FoML's
`mcdiarmid_inequality_pos_iid_of_const` with the optimal parameter `t = 1/(N c²)`). -/
@[blueprint "lem:tofoml-mcdiarmid"
  (statement := /-- Let $G$ be a measurable function of $N$ i.i.d.\ samples $\omega_1,\dots,
    \omega_N\sim\mu$ such that replacing any single $\omega_k$ changes $G$ by at most $c>0$.
    Then for every $\varepsilon\ge0$,
    $\Prob\bigl(G-\E G\ge\varepsilon\bigr)\le\exp\bigl(-2\varepsilon^2/(Nc^2)\bigr)$ and
    $\Prob\bigl(G-\E G\le-\varepsilon\bigr)\le\exp\bigl(-2\varepsilon^2/(Nc^2)\bigr)$ (FoML's
    `mcdiarmid\_inequality\_pos\_iid\_of\_const` with $t=1/(Nc^2)$). -/)]
theorem measure_sub_integral_ge_le_of_bounded_difference [Nonempty 𝒵]
    {G : (Fin N → 𝒵) → ℝ} (hG : Measurable G) {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ (i : Fin N) (ω : Fin N → 𝒵) (z : 𝒵), |G ω - G (Function.update ω i z)| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) (hN : 0 < N) :
    (μⁿ {ω | G ω - ∫ ω', G ω' ∂μⁿ ≥ ε}).toReal ≤ Real.exp (-2 * ε ^ 2 / (N * c ^ 2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 1 / (N * c ^ 2) * (Fintype.card (Fin N) : ℝ) * c ^ 2 ≤ 1 := by
    rw [Fintype.card_fin]
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_one (by positivity)]
  have h := mcdiarmid_inequality_pos_iid_of_const (μ := μ) (X' := (id : 𝒵 → 𝒵)) measurable_id
    (f' := G) (c := c) hdiff hG hε (t := 1 / (N * c ^ 2)) ht
  have he : Real.exp (-2 * ε ^ 2 * (1 / (N * c ^ 2))) = Real.exp (-2 * ε ^ 2 / (N * c ^ 2)) := by
    congr 1
    ring
  rw [← he]
  exact h

/-- **McDiarmid's inequality** (lower tail): `P(G − 𝔼G ≤ −ε) ≤ exp(−2ε²/(N c²))` (FoML's
`mcdiarmid_inequality_neg_iid_of_const`). -/
theorem measure_sub_integral_le_neg_le_of_bounded_difference [Nonempty 𝒵]
    {G : (Fin N → 𝒵) → ℝ} (hG : Measurable G) {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ (i : Fin N) (ω : Fin N → 𝒵) (z : 𝒵), |G ω - G (Function.update ω i z)| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) (hN : 0 < N) :
    (μⁿ {ω | G ω - ∫ ω', G ω' ∂μⁿ ≤ -ε}).toReal ≤ Real.exp (-2 * ε ^ 2 / (N * c ^ 2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 1 / (N * c ^ 2) * (Fintype.card (Fin N) : ℝ) * c ^ 2 ≤ 1 := by
    rw [Fintype.card_fin]
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_one (by positivity)]
  have h := mcdiarmid_inequality_neg_iid_of_const (μ := μ) (X' := (id : 𝒵 → 𝒵)) measurable_id
    (f' := G) (c := c) hdiff hG hε (t := 1 / (N * c ^ 2)) ht
  have he : Real.exp (-2 * ε ^ 2 * (1 / (N * c ^ 2))) = Real.exp (-2 * ε ^ 2 / (N * c ^ 2)) := by
    congr 1
    ring
  rw [← he]
  exact h

end McDiarmid
