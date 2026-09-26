import Mathlib
import Architect

/-!
# Tail bounds for the real Gaussian distribution

One-dimensional Gaussian tail estimates for `gaussianReal μ v` (Mathlib's real Gaussian measure
with mean `μ` and variance `v : ℝ≥0`):

* `gaussianReal_zero_abs_gt_le`: the tail bound `𝒩(0, v)(|x| > t) ≤ e^{−t²/(2v)}` for `t ≥ 0`
  (from the density comparison `φ_v(x) ≤ e^{−t²/(2v)} φ_v(x − t)` for `0 ≤ t ≤ x`,
  `gaussianPDFReal_zero_le_of_le`, and the symmetry `𝒩(0, v)(0, ∞) ≤ 1/2`);
* `setIntegral_id_Ioi_gaussianReal_zero`: the partial first moment
  `∫_{x > t} x 𝒩(0, v)(dx) = √(v/(2π)) e^{−t²/(2v)}`;
* `integral_abs_indicator_gaussianReal_zero`, `integral_abs_indicator_gaussianReal_le`: the
  truncated absolute moments `∫ |x| 1_{|x| > t} 𝒩(0, v)(dx) = √(2v/π) e^{−t²/(2v)}` and, for
  `|m| ≤ m₀ ≤ T`, `∫ |x| 1_{|x| > T} 𝒩(m, v)(dx) ≤ (m₀ + √(2v/π)) e^{−(T − m₀)²/(2v)}`.

This material belongs upstream (Mathlib, `Mathlib/Probability/Distributions/Gaussian`).
-/

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {v : ℝ≥0}

/-- The pointwise density comparison behind the Gaussian tail bound: for `0 ≤ t ≤ x`,
`φ_v(x) ≤ e^{−t²/(2v)} φ_v(x − t)`, since `x² ≥ t² + (x − t)²`. -/
theorem gaussianPDFReal_zero_le_of_le (hv : v ≠ 0) {t x : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) :
    gaussianPDFReal 0 v x ≤ exp (-t ^ 2 / (2 * v)) * gaussianPDFReal t v x := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [gaussianPDFReal, sub_zero]
  rw [mul_left_comm]
  gcongr
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- The shifted tail comparison `𝒩(0, v)(t, ∞) ≤ e^{−t²/(2v)} 𝒩(0, v)(0, ∞)` for `t ≥ 0`. -/
theorem gaussianReal_zero_Ioi_le (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 v (Set.Ioi t) ≤
      ENNReal.ofReal (exp (-t ^ 2 / (2 * v))) * gaussianReal 0 v (Set.Ioi 0) := by
  have hshift : gaussianReal 0 v (Set.Ioi 0) = gaussianReal t v (Set.Ioi t) := by
    rw [← zero_add t, ← gaussianReal_map_add_const t,
      Measure.map_apply (measurable_add_const t) measurableSet_Ioi, zero_add]
    congr 1
    ext x
    simp
  rw [hshift, gaussianReal_apply _ hv, gaussianReal_apply _ hv,
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  refine setLIntegral_mono ((measurable_gaussianPDF _ _).const_mul _) fun x hx => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_zero_le_of_le hv ht (le_of_lt hx))

/-- By symmetry, `𝒩(0, v)(0, ∞) ≤ 1/2`. -/
theorem two_mul_gaussianReal_zero_Ioi_le (v : ℝ≥0) : 2 * gaussianReal 0 v (Set.Ioi 0) ≤ 1 := by
  have h1 : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg,
      Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have h2 : gaussianReal 0 v (Set.Ioi 0) ≤ gaussianReal 0 v (Set.Ici 0) :=
    measure_mono Set.Ioi_subset_Ici_self
  have h3 := measure_add_measure_compl (μ := gaussianReal 0 v) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [Set.compl_Ioi, measure_univ, h1] at h3
  calc 2 * gaussianReal 0 v (Set.Ioi 0)
      = gaussianReal 0 v (Set.Ioi 0) + gaussianReal 0 v (Set.Ioi 0) := two_mul _
    _ ≤ gaussianReal 0 v (Set.Ioi 0) + gaussianReal 0 v (Set.Ici 0) := by gcongr
    _ = 1 := h3

/-- **The Gaussian tail bound** `𝒩(0, v)(|x| > t) ≤ e^{−t²/(2v)}` for `t ≥ 0`. -/
@[blueprint "lem:gaussian-tail"
  (statement := /-- For $v>0$ and $t\ge0$, $\calN(0,v)(\{|x|>t\})=2\bar\Phi(t/\sqrt v)
    \le e^{-t^2/(2v)}$. (For $x\ge t\ge0$, $x^2\ge t^2+(x-t)^2$, so
    $\phi_v(x)\le e^{-t^2/(2v)}\phi_v(x-t)$; integrate over $x>t$ and use
    $\calN(0,v)(0,\infty)\le\tfrac12$.) -/)]
theorem gaussianReal_zero_abs_gt_le (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 v {x | t < |x|} ≤ ENNReal.ofReal (exp (-t ^ 2 / (2 * v))) := by
  have hset : {x : ℝ | t < |x|} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hIio : gaussianReal 0 v (Set.Iio (-t)) = gaussianReal 0 v (Set.Ioi t) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg,
      Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) :=
    Set.disjoint_left.mpr fun x hx hx' => by
      simp only [Set.mem_Ioi, Set.mem_Iio] at hx hx'
      linarith
  rw [hset, measure_union hdisj measurableSet_Iio, hIio, ← two_mul]
  calc 2 * gaussianReal 0 v (Set.Ioi t)
      ≤ 2 * (ENNReal.ofReal (exp (-t ^ 2 / (2 * v))) * gaussianReal 0 v (Set.Ioi 0)) := by
        gcongr
        exact gaussianReal_zero_Ioi_le hv ht
    _ = ENNReal.ofReal (exp (-t ^ 2 / (2 * v))) * (2 * gaussianReal 0 v (Set.Ioi 0)) := by ring
    _ ≤ ENNReal.ofReal (exp (-t ^ 2 / (2 * v))) * 1 := by
        gcongr
        exact two_mul_gaussianReal_zero_Ioi_le v
    _ = ENNReal.ofReal (exp (-t ^ 2 / (2 * v))) := mul_one _

/-- The Gaussian tail bound, real-valued. -/
theorem measureReal_gaussianReal_zero_abs_gt_le (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | t < |x|} ≤ exp (-t ^ 2 / (2 * v)) :=
  ENNReal.toReal_le_of_le_ofReal (exp_pos _).le (gaussianReal_zero_abs_gt_le hv ht)

/-- The partial first moment of the centered Gaussian:
`∫_{x > t} x 𝒩(0, v)(dx) = √(v/(2π)) e^{−t²/(2v)}` for `t ≥ 0` (the antiderivative of
`x e^{−x²/(2v)}` is `−v e^{−x²/(2v)}`). -/
@[blueprint "lem:gaussian-partial-moment"
  (statement := /-- For $v>0$ and $t\ge0$,
    $\int_t^\infty x\,\calN(0,v)(\dd x)=\sqrt{v/(2\pi)}\,e^{-t^2/(2v)}=v\,\phi_v(t)$. -/)]
theorem setIntegral_id_Ioi_gaussianReal_zero (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Set.Ioi t, x ∂gaussianReal 0 v = √(v / (2 * π)) * exp (-t ^ 2 / (2 * v)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : ∫ x in Set.Ioi t, x ∂gaussianReal 0 v =
      (√(2 * π * v))⁻¹ * ∫ x in Set.Ioi t, x * exp (-x ^ 2 / (2 * v)) := by
    rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul hv,
      ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
    congr 1
    funext x
    simp only [gaussianPDFReal, sub_zero, smul_eq_mul]
    by_cases hx : x ∈ Set.Ioi t
    · simp only [Set.indicator_of_mem hx]
      ring
    · simp only [Set.indicator_of_notMem hx, mul_zero]
  have h2 : ∫ x in Set.Ioi t, x * exp (-x ^ 2 / (2 * v)) = v * exp (-t ^ 2 / (2 * v)) := by
    have hderiv : ∀ x ∈ Set.Ioi t, HasDerivAt (fun x : ℝ => -(v : ℝ) * exp (-x ^ 2 / (2 * v)))
        (x * exp (-x ^ 2 / (2 * v))) x := by
      intro x _
      have hexp : ∀ y : ℝ, -(1 : ℝ) / (2 * v) * y ^ 2 = -y ^ 2 / (2 * v) := fun y => by ring
      have h := ((hasDerivAt_pow 2 x).const_mul (-(1 : ℝ) / (2 * v))).exp.const_mul (-(v : ℝ))
      simp only [hexp] at h
      refine h.congr_deriv ?_
      field_simp
      ring
    have hcont : ContinuousWithinAt (fun x : ℝ => -(v : ℝ) * exp (-x ^ 2 / (2 * v)))
        (Set.Ici t) t :=
      (by fun_prop : Continuous fun x : ℝ => -(v : ℝ) * exp (-x ^ 2 / (2 * v))).continuousWithinAt
    have hpos : ∀ x ∈ Set.Ioi t, 0 ≤ x * exp (-x ^ 2 / (2 * v)) := fun x hx =>
      mul_nonneg (ht.trans (le_of_lt hx)) (exp_pos _).le
    have hlim : Filter.Tendsto (fun x : ℝ => -(v : ℝ) * exp (-x ^ 2 / (2 * v))) Filter.atTop
        (nhds 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ => -x ^ 2 / (2 * v)) Filter.atTop Filter.atBot := by
        have h := (Filter.tendsto_pow_atTop (two_ne_zero)).atTop_mul_const
          (by positivity : (0 : ℝ) < 1 / (2 * v))
        refine (Filter.tendsto_neg_atTop_atBot.comp h).congr fun x => ?_
        simp only [Function.comp_apply]
        ring
      have := (Real.tendsto_exp_atBot.comp h0).const_mul (-(v : ℝ))
      simpa using this
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
    ring
  rw [h1, h2]
  have hs : √(2 * π * v) = √(2 * π) * √v := Real.sqrt_mul (by positivity) _
  have h2π : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hsv0 : 0 < √v := Real.sqrt_pos.mpr hv'
  have hsv : (v : ℝ) = √v * √v := (Real.mul_self_sqrt hv'.le).symm
  rw [Real.sqrt_div' _ (by positivity), hs]
  calc (√(2 * π) * √v)⁻¹ * (v * exp (-t ^ 2 / (2 * v)))
      = (√(2 * π) * √v)⁻¹ * (√v * √v * exp (-t ^ 2 / (2 * v))) := by rw [← hsv]
    _ = √v / √(2 * π) * exp (-t ^ 2 / (2 * v)) := by
        field_simp

/-- The truncated absolute moment of the centered Gaussian:
`∫ |x| 1_{|x| > t} 𝒩(0, v)(dx) = √(2v/π) e^{−t²/(2v)}` for `t ≥ 0` (symmetry). -/
theorem integral_abs_indicator_gaussianReal_zero (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, {x : ℝ | t < |x|}.indicator (fun x => |x|) x ∂gaussianReal 0 v =
      √(2 * v / π) * exp (-t ^ 2 / (2 * v)) := by
  have hint : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hI : Integrable (fun x : ℝ => (Set.Ioi t).indicator (fun x => x) x) (gaussianReal 0 v) :=
    hint.indicator measurableSet_Ioi
  have hsplit : ∀ x : ℝ, {x : ℝ | t < |x|}.indicator (fun x => |x|) x =
      (Set.Ioi t).indicator (fun x => x) x + (Set.Ioi t).indicator (fun x => x) (-x) := by
    intro x
    simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_Ioi]
    by_cases h1 : t < x
    · have h2 : ¬ t < -x := by linarith
      rw [if_pos h1, if_neg h2, if_pos (lt_abs.mpr (Or.inl h1)), abs_of_pos (by linarith),
        add_zero]
    · by_cases h2 : t < -x
      · rw [if_neg h1, if_pos h2, if_pos (lt_abs.mpr (Or.inr h2)), abs_of_neg (by linarith),
          zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (by rw [lt_abs]; tauto), add_zero]
  have hmeasI : Measurable fun x : ℝ => (Set.Ioi t).indicator (fun x => x) x :=
    measurable_id.indicator measurableSet_Ioi
  have hneg : ∫ x, (Set.Ioi t).indicator (fun x => x) (-x) ∂gaussianReal 0 v =
      ∫ x, (Set.Ioi t).indicator (fun x => x) x ∂gaussianReal 0 v := by
    have h := integral_map (μ := gaussianReal 0 v) measurable_neg.aemeasurable
      (f := fun x : ℝ => (Set.Ioi t).indicator (fun x => x) x) hmeasI.aestronglyMeasurable
    rw [gaussianReal_map_neg, neg_zero] at h
    exact h.symm
  have hI' : Integrable (fun x : ℝ => (Set.Ioi t).indicator (fun x => x) (-x))
      (gaussianReal 0 v) := by
    have hmap : Integrable (fun x : ℝ => (Set.Ioi t).indicator (fun x => x) x)
        ((gaussianReal 0 v).map fun x => -x) := by
      rw [gaussianReal_map_neg, neg_zero]; exact hI
    exact (integrable_map_measure hmeasI.aestronglyMeasurable measurable_neg.aemeasurable).mp hmap
  simp_rw [hsplit]
  rw [integral_add hI hI', hneg, ← two_mul, integral_indicator measurableSet_Ioi,
    setIntegral_id_Ioi_gaussianReal_zero hv ht, ← mul_assoc]
  congr 1
  have h4 : 2 * (v : ℝ) / π = 2 ^ 2 * (v / (2 * π)) := by
    field_simp
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **The truncated absolute moment of a Gaussian with bounded mean.** For `|m| ≤ m₀ ≤ T`,
`∫ |x| 1_{|x| > T} 𝒩(m, v)(dx) ≤ (m₀ + √(2v/π)) e^{−(T − m₀)²/(2v)}`. -/
@[blueprint "lem:gaussian-truncated-moment"
  (statement := /-- Let $v>0$, $|m|\le m_0\le T$ and $X\sim\calN(m,v)$. Then
    $\E\bigl[|X|\,1_{\{|X|>T\}}\bigr]\le\bigl(m_0+\sqrt{2v/\pi}\bigr)e^{-(T-m_0)^2/(2v)}$.
    (Write $X=m+W$ with $W\sim\calN(0,v)$: $|X|>T$ forces $|W|>t:=T-m_0$ and $|X|\le m_0+|W|$, so
    the left side is at most $m_0\Prob(|W|>t)+\E[|W|1_{\{|W|>t\}}]$, and
    Lemmas~\ref{lem:gaussian-tail} and~\ref{lem:gaussian-partial-moment} bound the two terms.) -/)]
theorem integral_abs_indicator_gaussianReal_le (hv : v ≠ 0) {m m₀ T : ℝ} (hm : |m| ≤ m₀)
    (hT : m₀ ≤ T) :
    ∫ x, {x : ℝ | T < |x|}.indicator (fun x => |x|) x ∂gaussianReal m v ≤
      (m₀ + √(2 * v / π)) * exp (-(T - m₀) ^ 2 / (2 * v)) := by
  set t := T - m₀ with ht_def
  have ht : 0 ≤ t := by linarith
  have hm0 : 0 ≤ m₀ := (abs_nonneg _).trans hm
  have hint : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hmeasT : MeasurableSet {x : ℝ | T < |x|} := measurableSet_lt measurable_const measurable_abs
  have hmeast : MeasurableSet {x : ℝ | t < |x|} := measurableSet_lt measurable_const measurable_abs
  have hmeasg : Measurable fun x : ℝ => {x : ℝ | T < |x|}.indicator (fun x => |x|) x :=
    measurable_abs.indicator hmeasT
  have hshift : ∫ x, {x : ℝ | T < |x|}.indicator (fun x => |x|) x ∂gaussianReal m v =
      ∫ w, {x : ℝ | T < |x|}.indicator (fun x => |x|) (w + m) ∂gaussianReal 0 v := by
    rw [← integral_map (measurable_add_const m).aemeasurable hmeasg.aestronglyMeasurable,
      gaussianReal_map_add_const, zero_add]
  have hpt : ∀ w : ℝ, {x : ℝ | T < |x|}.indicator (fun x => |x|) (w + m) ≤
      {x : ℝ | t < |x|}.indicator (fun x => m₀ + |x|) w := by
    intro w
    have habs := abs_add_le w m
    by_cases h : T < |w + m|
    · have h' : t < |w| := by
        rw [ht_def]
        linarith
      have hmem : w + m ∈ {x : ℝ | T < |x|} := h
      have hmem' : w ∈ {x : ℝ | t < |x|} := h'
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      linarith
    · have hmem : w + m ∉ {x : ℝ | T < |x|} := h
      rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun x _ => by positivity) _
  have hintS : Integrable (fun w : ℝ => {x : ℝ | t < |x|}.indicator (fun x => m₀ + |x|) w)
      (gaussianReal 0 v) :=
    ((integrable_const m₀).add hint.abs).indicator hmeast
  have hL : Integrable (fun w : ℝ => {x : ℝ | T < |x|}.indicator (fun x => |x|) (w + m))
      (gaussianReal 0 v) := by
    refine (hint.add (integrable_const m)).abs.mono'
      (hmeasg.comp (measurable_add_const m)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => abs_nonneg x) _)]
    exact Set.indicator_le_self' (fun x _ => abs_nonneg x) _
  have hsum : ∫ w, {x : ℝ | t < |x|}.indicator (fun x => m₀ + |x|) w ∂gaussianReal 0 v =
      m₀ * (gaussianReal 0 v).real {x : ℝ | t < |x|} +
        ∫ w, {x : ℝ | t < |x|}.indicator (fun x => |x|) w ∂gaussianReal 0 v := by
    have h : (fun w : ℝ => {x : ℝ | t < |x|}.indicator (fun x => m₀ + |x|) w) =
        fun w => {x : ℝ | t < |x|}.indicator (fun _ => m₀) w +
          {x : ℝ | t < |x|}.indicator (fun x => |x|) w := by
      funext w
      by_cases hw : w ∈ {x : ℝ | t < |x|}
      · simp only [Set.indicator_of_mem hw]
      · simp only [Set.indicator_of_notMem hw, add_zero]
    rw [h, integral_add ((integrable_const m₀).indicator hmeast) (hint.abs.indicator hmeast),
      integral_indicator_const _ hmeast, smul_eq_mul, mul_comm]
  calc ∫ x, {x : ℝ | T < |x|}.indicator (fun x => |x|) x ∂gaussianReal m v
      = ∫ w, {x : ℝ | T < |x|}.indicator (fun x => |x|) (w + m) ∂gaussianReal 0 v := hshift
    _ ≤ ∫ w, {x : ℝ | t < |x|}.indicator (fun x => m₀ + |x|) w ∂gaussianReal 0 v :=
        integral_mono hL hintS hpt
    _ = m₀ * (gaussianReal 0 v).real {x : ℝ | t < |x|} +
        ∫ w, {x : ℝ | t < |x|}.indicator (fun x => |x|) w ∂gaussianReal 0 v := hsum
    _ ≤ m₀ * exp (-t ^ 2 / (2 * v)) + √(2 * v / π) * exp (-t ^ 2 / (2 * v)) := by
        rw [integral_abs_indicator_gaussianReal_zero hv ht]
        gcongr
        exact measureReal_gaussianReal_zero_abs_gt_le hv ht
    _ = (m₀ + √(2 * v / π)) * exp (-(T - m₀) ^ 2 / (2 * v)) := by ring

end ProbabilityTheory
