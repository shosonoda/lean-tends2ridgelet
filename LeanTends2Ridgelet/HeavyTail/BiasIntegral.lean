import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.HeavyTail
import LeanTends2Ridgelet.ToMathlib.Tanh

/-!
# Heavy-tailed hidden laws: normalization, the bias integral and the sign-network kernel

The elementary computations of Section 12 of the paper:

* `lem:normalizing-L`: `∫_{B_L} |w|^{α−1} dw db = 4 L M_L = Z_L`, so that the truncated
  homogeneous law `ν_0^{(L)}` is a probability measure (`isProbabilityMeasure_truncatedLaw`),
  and the mass of the ridge event `ν_0^{(L)}{|b| ≤ |w|} = c_α (1 − L^{−2−2α}) / (1 − L^{−2α})`
  (`truncatedLaw_ridge`);
* `lem:bias-integral`: the hyperbolic identity
  `1 − tanh(u₁ − b) tanh(u₂ − b) = cosh s / (cosh(b − u₁) cosh(b − u₂))`, `s = u₁ − u₂`, the
  integral `∫_ℝ db / (cosh(b − u₁) cosh(b − u₂)) = 2s / sinh s` and hence
  `∫_ℝ [1 − tanh(u₁ − b) tanh(u₂ − b)] db = 2 s coth s` (`= 2` at `s = 0`), together with
  `2 s coth s = 2|s| + 4|s| / (e^{2|s|} − 1)`;
* `rem:sign-network` (`eq:sign-kernel`): the kernel of the sign feature with the uniform
  threshold law `U[−ℓ_α, ℓ_α]` is the limit kernel `K^{(∞)}(x, x') = 1 − c_α |x − x'|` on
  `[−1, 1]²`;
* `lem:bias-truncation`: `0 ≤ E_L(w; x, x') ≤ 4 e^{−2(L − |w|)}` for `|x|, |x'| ≤ 1`,
  `|w| ≤ L`.

The integral over the whole line is computed by the fundamental theorem of calculus with limits
(`MeasureTheory.integral_of_hasDerivAt_of_tendsto`): the integrand
`1 / (cosh(b − u₁) cosh(b − u₂))` is `(tanh(b − u₂) − tanh(b − u₁)) / sinh s`, whose
antiderivative `log cosh(b − u₂) − log cosh(b − u₁)` tends to `±s` at `±∞`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

/-! ### Hyperbolic preliminaries -/

/-- `1 + y² ≤ 4 cosh y`. -/
theorem one_add_sq_le_four_mul_cosh (y : ℝ) : 1 + y ^ 2 ≤ 4 * Real.cosh y := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
  have h2 := (Real.exp_pos (-|y|)).le
  rw [sq_abs] at h1
  linarith [abs_nonneg y]

/-- `1 / cosh y ≤ 4 / (1 + y²)`, the integrable majorant used for the bias integral. -/
theorem inv_cosh_le_four_mul_inv_one_add_sq (y : ℝ) :
    (Real.cosh y)⁻¹ ≤ 4 * (1 + y ^ 2)⁻¹ := by
  have hc := Real.cosh_pos y
  have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hc hp]
  linarith [one_add_sq_le_four_mul_cosh y]

/-- `1 − tanh² c = 1 / cosh² c`. -/
theorem one_sub_tanh_sq_eq (c : ℝ) : 1 - Real.tanh c ^ 2 = ((Real.cosh c) ^ 2)⁻¹ := by
  have hc := (Real.cosh_pos c).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_comm, inv_eq_iff_eq_inv]
  field_simp
  rw [Real.cosh_sq_sub_sinh_sq]

/-- `sech² c = 1 − tanh² c ≤ 4 e^{−2c}`. -/
theorem one_sub_tanh_sq_le (c : ℝ) : 1 - Real.tanh c ^ 2 ≤ 4 * Real.exp (-(2 * c)) := by
  rw [one_sub_tanh_sq_eq]
  have hc := Real.cosh_pos c
  have h2 : Real.exp c / 2 ≤ Real.cosh c := by
    rw [Real.cosh_eq]; linarith [(Real.exp_pos (-c)).le]
  have h3 : (Real.cosh c)⁻¹ ≤ 2 * Real.exp (-c) := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ hc]
    have := Real.exp_pos c
    calc (1 : ℝ) = 2 * (Real.exp c)⁻¹ * (Real.exp c / 2) := by field_simp
      _ ≤ 2 * (Real.exp c)⁻¹ * Real.cosh c := by gcongr
  have h4 : (0 : ℝ) ≤ (Real.cosh c)⁻¹ := by positivity
  calc ((Real.cosh c) ^ 2)⁻¹ = (Real.cosh c)⁻¹ ^ 2 := by rw [inv_pow]
    _ ≤ (2 * Real.exp (-c)) ^ 2 := by gcongr
    _ = 4 * Real.exp (-(2 * c)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

/-- `0 ≤ 1 − tanh a · tanh a'`. -/
theorem one_sub_tanh_mul_tanh_nonneg (a a' : ℝ) : 0 ≤ 1 - Real.tanh a * Real.tanh a' := by
  have h : Real.tanh a * Real.tanh a' ≤ 1 := by
    calc Real.tanh a * Real.tanh a' ≤ |Real.tanh a * Real.tanh a'| := le_abs_self _
      _ = |Real.tanh a| * |Real.tanh a'| := abs_mul _ _
      _ ≤ 1 := mul_le_one₀ (Real.abs_tanh_le_one a) (abs_nonneg _) (Real.abs_tanh_le_one a')
  linarith

/-- `tanh` is strictly increasing (its derivative `1 − tanh²` is positive). -/
theorem tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [Real.deriv_tanh]; linarith [Real.tanh_sq_lt_one x]

/-- `tanh a ≤ tanh b ↔ a ≤ b`. -/
theorem tanh_le_tanh {a b : ℝ} : Real.tanh a ≤ Real.tanh b ↔ a ≤ b := tanh_strictMono.le_iff_le

/-- `0 ≤ tanh c` for `0 ≤ c`. -/
theorem tanh_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ Real.tanh c := by
  simpa [Real.tanh_zero] using tanh_le_tanh.mpr hc

/-- For `a, a' ≤ −c ≤ 0`: `1 − tanh a · tanh a' ≤ 1 − tanh² c` (both factors are
`≤ −tanh c ≤ 0`, so their product is `≥ tanh² c`). -/
theorem one_sub_tanh_mul_tanh_le_of_le_neg {a a' c : ℝ} (hc : 0 ≤ c) (ha : a ≤ -c)
    (ha' : a' ≤ -c) : 1 - Real.tanh a * Real.tanh a' ≤ 1 - Real.tanh c ^ 2 := by
  have hT := tanh_nonneg hc
  have h1 : Real.tanh a ≤ -Real.tanh c := by rw [← Real.tanh_neg]; exact tanh_le_tanh.mpr ha
  have h2 : Real.tanh a' ≤ -Real.tanh c := by rw [← Real.tanh_neg]; exact tanh_le_tanh.mpr ha'
  have h3 : Real.tanh c * Real.tanh c ≤ (-Real.tanh a) * (-Real.tanh a') :=
    mul_le_mul (by linarith) (by linarith) hT (by linarith)
  nlinarith

/-- For `a, a' ≥ c ≥ 0`: `1 − tanh a · tanh a' ≤ 1 − tanh² c`. -/
theorem one_sub_tanh_mul_tanh_le_of_le {a a' c : ℝ} (hc : 0 ≤ c) (ha : c ≤ a) (ha' : c ≤ a') :
    1 - Real.tanh a * Real.tanh a' ≤ 1 - Real.tanh c ^ 2 := by
  have := one_sub_tanh_mul_tanh_le_of_le_neg hc (a := -a) (a' := -a') (by linarith) (by linarith)
  simpa [Real.tanh_neg] using this

/-- `tanh A − tanh B = sinh(A − B) / (cosh A cosh B)`. -/
theorem tanh_sub_tanh (A B : ℝ) :
    Real.tanh A - Real.tanh B = Real.sinh (A - B) / (Real.cosh A * Real.cosh B) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_sub_div _ _ (Real.cosh_pos A).ne' (Real.cosh_pos B).ne', Real.sinh_sub]

/-- `log cosh y = y + log(1 + e^{−2y}) − log 2`. -/
theorem log_cosh_eq_add (y : ℝ) :
    Real.log (Real.cosh y) = y + Real.log (1 + Real.exp (-(2 * y))) - Real.log 2 := by
  have h : Real.cosh y = Real.exp y * (1 + Real.exp (-(2 * y))) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]; ring_nf
  have h1 : (0 : ℝ) < 1 + Real.exp (-(2 * y)) := by positivity
  rw [h, Real.log_div (by positivity) two_ne_zero, Real.log_mul (Real.exp_pos y).ne' h1.ne',
    Real.log_exp]

/-- `log cosh y = −y + log(1 + e^{2y}) − log 2`. -/
theorem log_cosh_eq_neg_add (y : ℝ) :
    Real.log (Real.cosh y) = -y + Real.log (1 + Real.exp (2 * y)) - Real.log 2 := by
  rw [← Real.cosh_neg, log_cosh_eq_add]; ring_nf

/-- The derivative of `log cosh` is `tanh`. -/
theorem hasDerivAt_log_cosh (y : ℝ) :
    HasDerivAt (fun y => Real.log (Real.cosh y)) (Real.tanh y) y := by
  have := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at this

/-- `log(1 + e^{−2y}) → 0` as `y → ∞`. -/
theorem tendsto_log_one_add_exp_neg_atTop :
    Tendsto (fun y : ℝ => Real.log (1 + Real.exp (-(2 * y)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => -(2 * y)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos)
  have h2 : Tendsto (fun y : ℝ => 1 + Real.exp (-(2 * y))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_add 1
  have h3 : Tendsto Real.log (𝓝 1) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto
  exact h3.comp h2

/-- `log(1 + e^{2y}) → 0` as `y → −∞`. -/
theorem tendsto_log_one_add_exp_atBot :
    Tendsto (fun y : ℝ => Real.log (1 + Real.exp (2 * y))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 2 * y) atBot atBot := tendsto_id.const_mul_atBot two_pos
  have h2 : Tendsto (fun y : ℝ => 1 + Real.exp (2 * y)) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_add 1
  have h3 : Tendsto Real.log (𝓝 1) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto
  exact h3.comp h2

/-- `tanh y = 1 − 2 / (e^{2y} + 1)`. -/
theorem tanh_eq_one_sub (y : ℝ) : Real.tanh y = 1 - 2 * (Real.exp (2 * y) + 1)⁻¹ := by
  rw [Real.tanh_eq, Real.exp_neg]
  have hE := Real.exp_pos y
  have h2 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [h2]
  field_simp
  ring

/-- `tanh y → 1` as `y → ∞`. -/
theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (2 * y) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have h2 : Tendsto (fun y : ℝ => 1 - 2 * (Real.exp (2 * y) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul 2 |>.const_sub 1
  exact h2.congr fun y => (tanh_eq_one_sub y).symm

/-- `tanh y → −1` as `y → −∞`. -/
theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (2 * y) + 1) atBot (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)).add_const 1
  have h2 : Tendsto (fun y : ℝ => 1 - 2 * (Real.exp (2 * y) + 1)⁻¹) atBot (𝓝 (1 - 2 * (0 + 1)⁻¹)) :=
    ((h1.inv₀ (by norm_num)).const_mul 2).const_sub 1
  norm_num at h2
  exact h2.congr fun y => (tanh_eq_one_sub y).symm

/-! ### The function `s coth s` -/

/-- `xcoth 0 = 1`. -/
@[simp] theorem xcoth_zero : xcoth 0 = 1 := by simp [xcoth]

/-- `xcoth s = s cosh s / sinh s` for `s ≠ 0`. -/
theorem xcoth_of_ne_zero {s : ℝ} (hs : s ≠ 0) : xcoth s = s * Real.cosh s / Real.sinh s := by
  simp [xcoth, hs]

/-- `s coth s` is even. -/
theorem xcoth_neg (s : ℝ) : xcoth (-s) = xcoth s := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [xcoth_of_ne_zero (neg_ne_zero.mpr hs), xcoth_of_ne_zero hs, Real.cosh_neg, Real.sinh_neg,
      neg_mul, neg_div_neg_eq]

/-- `xcoth |s| = xcoth s`. -/
theorem xcoth_abs (s : ℝ) : xcoth |s| = xcoth s := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, xcoth_neg]

/-- `s coth s = s + 2s / (e^{2s} − 1)` for `s > 0`. -/
theorem xcoth_eq_of_pos {s : ℝ} (hs : 0 < s) :
    xcoth s = s + 2 * s / (Real.exp (2 * s) - 1) := by
  rw [xcoth_of_ne_zero hs.ne', Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have hE : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hE0 : 0 < Real.exp s := Real.exp_pos s
  have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h3 : Real.exp s - (Real.exp s)⁻¹ ≠ 0 := by
    have : (Real.exp s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
    linarith
  have h4 : Real.exp s ^ 2 - 1 ≠ 0 := by nlinarith
  rw [h2]
  field_simp
  ring

/-- The identity `2 s coth s = 2|s| + 4|s| / (e^{2|s|} − 1)` of `eq:bias-integral-2`
(`s ≠ 0`). -/
@[blueprint "lem:ht-xcoth-identity"
  (statement := /-- For $s\ne0$, $2s\coth s=2|s|+\frac{4|s|}{e^{2|s|}-1}$
    \eqref{eq:bias-integral-2}. -/)]
theorem two_mul_xcoth_eq {s : ℝ} (hs : s ≠ 0) :
    2 * xcoth s = 2 * |s| + 4 * |s| / (Real.exp (2 * |s|) - 1) := by
  rw [← xcoth_abs, xcoth_eq_of_pos (abs_pos.mpr hs)]
  ring

/-! ### The normalizing constant (`lem:normalizing-L`) -/

/-- The box is the product of the annulus and the bias interval. -/
theorem boxL_eq_prod (L : ℝ) : boxL L = annulusL L ×ˢ Icc (-L) L := by
  ext ⟨w, b⟩
  simp [boxL, annulusL, abs_le, and_assoc]

/-- The annulus is the union of two closed intervals. -/
theorem annulusL_eq (L : ℝ) (hL : 0 < L) :
    annulusL L = Icc (-L) (-(1 / L)) ∪ Icc (1 / L) L := by
  have h : 0 < 1 / L := by positivity
  ext w
  simp only [annulusL, mem_setOf_eq, mem_union, mem_Icc, abs_le, le_abs]
  constructor
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact Or.inr ⟨h1, h3⟩
    · exact Or.inl ⟨h2, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inr (by linarith), h1, by linarith⟩
    · exact ⟨Or.inl h1, by linarith, h2⟩

/-- The annulus is compact. -/
theorem isCompact_annulusL (L : ℝ) (hL : 0 < L) : IsCompact (annulusL L) := by
  rw [annulusL_eq L hL]; exact isCompact_Icc.union isCompact_Icc

/-- The annulus is measurable. -/
theorem measurableSet_annulusL (L : ℝ) (hL : 0 < L) : MeasurableSet (annulusL L) :=
  (isCompact_annulusL L hL).isClosed.measurableSet

/-- The box is compact. -/
theorem isCompact_boxL (L : ℝ) (hL : 0 < L) : IsCompact (boxL L) := by
  rw [boxL_eq_prod]; exact (isCompact_annulusL L hL).prod isCompact_Icc

/-- The box is measurable. -/
theorem measurableSet_boxL (L : ℝ) (hL : 0 < L) : MeasurableSet (boxL L) :=
  (isCompact_boxL L hL).isClosed.measurableSet

/-- `|w|^{α−1}` is integrable on the annulus (it is continuous there, `|w| ≥ 1/L > 0`). -/
theorem integrableOn_abs_rpow_annulusL (α L : ℝ) (hL : 0 < L) :
    IntegrableOn (fun w : ℝ => |w| ^ (α - 1)) (annulusL L) := by
  refine ContinuousOn.integrableOn_compact (isCompact_annulusL L hL) ?_
  refine continuous_abs.continuousOn.rpow_const fun w hw => Or.inl ?_
  have h : 0 < 1 / L := by positivity
  exact (lt_of_lt_of_le h hw.1).ne'

/-- `|w|^{α−1}` is integrable on the box. -/
theorem integrableOn_abs_rpow_boxL (α L : ℝ) (hL : 0 < L) :
    IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (α - 1)) (boxL L) := by
  refine ContinuousOn.integrableOn_compact (isCompact_boxL L hL) ?_
  refine continuous_fst.abs.continuousOn.rpow_const fun p hp => Or.inl ?_
  have h : 0 < 1 / L := by positivity
  exact (lt_of_lt_of_le h hp.1).ne'

/-- `∫_{1/L}^L w^{α−1} dw = M_L` (`lem:normalizing-L`). -/
theorem integral_rpow_annulus_pos (α L : ℝ) (hα : 0 < α) (hL : 0 < L) :
    ∫ w in (1 / L)..L, w ^ (α - 1) = MLconst α L := by
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, MLconst, one_div,
    Real.inv_rpow hL.le, ← Real.rpow_neg hL.le]

/-- `∫_{1/L ≤ |w| ≤ L} |w|^{α−1} dw = 2 M_L` (`lem:normalizing-L`). -/
@[blueprint "lem:ht-integral-annulus"
  (statement := /-- For $\alpha>0$ and $L\ge1$,
    $\int_{1/L\le|w|\le L}|w|^{\alpha-1}\dd w=2M_L$ (Lemma~\ref{lem:normalizing-L}). -/)]
theorem integral_annulusL (α L : ℝ) (hα : 0 < α) (hL : 1 ≤ L) :
    ∫ w in annulusL L, |w| ^ (α - 1) = 2 * MLconst α L := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 < 1 / L := by positivity
  have h1L : 1 / L ≤ L := by
    rw [div_le_iff₀ hL0]; nlinarith
  /-- Step 1: split the annulus into the two intervals. -/
  have hint := integrableOn_abs_rpow_annulusL α L hL0
  rw [annulusL_eq L hL0] at hint ⊢
  rw [setIntegral_union (Set.disjoint_left.mpr fun w hw hw' => by
        simp only [mem_Icc] at hw hw'; linarith) measurableSet_Icc
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)]
  /-- Step 2: the positive part is `∫_{1/L}^L w^{α−1} dw = M_L`. -/
  have hpos : ∫ w in Icc (1 / L) L, |w| ^ (α - 1) = MLconst α L := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1L,
      ← integral_rpow_annulus_pos α L hα hL0]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le h1L] at hw
    exact congrArg (· ^ (α - 1)) (abs_of_pos (lt_of_lt_of_le h1 hw.1))
  /-- Step 3: the negative part equals the positive one by `w ↦ −w`. -/
  have hneg : ∫ w in Icc (-L) (-(1 / L)), |w| ^ (α - 1) = MLconst α L := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_neg (fun w => |w| ^ (α - 1))]
    simp only [abs_neg]
    rw [← hpos, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1L]
  rw [hpos, hneg]; ring

/-- `∫_{B_L} |w|^{α−1} dw db = 4 L M_L = Z_L` (`lem:normalizing-L`, `eq:Z-L`). -/
@[blueprint "lem:normalizing-L"
  (statement := /-- With $M_L:=\int_{1/L}^Lw^{\alpha-1}\dd w=\frac{L^\alpha-L^{-\alpha}}\alpha$,
    $Z_L=\int_{B_L}|w|^{\alpha-1}\dd w\dd b=2L\cdot2M_L=4LM_L
    =\frac{4L(L^\alpha-L^{-\alpha})}\alpha$ \eqref{eq:Z-L}. -/)]
theorem integral_boxL (α L : ℝ) (hα : 0 < α) (hL : 1 ≤ L) :
    ∫ p in boxL L, |p.1| ^ (α - 1) = ZL α L := by
  have hL0 : 0 < L := by linarith
  /-- Step 1: the box is a product and the integrand depends on `w` alone. -/
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun w : ℝ => |w| ^ (α - 1)) (fun _ : ℝ => (1 : ℝ)) (annulusL L) (Icc (-L) L)
  simp only [mul_one] at h
  rw [boxL_eq_prod, Measure.volume_eq_prod, h, integral_annulusL α L hα hL]
  /-- Step 2: the bias interval has length `2L`. -/
  rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul, mul_one, ZL]
  ring

/-- `M_L > 0` for `L > 1`. -/
theorem MLconst_pos (α L : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 < MLconst α L := by
  unfold MLconst
  apply div_pos _ hα
  have := Real.rpow_lt_rpow_of_exponent_lt hL (show -α < α by linarith)
  linarith

/-- `Z_L > 0` for `L > 1`. -/
theorem ZL_pos (α L : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 < ZL α L := by
  unfold ZL; have := MLconst_pos α L hα hL; positivity

/-- The truncated homogeneous law is a probability measure (`lem:normalizing-L`). -/
@[blueprint "lem:ht-truncated-law-probability"
  (statement := /-- For $\alpha>0$ and $L>1$, $\nu_0^{(L)}$ is a probability measure:
    $\int_{B_L}|w|^{\alpha-1}\dd w\dd b=Z_L$ (Lemma~\ref{lem:normalizing-L}). -/)]
theorem isProbabilityMeasure_truncatedLaw (α L : ℝ) (hα : 0 < α) (hL : 1 < L) :
    IsProbabilityMeasure (truncatedLaw α L) := by
  have hZ := ZL_pos α L hα hL
  constructor
  rw [truncatedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  /-- Step 1: the lower integral is the Bochner integral of the nonnegative density. -/
  have hint : Integrable (fun p : ℝ × ℝ => |p.1| ^ (α - 1) / ZL α L)
      (volume.restrict (boxL L)) :=
    (integrableOn_abs_rpow_boxL α L (by linarith)).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun p => by
      simp only [Pi.zero_apply]
      exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hZ.le)]
  /-- Step 2: `∫_{B_L} |w|^{α−1} = Z_L`. -/
  rw [integral_div, integral_boxL α L hα hL.le, div_self hZ.ne', ENNReal.ofReal_one]

/-- The algebraic identity behind the mass of the ridge event:
`4 M_{α+1,L} / Z_L = c_α (1 − L^{−2−2α}) / (1 − L^{−2α})`. -/
theorem ridge_mass_eq (α L : ℝ) (hα : 0 < α) (hL : 1 < L) :
    2 * (2 * MLconst (α + 1) L) / ZL α L =
      cAlpha α * (1 - L ^ (-2 - 2 * α)) / (1 - L ^ (-(2 * α))) := by
  have hL0 : 0 < L := by linarith
  have hA1 : 1 < L ^ α := Real.one_lt_rpow hL hα
  have hA : 0 < L ^ α := by linarith
  have e1 : L ^ (α + 1) = L ^ α * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have e2 : L ^ (-(α + 1)) = (L ^ α * L)⁻¹ := by rw [Real.rpow_neg hL0.le, e1]
  have e3 : L ^ (-α) = (L ^ α)⁻¹ := Real.rpow_neg hL0.le α
  have e4 : L ^ (-2 - 2 * α) = ((L ^ α * L)⁻¹) ^ 2 := by
    rw [show -2 - 2 * α = (-(α + 1)) * 2 by ring, Real.rpow_mul hL0.le, e2, Real.rpow_two]
  have e5 : L ^ (-(2 * α)) = ((L ^ α)⁻¹) ^ 2 := by
    rw [show -(2 * α) = (-α) * 2 by ring, Real.rpow_mul hL0.le, e3, Real.rpow_two]
  have h1 : L ^ α - (L ^ α)⁻¹ ≠ 0 := by
    have : (L ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
    linarith
  have h2 : 1 - ((L ^ α)⁻¹) ^ 2 ≠ 0 := by
    have : (L ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
    have : 0 < (L ^ α)⁻¹ := by positivity
    nlinarith
  simp only [MLconst, ZL, cAlpha]
  rw [e1, e2, e3, e4, e5]
  field_simp
  ring

/-- **The mass of the ridge event** (`lem:normalizing-L`, `eq:Z-L`): the event `{|b| ≤ |w|}`
that the ridge `wx = b` meets `[−1, 1]` has `ν_0^{(L)}`-mass
`c_α (1 − L^{−2−2α}) / (1 − L^{−2α})`, which tends to `c_α` as `L → ∞`. -/
@[blueprint "lem:ht-ridge-event"
  (statement := /-- For $\alpha>0$ and $L>1$,
    $\nu_0^{(L)}\bigl(\{|b|\le|w|\}\bigr)=\frac\alpha{1+\alpha}\cdot
    \frac{1-L^{-2-2\alpha}}{1-L^{-2\alpha}}$ \eqref{eq:Z-L}; it tends to $c_\alpha$ as
    $L\to\infty$. -/)]
theorem truncatedLaw_ridge (α L : ℝ) (hα : 0 < α) (hL : 1 < L) :
    truncatedLaw α L {p : ℝ × ℝ | |p.2| ≤ |p.1|} =
      ENNReal.ofReal (cAlpha α * (1 - L ^ (-2 - 2 * α)) / (1 - L ^ (-(2 * α)))) := by
  have hL0 : 0 < L := by linarith
  have hZ := ZL_pos α L hα hL
  have hT : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ |p.1|} :=
    measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable
  set T := {p : ℝ × ℝ | |p.2| ≤ |p.1|} ∩ boxL L with hTdef
  have hT' : MeasurableSet T := hT.inter (measurableSet_boxL L hL0)
  /-- Step 1: the mass is the Bochner integral of the density over `{|b| ≤ |w|} ∩ B_L`. -/
  rw [truncatedLaw, withDensity_apply _ hT, Measure.restrict_restrict hT]
  have hint0 : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (α - 1) / ZL α L) (boxL L) :=
    (integrableOn_abs_rpow_boxL α L hL0).div_const _
  have hint : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (α - 1) / ZL α L) T :=
    hint0.mono_set inter_subset_right
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun p => by
      simp only [Pi.zero_apply]; exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hZ.le)]
  rw [integral_div, ← ridge_mass_eq α L hα hL]
  congr 2
  /-- Step 2: Fubini: the inner integral in `b` over `[−|w|, |w|]` gives `2|w|^α` on the
  annulus. -/
  have hg : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (α - 1)) T :=
    (integrableOn_abs_rpow_boxL α L hL0).mono_set inter_subset_right
  rw [← integral_indicator hT']
  have hg' : Integrable (T.indicator fun p : ℝ × ℝ => |p.1| ^ (α - 1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hT').mpr hg
  rw [Measure.volume_eq_prod, integral_prod _ hg']
  have hinner : ∀ w : ℝ, ∫ b : ℝ, T.indicator (fun p : ℝ × ℝ => |p.1| ^ (α - 1)) (w, b) =
      (annulusL L).indicator (fun w => 2 * |w| ^ α) w := by
    intro w
    by_cases hw : w ∈ annulusL L
    · have hwL : |w| ≤ L := hw.2
      have hw0 : |w| ≠ 0 := by
        have : 0 < 1 / L := by positivity
        exact (lt_of_lt_of_le this hw.1).ne'
      have h : (fun b : ℝ => T.indicator (fun p : ℝ × ℝ => |p.1| ^ (α - 1)) (w, b)) =
          (Icc (-|w|) |w|).indicator fun _ => |w| ^ (α - 1) := by
        funext b
        simp only [indicator, hTdef, mem_inter_iff, mem_setOf_eq, boxL, mem_Icc]
        by_cases hb : |b| ≤ |w|
        · rw [if_pos ⟨hb, hw.1, hwL, hb.trans hwL⟩, if_pos (abs_le.mp hb)]
        · rw [if_neg (fun h => hb h.1), if_neg (fun h => hb (abs_le.mpr h))]
      rw [h, integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [abs_nonneg w]), smul_eq_mul,
        indicator_of_mem hw, Real.rpow_sub_one hw0]
      field_simp
      ring
    · rw [indicator_of_notMem hw]
      have h : (fun b : ℝ => T.indicator (fun p : ℝ × ℝ => |p.1| ^ (α - 1)) (w, b)) =
          fun _ => 0 := by
        funext b
        refine indicator_of_notMem (fun hb => hw ?_) _
        exact ⟨hb.2.1, hb.2.2.1⟩
      rw [h, integral_zero]
  /-- Step 3: `∫_{1/L ≤ |w| ≤ L} 2|w|^α dw = 4 M_{α+1,L}`. -/
  simp_rw [hinner]
  rw [integral_indicator (measurableSet_annulusL L hL0), integral_const_mul]
  have := integral_annulusL (α + 1) L (by linarith) hL.le
  rw [add_sub_cancel_right] at this
  rw [this]

/-! ### The bias integral (`lem:bias-integral`) -/

/-- The hyperbolic identity `1 − tanh(u₁ − b) tanh(u₂ − b) = cosh s / (cosh(b − u₁) cosh(b − u₂))`,
`s = u₁ − u₂` (`eq:bias-integral-1`). -/
@[blueprint "lem:ht-bias-integrand"
  (statement := /-- For $u_1,u_2,b\in\R$ and $s:=u_1-u_2$,
    $1-\tanh(u_1-b)\tanh(u_2-b)=\frac{\cosh s}{\cosh(b-u_1)\cosh(b-u_2)}$
    \eqref{eq:bias-integral-1}. -/)]
theorem one_sub_tanh_mul_tanh_eq (u₁ u₂ b : ℝ) :
    1 - Real.tanh (u₁ - b) * Real.tanh (u₂ - b) =
      Real.cosh (u₁ - u₂) / (Real.cosh (b - u₁) * Real.cosh (b - u₂)) := by
  have h1 := (Real.cosh_pos (u₁ - b)).ne'
  have h2 := (Real.cosh_pos (u₂ - b)).ne'
  rw [show b - u₁ = -(u₁ - b) by ring, show b - u₂ = -(u₂ - b) by ring, Real.cosh_neg,
    Real.cosh_neg, show u₁ - u₂ = (u₁ - b) - (u₂ - b) by ring, Real.cosh_sub,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The function `b ↦ 1 / (cosh(b − u₁) cosh(b − u₂))` is integrable on `ℝ`
(it is bounded by `4 / (1 + (b − u₁)²)`). -/
theorem integrable_inv_cosh_mul_cosh (u₁ u₂ : ℝ) :
    Integrable fun b : ℝ => (Real.cosh (b - u₁) * Real.cosh (b - u₂))⁻¹ := by
  have hg : Integrable fun b : ℝ => 4 * (1 + (b - u₁) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_sub_right u₁).const_mul 4
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun b => ?_)
  · exact (((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).mul
      (Real.continuous_cosh.comp (continuous_id.sub continuous_const))).inv₀
      fun b => (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne').aestronglyMeasurable
  · have h1 := Real.cosh_pos (b - u₁)
    have h2 := Real.one_le_cosh (b - u₂)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (Real.cosh (b - u₁) * Real.cosh (b - u₂))⁻¹ ≤ (Real.cosh (b - u₁))⁻¹ := by
          rw [mul_inv]
          exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h2)
      _ ≤ 4 * (1 + (b - u₁) ^ 2)⁻¹ := inv_cosh_le_four_mul_inv_one_add_sq _

/-- The function `b ↦ 1 − tanh(u₁ − b) tanh(u₂ − b)` is integrable on `ℝ`. -/
theorem integrable_one_sub_tanh_mul_tanh (u₁ u₂ : ℝ) :
    Integrable fun b : ℝ => 1 - Real.tanh (u₁ - b) * Real.tanh (u₂ - b) := by
  have h := (integrable_inv_cosh_mul_cosh u₁ u₂).const_mul (Real.cosh (u₁ - u₂))
  refine h.congr (Filter.Eventually.of_forall fun b => ?_)
  simp only
  rw [one_sub_tanh_mul_tanh_eq, div_eq_mul_inv]

/-- `tanh(b − u₂) − tanh(b − u₁) = sinh s / (cosh(b − u₁) cosh(b − u₂))`, `s = u₁ − u₂`. -/
theorem tanh_sub_tanh_eq (u₁ u₂ b : ℝ) :
    Real.tanh (b - u₂) - Real.tanh (b - u₁) =
      Real.sinh (u₁ - u₂) * (Real.cosh (b - u₁) * Real.cosh (b - u₂))⁻¹ := by
  rw [tanh_sub_tanh, show b - u₂ - (b - u₁) = u₁ - u₂ by ring, mul_comm (Real.cosh (b - u₂)),
    div_eq_mul_inv]

/-- `∫_ℝ [tanh(b − u₂) − tanh(b − u₁)] db = 2 (u₁ − u₂)`: the antiderivative
`log cosh(b − u₂) − log cosh(b − u₁)` tends to `±(u₁ − u₂)` at `±∞`. -/
theorem integral_tanh_sub_tanh (u₁ u₂ : ℝ) :
    ∫ b : ℝ, (Real.tanh (b - u₂) - Real.tanh (b - u₁)) = 2 * (u₁ - u₂) := by
  /-- Step 1: the antiderivative. -/
  have hderiv : ∀ b : ℝ, HasDerivAt
      (fun b => Real.log (Real.cosh (b - u₂)) - Real.log (Real.cosh (b - u₁)))
      (Real.tanh (b - u₂) - Real.tanh (b - u₁)) b := fun b =>
    ((hasDerivAt_log_cosh (b - u₂)).comp_sub_const b u₂).sub
      ((hasDerivAt_log_cosh (b - u₁)).comp_sub_const b u₁)
  /-- Step 2: integrability of the derivative. -/
  have hint : Integrable fun b : ℝ => Real.tanh (b - u₂) - Real.tanh (b - u₁) := by
    refine ((integrable_inv_cosh_mul_cosh u₁ u₂).const_mul (Real.sinh (u₁ - u₂))).congr
      (Filter.Eventually.of_forall fun b => ?_)
    simp only
    rw [tanh_sub_tanh_eq]
  /-- Step 3: the limits at `+∞` and `−∞`. -/
  have htop : Tendsto (fun b => Real.log (Real.cosh (b - u₂)) - Real.log (Real.cosh (b - u₁)))
      atTop (𝓝 (u₁ - u₂)) := by
    have h : ∀ b : ℝ, Real.log (Real.cosh (b - u₂)) - Real.log (Real.cosh (b - u₁)) =
        (u₁ - u₂) + (Real.log (1 + Real.exp (-(2 * (b - u₂)))) -
          Real.log (1 + Real.exp (-(2 * (b - u₁))))) := fun b => by
      rw [log_cosh_eq_add, log_cosh_eq_add]; ring
    simp_rw [h]
    have h2 := (tendsto_log_one_add_exp_neg_atTop.comp (tendsto_atTop_add_const_right _ (-u₂)
      tendsto_id)).sub (tendsto_log_one_add_exp_neg_atTop.comp
        (tendsto_atTop_add_const_right _ (-u₁) tendsto_id))
    simp only [sub_zero, Function.comp_def, id, ← sub_eq_add_neg] at h2
    simpa using h2.const_add (u₁ - u₂)
  have hbot : Tendsto (fun b => Real.log (Real.cosh (b - u₂)) - Real.log (Real.cosh (b - u₁)))
      atBot (𝓝 (-(u₁ - u₂))) := by
    have h : ∀ b : ℝ, Real.log (Real.cosh (b - u₂)) - Real.log (Real.cosh (b - u₁)) =
        -(u₁ - u₂) + (Real.log (1 + Real.exp (2 * (b - u₂))) -
          Real.log (1 + Real.exp (2 * (b - u₁)))) := fun b => by
      rw [log_cosh_eq_neg_add, log_cosh_eq_neg_add]; ring
    simp_rw [h]
    have h2 := (tendsto_log_one_add_exp_atBot.comp (tendsto_atBot_add_const_right _ (-u₂)
      tendsto_id)).sub (tendsto_log_one_add_exp_atBot.comp
        (tendsto_atBot_add_const_right _ (-u₁) tendsto_id))
    simp only [sub_zero, Function.comp_def, id, ← sub_eq_add_neg] at h2
    simpa using h2.const_add (-(u₁ - u₂))
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  ring

/-- `∫_ℝ db / (cosh(b − u₁) cosh(b − u₂)) = 2s / sinh s`, `s = u₁ − u₂ ≠ 0`
(`eq:bias-integral-1`). -/
@[blueprint "lem:ht-bias-integral-sech"
  (statement := /-- For $u_1,u_2\in\R$ with $s:=u_1-u_2\ne0$,
    $\int_\R\frac{\dd b}{\cosh(b-u_1)\cosh(b-u_2)}=\frac{2s}{\sinh s}$
    \eqref{eq:bias-integral-1}. -/)]
theorem integral_inv_cosh_mul_cosh (u₁ u₂ : ℝ) (hs : u₁ - u₂ ≠ 0) :
    ∫ b : ℝ, (Real.cosh (b - u₁) * Real.cosh (b - u₂))⁻¹ =
      2 * (u₁ - u₂) / Real.sinh (u₁ - u₂) := by
  have hsinh : Real.sinh (u₁ - u₂) ≠ 0 := by
    intro h; exact hs (Real.sinh_injective (by rw [h, Real.sinh_zero]))
  have h := integral_tanh_sub_tanh u₁ u₂
  simp_rw [tanh_sub_tanh_eq, integral_const_mul] at h
  rw [eq_div_iff hsinh, mul_comm, h]

/-- The bias integral over the whole line:
`∫_ℝ [1 − tanh(u₁ − b) tanh(u₂ − b)] db = 2 s coth s`, `s = u₁ − u₂` (`= 2` at `s = 0`)
(`eq:bias-integral-2`). -/
@[blueprint "lem:bias-integral"
  (statement := /-- For $u_1,u_2\in\R$ and $s:=u_1-u_2$,
    $1-\tanh(u_1-b)\tanh(u_2-b)=\frac{\cosh s}{\cosh(b-u_1)\cosh(b-u_2)}$,
    $\int_\R\frac{\dd b}{\cosh(b-u_1)\cosh(b-u_2)}=\frac{2s}{\sinh s}$, hence
    $\int_\R\bigl[1-\tanh(u_1-b)\tanh(u_2-b)\bigr]\dd b=2s\coth s
    =2|s|+\frac{4|s|}{e^{2|s|}-1}$ ($s\ne0$; $=2$ for $s=0$). -/)]
theorem integral_one_sub_tanh_mul_tanh (u₁ u₂ : ℝ) :
    ∫ b : ℝ, (1 - Real.tanh (u₁ - b) * Real.tanh (u₂ - b)) = 2 * xcoth (u₁ - u₂) := by
  by_cases hs : u₁ - u₂ = 0
  · /-- Step 1 (`s = 0`): the integrand is `1 − tanh²(b − u₁) = (tanh(b − u₁))'` and
    `tanh(±∞) = ±1`. -/
    have hu : u₂ = u₁ := by linarith
    subst hu
    rw [sub_self, xcoth_zero]
    have hderiv : ∀ b : ℝ, HasDerivAt (fun b => Real.tanh (b - u₂))
        (1 - Real.tanh (u₂ - b) * Real.tanh (u₂ - b)) b := fun b => by
      have := (Real.hasDerivAt_tanh (b - u₂)).comp_sub_const b u₂
      rwa [show u₂ - b = -(b - u₂) by ring, Real.tanh_neg, neg_mul_neg, ← sq]
    have htop : Tendsto (fun b => Real.tanh (b - u₂)) atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp (tendsto_atTop_add_const_right _ (-u₂) tendsto_id)
    have hbot : Tendsto (fun b => Real.tanh (b - u₂)) atBot (𝓝 (-1)) :=
      tendsto_tanh_atBot.comp (tendsto_atBot_add_const_right _ (-u₂) tendsto_id)
    rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_one_sub_tanh_mul_tanh u₂ u₂)
      hbot htop]
    norm_num
  · /-- Step 2 (`s ≠ 0`): `cosh s · 2s / sinh s = 2 s coth s`. -/
    simp_rw [one_sub_tanh_mul_tanh_eq, div_eq_mul_inv, integral_const_mul,
      integral_inv_cosh_mul_cosh u₁ u₂ hs, xcoth_of_ne_zero hs]
    ring

/-! ### The kernel function -/

/-- The kernel function is symmetric. -/
theorem Feature.kernelFun_comm {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (Φ : Feature X Z) (ν : Measure Z) (x x' : X) :
    Φ.kernelFun ν x x' = Φ.kernelFun ν x' x := by
  unfold Feature.kernelFun
  congr 1; funext z; exact mul_comm _ _

/-- `|k_ν(x, x')| ≤ 1` for a probability measure `ν`. -/
theorem Feature.abs_kernelFun_le_one {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (Φ : Feature X Z) (ν : Measure Z) [IsProbabilityMeasure ν] (x x' : X) :
    |Φ.kernelFun ν x x'| ≤ 1 := by
  unfold Feature.kernelFun
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => Φ z x * Φ z x') (C := 1)
    (Filter.Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_one₀ (Φ.norm_apply_le_one z x) (norm_nonneg _) (Φ.norm_apply_le_one z x'))
  simpa [measureReal_def] using h

/-- The limit kernel is symmetric. -/
theorem kernelInf_comm (α x x' : ℝ) : kernelInf α x x' = kernelInf α x' x := by
  unfold kernelInf; rw [abs_sub_comm]

/-- `ℓ_α > 1` for `α > 0`. -/
theorem one_lt_ellAlpha {α : ℝ} (hα : 0 < α) : 1 < ellAlpha α := by
  unfold ellAlpha; rw [lt_div_iff₀ hα]; linarith

/-! ### The sign-network kernel (`rem:sign-network`) -/

/-- The uniform threshold law is a probability measure. -/
theorem isProbabilityMeasure_uniformThreshold (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure (uniformThreshold α) := by
  have hℓ : 0 < ellAlpha α := by linarith [one_lt_ellAlpha hα]
  constructor
  rw [uniformThreshold, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * ellAlpha α) * (ellAlpha α - -ellAlpha α) = 1 by field_simp; ring]
  exact ENNReal.ofReal_one

/-- The product of the signs is interval-integrable (bounded and measurable). -/
theorem intervalIntegrable_signFeature_mul (x x' a b : ℝ) :
    IntervalIntegrable (fun t => signFeature t x * signFeature t x') volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    ((signFeature.measurable_swap x).mul (signFeature.measurable_swap x')).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (signFeature.abs_apply_le_one t x) (abs_nonneg _)
    (signFeature.abs_apply_le_one t x')

/-- The sign-network kernel for `x' ≤ x`: `∫ sgn(x − t) sgn(x' − t) dt / (2ℓ_α) = 1 − (x − x')/ℓ_α`
on `[−1, 1]`. -/
theorem kernelFun_signFeature_of_le (α : ℝ) (hα : 0 < α) {x x' : ℝ} (hx : |x| ≤ 1)
    (hx' : |x'| ≤ 1) (hle : x' ≤ x) :
    signFeature.kernelFun (uniformThreshold α) x x' = kernelInf α x x' := by
  set ℓ := ellAlpha α with hℓdef
  have hℓ : 1 < ℓ := one_lt_ellAlpha hα
  have hxℓ : x < ℓ := by linarith [le_abs_self x]
  have hx'ℓ : -ℓ < x' := by linarith [neg_abs_le x']
  /-- Step 1: unfold the uniform law: the kernel is
  `(2ℓ_α)⁻¹ ∫_{−ℓ_α}^{ℓ_α} sgn(x − t) sgn(x' − t) dt`. -/
  unfold Feature.kernelFun uniformThreshold
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  /-- Step 2: split at `x'` and `x`. -/
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_signFeature_mul x x' _ x') (intervalIntegrable_signFeature_mul x x' x' _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_signFeature_mul x x' x' x) (intervalIntegrable_signFeature_mul x x' x _)]
  /-- Step 3: the integrand is `1` on `(−ℓ_α, x')`, `−1` on `(x', x)` and `1` on `(x, ℓ_α)`. -/
  have h1 : ∫ t in (-ℓ)..x', signFeature t x * signFeature t x' = x' + ℓ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) fun t ht => by
        simp only [signFeature_apply]
        rw [Real.sign_of_pos (by linarith [ht.2]), Real.sign_of_pos (by linarith [ht.2]), mul_one]]
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have h2 : ∫ t in x'..x, signFeature t x * signFeature t x' = -(x - x') := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (-1 : ℝ)) fun t ht => by
        simp only [signFeature_apply]
        rw [Real.sign_of_pos (by linarith [ht.2]), Real.sign_of_neg (by linarith [ht.1])]; ring]
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have h3 : ∫ t in x..ℓ, signFeature t x * signFeature t x' = ℓ - x := by
    rw [intervalIntegral.integral_of_le hxℓ.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) fun t ht => by
        simp only [signFeature_apply]
        rw [Real.sign_of_neg (by linarith [ht.1]), Real.sign_of_neg (by linarith [ht.1])]; ring]
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  /-- Step 4: `(2ℓ_α)⁻¹ (2ℓ_α − 2(x − x')) = 1 − c_α (x − x')`. -/
  rw [h1, h2, h3, kernelInf, abs_of_nonneg (by linarith), hℓdef, cAlpha, ellAlpha]
  have h1α : (1 + α) ≠ 0 := by positivity
  field_simp
  ring

/-- **The limit kernel is the kernel of a sign network** (`rem:sign-network`, `eq:sign-kernel`):
for `x, x' ∈ [−1, 1]`, `∫_{−ℓ_α}^{ℓ_α} sgn(x − t) sgn(x' − t) dt / (2ℓ_α) = 1 − c_α |x − x'|`. -/
@[blueprint "rem:sign-network"
  (statement := /-- For $\varpi:=U[-\ell_\alpha,\ell_\alpha]$ and $x,x'\in[-1,1]$,
    $\int_{-\ell_\alpha}^{\ell_\alpha}\operatorname{sgn}(x-t)\operatorname{sgn}(x'-t)\,
    \frac{\dd t}{2\ell_\alpha}=1-\frac{|x-x'|}{\ell_\alpha}=K^{(\infty)}(x,x')$
    \eqref{eq:sign-kernel}. -/)]
theorem kernelFun_signFeature (α : ℝ) (hα : 0 < α) {x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    signFeature.kernelFun (uniformThreshold α) x x' = kernelInf α x x' := by
  rcases le_total x' x with h | h
  · exact kernelFun_signFeature_of_le α hα hx hx' h
  · rw [Feature.kernelFun_comm, kernelInf_comm]
    exact kernelFun_signFeature_of_le α hα hx' hx h

/-! ### The error of the bias truncation (`lem:bias-truncation`) -/

/-- The set `{|b| > L}` is measurable. -/
theorem measurableSet_abs_gt (L : ℝ) : MeasurableSet {b : ℝ | L < |b|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

/-- `{|b| > L} = (−∞, −L) ∪ (L, ∞)`. -/
theorem setOf_abs_gt_eq (L : ℝ) : {b : ℝ | L < |b|} = Iio (-L) ∪ Ioi L := by
  ext b; simp only [mem_setOf_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]; tauto

/-- `E_L(w; x, x') ≥ 0` (`lem:bias-truncation`). -/
theorem EL_nonneg (L w x x' : ℝ) : 0 ≤ EL L w x x' :=
  setIntegral_nonneg (measurableSet_abs_gt L) fun _ _ => one_sub_tanh_mul_tanh_nonneg _ _

/-- The pointwise bound for `b > L`: `1 − tanh(wx − b) tanh(wx' − b) ≤ 4 e^{2|w|} e^{−2b}`. -/
theorem one_sub_tanh_mul_tanh_le_of_gt {L w x x' b : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1)
    (hw : |w| ≤ L) (hb : L < b) :
    1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b) ≤
      4 * Real.exp (2 * |w|) * Real.exp (-2 * b) := by
  have hwx : |w * x| ≤ |w| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg w) hx
  have hwx' : |w * x'| ≤ |w| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg w) hx'
  have hc : 0 ≤ b - |w| := by linarith
  calc 1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b)
      ≤ 1 - Real.tanh (b - |w|) ^ 2 :=
        one_sub_tanh_mul_tanh_le_of_le_neg hc (by linarith [le_abs_self (w * x)])
          (by linarith [le_abs_self (w * x')])
    _ ≤ 4 * Real.exp (-(2 * (b - |w|))) := one_sub_tanh_sq_le _
    _ = 4 * Real.exp (2 * |w|) * Real.exp (-2 * b) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The pointwise bound for `b < −L`: `1 − tanh(wx − b) tanh(wx' − b) ≤ 4 e^{2|w|} e^{2b}`. -/
theorem one_sub_tanh_mul_tanh_le_of_lt {L w x x' b : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1)
    (hw : |w| ≤ L) (hb : b < -L) :
    1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b) ≤
      4 * Real.exp (2 * |w|) * Real.exp (2 * b) := by
  have hwx : |w * x| ≤ |w| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg w) hx
  have hwx' : |w * x'| ≤ |w| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg w) hx'
  have hc : 0 ≤ -b - |w| := by linarith
  calc 1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b)
      ≤ 1 - Real.tanh (-b - |w|) ^ 2 :=
        one_sub_tanh_mul_tanh_le_of_le hc (by linarith [neg_abs_le (w * x)])
          (by linarith [neg_abs_le (w * x')])
    _ ≤ 4 * Real.exp (-(2 * (-b - |w|))) := one_sub_tanh_sq_le _
    _ = 4 * Real.exp (2 * |w|) * Real.exp (2 * b) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Error of the bias truncation** (`lem:bias-truncation`): for `|x|, |x'| ≤ 1` and `|w| ≤ L`,
`E_L(w; x, x') ≤ 4 e^{−2(L − |w|)}`. -/
@[blueprint "lem:bias-truncation"
  (statement := /-- For $|x|,|x'|\le1$, $|w|\le L$ and $g_w(b):=\tanh(wx-b)\tanh(wx'-b)$,
    $E_L(w;x,x'):=\int_{|b|>L}\bigl[1-g_w(b)\bigr]\dd b\in\bigl[0,\ 4e^{-2(L-|w|)}\bigr]$
    \eqref{eq:bias-truncation}. -/)]
theorem EL_le {L w x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) (hw : |w| ≤ L) :
    EL L w x x' ≤ 4 * Real.exp (-(2 * (L - |w|))) := by
  have hL : 0 ≤ L := (abs_nonneg w).trans hw
  have hf := (integrable_one_sub_tanh_mul_tanh (w * x) (w * x'))
  /-- Step 1: split `{|b| > L}` into the two half lines. -/
  unfold EL
  rw [setOf_abs_gt_eq, setIntegral_union (Set.disjoint_left.mpr fun b hb hb' => by
      simp only [mem_Iio, mem_Ioi] at hb hb'; linarith) measurableSet_Ioi hf.integrableOn
      hf.integrableOn]
  /-- Step 2: the half line `b > L`: `∫_L^∞ 4 e^{2|w|} e^{−2b} db = 2 e^{2|w|} e^{−2L}`. -/
  have hpos : ∫ b in Ioi L, (1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b)) ≤
      2 * Real.exp (2 * |w|) * Real.exp (-2 * L) := by
    have hg : IntegrableOn (fun b : ℝ => 4 * Real.exp (2 * |w|) * Real.exp (-2 * b)) (Ioi L) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) L).const_mul _
    calc ∫ b in Ioi L, (1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b))
        ≤ ∫ b in Ioi L, 4 * Real.exp (2 * |w|) * Real.exp (-2 * b) :=
          setIntegral_mono_on hf.integrableOn hg measurableSet_Ioi fun b hb =>
            one_sub_tanh_mul_tanh_le_of_gt hx hx' hw hb
      _ = 2 * Real.exp (2 * |w|) * Real.exp (-2 * L) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
          ring
  /-- Step 3: the half line `b < −L`: `∫_{−∞}^{−L} 4 e^{2|w|} e^{2b} db = 2 e^{2|w|} e^{−2L}`. -/
  have hneg : ∫ b in Iio (-L), (1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b)) ≤
      2 * Real.exp (2 * |w|) * Real.exp (-2 * L) := by
    have hg' : IntegrableOn (fun b : ℝ => 4 * Real.exp (2 * |w|) * Real.exp (2 * b)) (Iic (-L)) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) (-L)).const_mul _
    have hg : IntegrableOn (fun b : ℝ => 4 * Real.exp (2 * |w|) * Real.exp (2 * b)) (Iio (-L)) :=
      hg'.mono_set Iio_subset_Iic_self
    calc ∫ b in Iio (-L), (1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b))
        ≤ ∫ b in Iio (-L), 4 * Real.exp (2 * |w|) * Real.exp (2 * b) :=
          setIntegral_mono_on hf.integrableOn hg measurableSet_Iio fun b hb =>
            one_sub_tanh_mul_tanh_le_of_lt hx hx' hw hb
      _ = 2 * Real.exp (2 * |w|) * Real.exp (-2 * L) := by
          rw [← integral_Iic_eq_integral_Iio, integral_const_mul,
            integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2)]
          ring_nf
  /-- Step 4: sum the two bounds. -/
  calc _ ≤ 2 * Real.exp (2 * |w|) * Real.exp (-2 * L) +
        2 * Real.exp (2 * |w|) * Real.exp (-2 * L) := add_le_add hneg hpos
    _ = 4 * Real.exp (-(2 * (L - |w|))) := by
        rw [show 4 * Real.exp (-(2 * (L - |w|))) = 4 * (Real.exp (2 * |w|) * Real.exp (-2 * L)) by
          rw [← Real.exp_add]; congr 2; ring]
        ring

end LeanTends2Ridgelet
