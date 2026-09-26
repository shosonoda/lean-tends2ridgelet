import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.SobolevInterval
import LeanTends2Ridgelet.HeavyTail.BiasIntegral
import LeanTends2Ridgelet.HeavyTail.Resolvent
import LeanTends2Ridgelet.RegularizationLimit.Representer
import LeanTends2Ridgelet.Basic.Minimizer

/-!
# The reproducing kernel Hilbert space of the limit kernel is `H¹(−1, 1)`

Section 12 of the paper, `thm:rkhs-H1` and `thm:range-K-limit` (i), for the sign network
`S_ϖ u (x) = ∫ sgn(x − t) u(t) ϖ(dt)`, `ϖ = U[−ℓ_α, ℓ_α]`, on `L²(P_X)`, `P_X = U[−1, 1]`
(the synthesis operator `synthesis signFeature PX (uniformThreshold α)` of the library).

* `thm:rkhs-H1` (i): `K^{(∞)} = S_ϖ S_ϖ*` is the integral operator with kernel
  `1 − c_α |x − x'|` (`coeFn_kernelOp_signFeature`; the Fubini representation
  `coeFn_kernelOp_eq_integral_kernel` of `HeavyTail/Resolvent` and `kernelFun_signFeature`).
* (ii) `ran S_ϖ = H¹(−1, 1)`: `S_ϖ u` is the primitive of `u/ℓ_α` on `[−1, 1]`
  (`memH1_synthesisFun`), and every `f ∈ H¹` is `S_ϖ u_ϖ†` with the explicit representer
  `u_ϖ†` of `eq:H1-representer` (`synthesisFun_uRep`, `representable_iff_memH1`).
* (v) `ker S_ϖ = {u = 0 on (−1, 1), ∫_{−ℓ}^{−1} u = ∫_1^{ℓ} u}` (`mem_ker_synthesis_iff`); the
  direction "⊆" uses the Lebesgue differentiation theorem (`ae_eq_zero_of_integral_eq_zero`).
* (iii) `u_ϖ† ⊥ ker S_ϖ`, hence `S_ϖ† f = u_ϖ†` (`canonicalRidgelet_eq_uRep`) and
  `‖S_ϖ† f‖² = ‖f‖²_{H∞}` (`norm_canonicalRidgelet_sq_eq_h1NormSq`, `eq:H1-norm`).
* (iv) the elementary norm comparisons (`h1NormSq_le`, `integral_sq_le_of_memH1`).
* `thm:range-K-limit` (i): `f = K^{(∞)} g₀` is in `H²` with `f'' = −c_α g₀`, i.e.
  `g₀ = −((1+α)/α) f''`, and satisfies the boundary conditions `f'(±1) = ∓(α/2)(f(1) + f(−1))`
  (`memH2_kernelOp`); conversely every such `f` is `K^{(∞)}(−((1+α)/α) f'')`
  (`kernelOp_eq_of_memH2`).  Both directions go through `K = S_ϖ S_ϖ*` and the explicit
  analysis map `S* r (t) = ½[∫_t^1 r − ∫_{−1}^t r]`.

The identity `ran (K^{(∞)})^{1/2} = H¹` of (iv) is not stated: the library has no square root
of the kernel operator.
-/

namespace LeanTends2Ridgelet

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ### The measures `P_X` and `ϖ` -/

section Measures

/-- `ℓ_α > 0` for `α > 0`. -/
theorem ellAlpha_pos {α : ℝ} (hα : 0 < α) : 0 < ellAlpha α := by
  unfold ellAlpha; positivity

/-- `c_α ℓ_α = 1`. -/
theorem cAlpha_mul_ellAlpha {α : ℝ} (hα : 0 < α) : cAlpha α * ellAlpha α = 1 := by
  unfold cAlpha ellAlpha; field_simp

/-- Integrals against `P_X`: `∫ h dP_X = ½ ∫_{−1}^1 h(x) dx` (for every `h`). -/
theorem integral_PX (h : ℝ → ℝ) : ∫ x, h x ∂PX = 1 / 2 * ∫ x in (-1 : ℝ)..1, h x := by
  rw [PX, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

/-- Integrals against `ϖ`: `∫ h dϖ = (1/(2ℓ_α)) ∫_{−ℓ_α}^{ℓ_α} h(t) dt` (for every `h`). -/
theorem integral_uniformThreshold (α : ℝ) (hα : 0 < α) (h : ℝ → ℝ) :
    ∫ t, h t ∂(uniformThreshold α) =
      1 / (2 * ellAlpha α) * ∫ t in (-ellAlpha α)..(ellAlpha α), h t := by
  have hℓ := ellAlpha_pos hα
  rw [uniformThreshold, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- `P_X`-a.e. is Lebesgue-a.e. on `[−1, 1]`. -/
theorem ae_PX_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂PX, p x) ↔ ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)), p x :=
  Measure.ae_ennreal_smul_measure_iff (by simp)

/-- `ϖ`-a.e. is Lebesgue-a.e. on `[−ℓ_α, ℓ_α]`. -/
theorem ae_uniformThreshold_iff {α : ℝ} (hα : 0 < α) {p : ℝ → Prop} :
    (∀ᵐ x ∂(uniformThreshold α), p x) ↔
      ∀ᵐ x ∂(volume.restrict (Icc (-ellAlpha α) (ellAlpha α))), p x := by
  have hℓ := ellAlpha_pos hα
  exact Measure.ae_ennreal_smul_measure_iff (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)

/-- `L^p` membership is invariant under a nonzero finite scaling of the measure. -/
theorem memLp_of_smul_measure {f : ℝ → ℝ} {μ : Measure ℝ} {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    {p : ℝ≥0∞} (hf : MemLp f p (c • μ)) : MemLp f p μ := by
  have := hf.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.2 hc)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc hc', one_smul] at this

/-- `L²(P_X)` is `L²` of Lebesgue measure on `[−1, 1]`. -/
theorem memLp_PX_iff {g : ℝ → ℝ} :
    MemLp g 2 PX ↔ MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1)) :=
  ⟨fun h => memLp_of_smul_measure (by simp) ENNReal.ofReal_ne_top h,
    fun h => h.smul_measure ENNReal.ofReal_ne_top⟩

/-- `L²(ϖ)` is `L²` of Lebesgue measure on `[−ℓ_α, ℓ_α]`. -/
theorem memLp_uniformThreshold_iff {α : ℝ} (hα : 0 < α) {u : ℝ → ℝ} :
    MemLp u 2 (uniformThreshold α) ↔
      MemLp u 2 (volume.restrict (Icc (-ellAlpha α) (ellAlpha α))) := by
  have hℓ := ellAlpha_pos hα
  exact ⟨fun h => memLp_of_smul_measure (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    ENNReal.ofReal_ne_top h,
    fun h => h.smul_measure ENNReal.ofReal_ne_top⟩

/-- An `L²(P_X)` function is Lebesgue integrable on `[−1, 1]`. -/
theorem integrableOn_Icc_of_memLp_PX {g : ℝ → ℝ} (hg : MemLp g 2 PX) :
    IntegrableOn g (Icc (-1 : ℝ) 1) volume :=
  (memLp_PX_iff.1 hg).integrable one_le_two

/-- An `L²(ϖ)` function is Lebesgue integrable on `[−ℓ_α, ℓ_α]`. -/
theorem integrableOn_Icc_of_memLp_uniformThreshold {α : ℝ} (hα : 0 < α) {u : ℝ → ℝ}
    (hu : MemLp u 2 (uniformThreshold α)) :
    IntegrableOn u (Icc (-ellAlpha α) (ellAlpha α)) volume :=
  ((memLp_uniformThreshold_iff hα).1 hu).integrable one_le_two

/-- Interval integrability on a subinterval of an interval of integrability. -/
theorem intervalIntegrable_of_integrableOn_Icc {u : ℝ → ℝ} {p q a b : ℝ}
    (hu : IntegrableOn u (Icc p q) volume) (ha : p ≤ a) (hb : b ≤ q) (hab : a ≤ b) :
    IntervalIntegrable u volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hu.mono_set (Icc_subset_Icc ha hb))

/-- `L²(ϖ)` functions are in `L²(P_X)` (restriction to `[−1, 1] ⊆ [−ℓ_α, ℓ_α]`). -/
theorem memLp_PX_of_memLp_uniformThreshold {α : ℝ} (hα : 0 < α) {u : ℝ → ℝ}
    (hu : MemLp u 2 (uniformThreshold α)) : MemLp u 2 PX := by
  have hℓ := one_lt_ellAlpha hα
  refine memLp_PX_iff.2 (((memLp_uniformThreshold_iff hα).1 hu).mono_measure ?_)
  exact Measure.restrict_mono (Icc_subset_Icc (by linarith) hℓ.le) le_rfl

end Measures

/-! ### The synthesis and analysis maps of the sign feature as interval integrals -/

section SignIntegrals

/-- `t ↦ sgn(x − t)` is measurable and bounded by one: the sign factor preserves
integrability. -/
theorem integrableOn_mul_sign {u : ℝ → ℝ} {s : Set ℝ} (hu : IntegrableOn u s volume) (x : ℝ) :
    IntegrableOn (fun t => u t * Real.sign (x - t)) s volume := by
  have hm : Measurable fun t : ℝ => Real.sign (x - t) := signFeature.measurable_swap x
  refine hu.mul_bdd (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  rcases Real.sign_apply_eq (x - t) with h | h | h <;> simp [h]

/-- **The sign integral on an interval.** For `p ≤ x ≤ q`,
`∫_{[p,q]} u(t) sgn(x − t) dt = ∫_p^x u − ∫_x^q u`. -/
theorem integral_Icc_mul_sign {u : ℝ → ℝ} {p q x : ℝ} (hu : IntegrableOn u (Icc p q) volume)
    (hx : x ∈ Icc p q) :
    ∫ t in Icc p q, u t * Real.sign (x - t) = (∫ t in p..x, u t) - ∫ t in x..q, u t := by
  have hu' := integrableOn_mul_sign hu x
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hx.1.trans hx.2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hu' le_rfl hx.2 hx.1)
      (intervalIntegrable_of_integrableOn_Icc hu' hx.1 le_rfl hx.2), sub_eq_add_neg]
  congr 1
  · rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [Real.sign_of_pos (sub_pos.2 ht.2), mul_one]
  · rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [Real.sign_of_neg (sub_neg.2 ht.1), mul_neg_one]

/-- For `x < p`, `∫_{[p,q]} u(t) sgn(x − t) dt = −∫_{[p,q]} u`. -/
theorem integral_Icc_mul_sign_of_lt {u : ℝ → ℝ} {p q x : ℝ} (hx : x < p) :
    ∫ t in Icc p q, u t * Real.sign (x - t) = -∫ t in Icc p q, u t := by
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => by
    rw [Real.sign_of_neg (by linarith [ht.1]), mul_neg_one]

/-- For `x > q`, `∫_{[p,q]} u(t) sgn(x − t) dt = ∫_{[p,q]} u`. -/
theorem integral_Icc_mul_sign_of_gt {u : ℝ → ℝ} {p q x : ℝ} (hx : q < x) :
    ∫ t in Icc p q, u t * Real.sign (x - t) = ∫ t in Icc p q, u t :=
  setIntegral_congr_fun measurableSet_Icc fun t ht => by
    rw [Real.sign_of_pos (by linarith [ht.2]), mul_one]

variable (α : ℝ)

/-- **The sign-network synthesis as an interval integral.** For `u` integrable on
`[−ℓ_α, ℓ_α]` and `x ∈ [−ℓ_α, ℓ_α]`,
`S_ϖ u (x) = (1/(2ℓ_α)) [∫_{−ℓ_α}^x u − ∫_x^{ℓ_α} u]`. -/
@[blueprint "lem:ht-sign-synthesis"
  (statement := /-- For $u\in L^1(\varpi)$ and $x\in[-\ell_\alpha,\ell_\alpha]$,
    $(S_\varpi u)(x)=\int\operatorname{sgn}(x-t)u(t)\,\varpi(\dd t)
    =\frac1{2\ell_\alpha}\Bigl[\int_{-\ell_\alpha}^xu-\int_x^{\ell_\alpha}u\Bigr]$
    (the integrand is $u$ for $t<x$ and $-u$ for $t>x$). -/)]
theorem synthesisFun_signFeature_eq (hα : 0 < α) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Icc (-ellAlpha α) (ellAlpha α)) volume) {x : ℝ}
    (hx : x ∈ Icc (-ellAlpha α) (ellAlpha α)) :
    synthesisFun signFeature (uniformThreshold α) u x =
      1 / (2 * ellAlpha α) * ((∫ t in (-ellAlpha α)..x, u t) - ∫ t in x..(ellAlpha α), u t) := by
  have hℓ := ellAlpha_pos hα
  simp only [synthesisFun]
  rw [uniformThreshold, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  exact integral_Icc_mul_sign hu hx

/-- **The analysis map of the sign feature as an interval integral.** For `r ∈ L¹(P_X)` and
`t ∈ [−1, 1]`, `S* r (t) = ∫ sgn(x − t) r(x) P_X(dx) = ½ [∫_t^1 r − ∫_{−1}^t r]`. -/
@[blueprint "lem:ht-sign-analysis"
  (statement := /-- For $r\in L^1(P_X)$ and $t\in[-1,1]$,
    $(S^*r)(t)=\int\operatorname{sgn}(x-t)r(x)\,P_X(\dd x)
    =\frac12\Bigl[\int_t^1r-\int_{-1}^tr\Bigr]$; for $t<-1$ it is $\frac12\int_{-1}^1r$ and for
    $t>1$ it is $-\frac12\int_{-1}^1r$. -/)]
theorem analysis_signFeature_eq {r : ℝ → ℝ} (hr : IntegrableOn r (Icc (-1 : ℝ) 1) volume) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    analysis signFeature PX r t = 1 / 2 * ((∫ x in t..1, r x) - ∫ x in (-1 : ℝ)..t, r x) := by
  simp only [analysis, signFeature_apply]
  rw [PX, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  congr 1
  have h : ∀ x, Real.sign (x - t) * r x = -(r x * Real.sign (t - x)) := fun x => by
    rw [← neg_sub, Real.sign_neg]; ring
  simp_rw [h]
  rw [integral_neg, integral_Icc_mul_sign hr ht]
  ring

/-- The analysis map of the sign feature for `t < −1`: `S* r (t) = ½ ∫_{−1}^1 r`. -/
theorem analysis_signFeature_of_lt {r : ℝ → ℝ} {t : ℝ} (ht : t < -1) :
    analysis signFeature PX r t = 1 / 2 * ∫ x in (-1 : ℝ)..1, r x := by
  simp only [analysis, signFeature_apply]
  rw [PX, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    rw [Real.sign_of_pos (by linarith [hx.1]), one_mul]

/-- The analysis map of the sign feature for `t > 1`: `S* r (t) = −½ ∫_{−1}^1 r`. -/
theorem analysis_signFeature_of_gt {r : ℝ → ℝ} {t : ℝ} (ht : 1 < t) :
    analysis signFeature PX r t = -(1 / 2 * ∫ x in (-1 : ℝ)..1, r x) := by
  simp only [analysis, signFeature_apply]
  rw [PX, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), ← mul_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    rw [Real.sign_of_neg (by linarith [hx.2]), neg_one_mul]

end SignIntegrals

/-! ### Basic properties of `H¹(−1, 1)` -/

section H1Basic

variable {f g : ℝ → ℝ}

/-- The weak derivative of an `H¹` function is integrable on `[−1, 1]`. -/
theorem MemH1.integrableOn (h : MemH1 f g) : IntegrableOn g (Icc (-1 : ℝ) 1) volume :=
  integrableOn_Icc_of_memLp_PX h.memLp

/-- The weak derivative is interval integrable on subintervals of `[−1, 1]`. -/
theorem MemH1.intervalIntegrable (h : MemH1 f g) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) : IntervalIntegrable g volume a b :=
  intervalIntegrable_of_integrableOn_Icc h.integrableOn ha hb hab

/-- `f(b) − f(a) = ∫_a^b g` for `−1 ≤ a ≤ b ≤ 1`. -/
theorem MemH1.sub_eq_integral (h : MemH1 f g) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    f b - f a = ∫ t in a..b, g t := by
  rw [h.eq_integral b ⟨by linarith, hb⟩, h.eq_integral a ⟨ha, by linarith⟩,
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable le_rfl (by linarith) ha) (h.intervalIntegrable ha hb hab)]
  ring

/-- `H¹` functions are continuous on `[−1, 1]` (primitives of integrable functions). -/
theorem MemH1.continuousOn (h : MemH1 f g) : ContinuousOn f (Icc (-1 : ℝ) 1) := by
  have hint : IntegrableOn g (uIcc (-1 : ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num)]; exact h.integrableOn
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by norm_num)] at hc
  exact (continuousOn_const.add hc).congr h.eq_integral

/-- `H¹` functions are bounded on `[−1, 1]`. -/
theorem MemH1.exists_bound (h : MemH1 f g) : ∃ M, ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩

/-- `H¹` functions are in `L²(P_X)`. -/
theorem MemH1.memLp_self (h : MemH1 f g) : MemLp f 2 PX := by
  obtain ⟨M, hM⟩ := h.exists_bound
  have hmeas : AEStronglyMeasurable f PX :=
    (h.continuousOn.aestronglyMeasurable measurableSet_Icc).smul_measure _
  refine MemLp.of_bound hmeas M (ae_PX_iff.2 ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun x hx => ?_)))
  rw [Real.norm_eq_abs]; exact hM x hx

end H1Basic

/-! ### `S_ϖ u ∈ H¹(−1, 1)` -/

section SynthesisH1

variable (α : ℝ)

/-- **`S_ϖ u ∈ H¹(−1, 1)` with derivative `u/ℓ_α`** (`thm:rkhs-H1` (ii), "⊆"): for `u ∈ L²(ϖ)`,
`S_ϖ u (x) − S_ϖ u (−1) = (1/ℓ_α) ∫_{−1}^x u`. -/
@[blueprint "thm:rkhs-H1-ii-range-subset"
  (statement := /-- For $u\in L^2(\varpi)$, $h:=S_\varpi u$ is in $H^1(-1,1)$ with weak
    derivative $h'=u/\ell_\alpha$ on $(-1,1)$: $h(x)-h(-1)=\frac1{\ell_\alpha}\int_{-1}^xu$
    for $x\in[-1,1]$ (Theorem~\ref{thm:rkhs-H1}(ii), $\ran S_\varpi\subseteq H^1$). -/)]
theorem memH1_synthesisFun (hα : 0 < α) {u : ℝ → ℝ} (hu : MemLp u 2 (uniformThreshold α)) :
    MemH1 (synthesisFun signFeature (uniformThreshold α) u) (fun t => u t / ellAlpha α) where
  memLp := by
    simp only [div_eq_inv_mul]
    exact (memLp_PX_of_memLp_uniformThreshold hα hu).const_mul _
  eq_integral := by
    intro x hx
    have hℓ := one_lt_ellAlpha hα
    have hui := integrableOn_Icc_of_memLp_uniformThreshold hα hu
    have hI : ∀ a b, -ellAlpha α ≤ a → b ≤ ellAlpha α → a ≤ b →
        IntervalIntegrable u volume a b :=
      fun a b ha hb hab => intervalIntegrable_of_integrableOn_Icc hui ha hb hab
    /-- Both values are interval integrals over `[−ℓ_α, ℓ_α]` split at `x` and at `−1`. -/
    rw [synthesisFun_signFeature_eq α hα hui ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      synthesisFun_signFeature_eq α hα hui ⟨by linarith, by linarith⟩,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hI _ _ le_rfl (by linarith) (by linarith))
        (hI (-1) x (by linarith) (by linarith [hx.2]) hx.1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hI (-1) x (by linarith) (by linarith [hx.2]) hx.1)
        (hI x _ (by linarith [hx.1]) le_rfl (by linarith [hx.2])),
      intervalIntegral.integral_div]
    field_simp
    ring

end SynthesisH1

/-! ### The representer `u_ϖ†` -/

section Representer

variable (α : ℝ) {f g : ℝ → ℝ}

/-- The representer is in `L²(dt)` on `ℝ`. -/
theorem memLp_uRep_volume (h : MemH1 f g) : MemLp (uRep α f g) 2 volume := by
  have h1 : MemLp ((Ioo (-1 : ℝ) 1).indicator g) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).2
      ((memLp_PX_iff.1 h.memLp).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have h2 : MemLp ((Ioo (-ellAlpha α) (-1)).indicator (1 : ℝ → ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo (1 : ℝ)
      (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  have h3 : MemLp ((Ioo (1 : ℝ) (ellAlpha α)).indicator (1 : ℝ → ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo (1 : ℝ)
      (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  exact (h1.const_mul _).add ((h2.sub h3).const_mul _)

/-- The representer is integrable on `[−ℓ_α, ℓ_α]`. -/
theorem integrableOn_uRep (h : MemH1 f g) :
    IntegrableOn (uRep α f g) (Icc (-ellAlpha α) (ellAlpha α)) volume :=
  ((memLp_uRep_volume α h).restrict _).integrable one_le_two

/-- The representer is in `L²(ϖ)`. -/
theorem memLp_uRep (hα : 0 < α) (h : MemH1 f g) : MemLp (uRep α f g) 2 (uniformThreshold α) :=
  (memLp_uniformThreshold_iff hα).2 ((memLp_uRep_volume α h).restrict _)

/-- Interval integrability of the representer on subintervals of `[−ℓ_α, ℓ_α]`. -/
theorem intervalIntegrable_uRep (h : MemH1 f g) {a b : ℝ} (ha : -ellAlpha α ≤ a)
    (hb : b ≤ ellAlpha α) (hab : a ≤ b) : IntervalIntegrable (uRep α f g) volume a b :=
  intervalIntegrable_of_integrableOn_Icc (integrableOn_uRep α h) ha hb hab

/-- `∫_a^b u_ϖ† = ℓ_α ∫_a^b g` for `−1 ≤ a ≤ b ≤ 1`. -/
theorem integral_uRep_of_subset (hα : 0 < α) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∫ t in a..b, uRep α f g t = ellAlpha α * ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
    uRep_of_mem_Ioo α hα f g ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `∫_{−ℓ_α}^{−1} u_ϖ† = (ℓ_α − 1)(1 + α) c₀`. -/
theorem integral_uRep_left (hα : 0 < α) :
    ∫ t in (-ellAlpha α)..(-1), uRep α f g t =
      (ellAlpha α - 1) * ((1 + α) * ((f 1 + f (-1)) / 2)) := by
  have hℓ := one_lt_ellAlpha hα
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => uRep_of_mem_left α f g ht),
    setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]
  ring

/-- `∫_1^{ℓ_α} u_ϖ† = −(ℓ_α − 1)(1 + α) c₀`. -/
theorem integral_uRep_right (hα : 0 < α) :
    ∫ t in (1 : ℝ)..(ellAlpha α), uRep α f g t =
      -((ellAlpha α - 1) * ((1 + α) * ((f 1 + f (-1)) / 2))) := by
  have hℓ := one_lt_ellAlpha hα
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => uRep_of_mem_right α f g ht),
    setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]
  ring

/-- **`S_ϖ u_ϖ† = f` on `[−1, 1]`** (`thm:rkhs-H1` (ii), "⊇"): the representer of
`eq:H1-representer` synthesizes `f`. -/
@[blueprint "thm:rkhs-H1-ii-range-supset"
  (statement := /-- For $f\in H^1(-1,1)$ with $f'=g$ and the representer $u_\varpi^\dagger$ of
    \eqref{eq:H1-representer}, $(S_\varpi u_\varpi^\dagger)(x)=f(x)$ for every $x\in[-1,1]$:
    with $a=(1+\alpha)c_0$,
    $S_\varpi u_\varpi^\dagger(x)=\frac1{2\ell_\alpha}\bigl[2a(\ell_\alpha-1)
    +\ell_\alpha(2f(x)-f(1)-f(-1))\bigr]=f(x)$ (Theorem~\ref{thm:rkhs-H1}(ii),
    $H^1\subseteq\ran S_\varpi$). -/)]
theorem synthesisFun_uRep (hα : 0 < α) (h : MemH1 f g) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    synthesisFun signFeature (uniformThreshold α) (uRep α f g) x = f x := by
  have hℓ := one_lt_ellAlpha hα
  have hα' : α ≠ 0 := hα.ne'
  have hI : ∀ a b, -ellAlpha α ≤ a → b ≤ ellAlpha α → a ≤ b →
      IntervalIntegrable (uRep α f g) volume a b :=
    fun a b ha hb hab => intervalIntegrable_uRep α h ha hb hab
  /-- Split `∫_{−ℓ}^x` at `−1` and `∫_x^{ℓ}` at `1`, and evaluate the four pieces. -/
  rw [synthesisFun_signFeature_eq α hα (integrableOn_uRep α h)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hI _ (-1) le_rfl (by linarith) (by linarith))
      (hI (-1) x (by linarith) (by linarith [hx.2]) hx.1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hI x 1 (by linarith [hx.1]) (by linarith) hx.2) (hI 1 _ (by linarith) le_rfl (by linarith)),
    integral_uRep_left α hα, integral_uRep_right α hα,
    integral_uRep_of_subset α hα le_rfl hx.2 hx.1,
    integral_uRep_of_subset α hα hx.1 le_rfl hx.2, ← h.sub_eq_integral le_rfl hx.2 hx.1,
    ← h.sub_eq_integral hx.1 le_rfl hx.2]
  unfold ellAlpha
  field_simp
  ring

end Representer

/-! ### Lebesgue differentiation: a function with vanishing primitive vanishes a.e. -/

/-- If `∫_a^x u = 0` for every `x ∈ [a, b]`, then `u = 0` a.e. on `(a, b)` (the Lebesgue
differentiation theorem along the intervals `[x, y]`, `y ↓ x`). -/
theorem ae_eq_zero_of_integral_eq_zero {u : ℝ → ℝ} {a b : ℝ}
    (hu : IntegrableOn u (Icc a b) volume) (h : ∀ x ∈ Icc a b, ∫ t in a..x, u t = 0) :
    u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  set w := (Icc a b).indicator u with hw
  have hwi : Integrable w volume := (integrable_indicator_iff measurableSet_Icc).2 hu
  have hI : ∀ x ∈ Icc a b, IntervalIntegrable u volume a x := fun x hx =>
    intervalIntegrable_of_integrableOn_Icc hu le_rfl hx.2 hx.1
  /-- Lebesgue differentiation for the integrable extension `w` of `u` by zero. -/
  have hV := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
    hwi.locallyIntegrable
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hV] with x hx hxab
  have h1 : Tendsto (fun y => ⨍ t in Icc x y, w t) (𝓝[>] x) (𝓝 (w x)) :=
    hx.comp (Real.tendsto_Icc_vitaliFamily_right x)
  /-- The averages over `[x, y]`, `x < y < b`, vanish: `∫_x^y u = ∫_a^y u − ∫_a^x u = 0`. -/
  have h2 : Tendsto (fun y => ⨍ t in Icc x y, w t) (𝓝[>] x) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hxab.2] with y hy
    have hwu : ∀ t ∈ Icc x y, w t = u t := fun t ht =>
      indicator_of_mem (s := Icc a b) ⟨hxab.1.le.trans ht.1, ht.2.trans hy.2.le⟩ u
    rw [setAverage_eq, setIntegral_congr_fun measurableSet_Icc hwu,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1.le,
      ← intervalIntegral.integral_interval_sub_left (hI y ⟨by linarith [hxab.1, hy.1], hy.2.le⟩)
        (hI x ⟨hxab.1.le, hxab.2.le⟩),
      h y ⟨by linarith [hxab.1, hy.1], hy.2.le⟩, h x ⟨hxab.1.le, hxab.2.le⟩, sub_zero, smul_zero]
  have h0 := tendsto_nhds_unique h1 h2
  simpa [hw, indicator_of_mem (Ioo_subset_Icc_self hxab)] using h0

/-! ### `thm:rkhs-H1` (i): the kernel operator is the integral operator with kernel `K^{(∞)}` -/

section Main

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:rkhs-H1` (i): `K^{(∞)} = S_ϖ S_ϖ*`.** The kernel operator of the sign feature with the
uniform threshold law is the integral operator on `L²(P_X)` with kernel
`K^{(∞)}(x, x') = 1 − c_α |x − x'|`. -/
@[blueprint "thm:rkhs-H1-i"
  (statement := /-- $K^{(\infty)}=S_\varpi S_\varpi^*$: for $r\in L^2(P_X)$ and $P_X$-a.e.\ $x$,
    $(S_\varpi S_\varpi^*r)(x)=\int_{-1}^1K^{(\infty)}(x,x')r(x')\,P_X(\dd x')$ with
    $K^{(\infty)}(x,x')=1-c_\alpha|x-x'|$ (Remark~\ref{rem:sign-network} and the integral
    representation of $S_\varpi S_\varpi^*$). -/)]
theorem coeFn_kernelOp_signFeature (r : Lp ℝ 2 PX) :
    (kernelOp signFeature PX (uniformThreshold α) r : ℝ → ℝ) =ᵐ[PX]
      fun x => ∫ x', kernelInf α x x' * r x' ∂PX := by
  have hα : 0 < α := Fact.out
  refine (coeFn_kernelOp_eq_integral_kernel signFeature PX (uniformThreshold α) r).trans ?_
  have hmem : ∀ᵐ x ∂PX, x ∈ Icc (-1 : ℝ) 1 := ae_PX_iff.2 (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with x hx
  refine integral_congr_ae (hmem.mono fun x' hx' => ?_)
  dsimp only
  rw [kernelFun_signFeature α hα (abs_le.2 hx) (abs_le.2 hx')]

/-! #### (ii) `ran S_ϖ = H¹(−1, 1)` -/

/-- The representer synthesizes `f`: `S_ϖ u_ϖ† = F` in `L²(P_X)` for every `F` with
representative `f ∈ H¹`. -/
theorem synthesis_toLp_uRep {f g : ℝ → ℝ} (h : MemH1 f g) {F : Lp ℝ 2 PX}
    (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    synthesis signFeature PX (uniformThreshold α) ((memLp_uRep α Fact.out h).toLp (uRep α f g)) =
      F := by
  have hα : 0 < α := Fact.out
  rw [synthesis_apply]
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  rw [synthesisFun_congr_ae signFeature (MemLp.coeFn_toLp _)]
  refine EventuallyEq.trans ?_ hF.symm
  exact ae_PX_iff.2 ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun x hx => synthesisFun_uRep α hα h hx))

/-- **`thm:rkhs-H1` (ii): `ran S_ϖ = H¹(−1, 1)`.** A class `F ∈ L²(P_X)` is representable by the
sign network if and only if it has an `H¹(−1, 1)` representative. -/
@[blueprint "thm:rkhs-H1-ii"
  (statement := /-- $\ran S_\varpi=H^1(-1,1)$ as classes in $L^2(P_X)$: $F\in L^2(P_X)$ is of the
    form $S_\varpi u$ with $u\in L^2(\varpi)$ if and only if $F$ has a representative
    $f\in H^1(-1,1)$. ($S_\varpi u$ is the primitive of $u/\ell_\alpha$; conversely
    $f=S_\varpi u_\varpi^\dagger$ with the representer \eqref{eq:H1-representer}.) -/)]
theorem representable_iff_memH1 (F : Lp ℝ 2 PX) :
    Representable signFeature PX (uniformThreshold α) F ↔
      ∃ f g : ℝ → ℝ, MemH1 f g ∧ (F : ℝ → ℝ) =ᵐ[PX] f := by
  have hα : 0 < α := Fact.out
  constructor
  · intro hF
    obtain ⟨u, hu⟩ := (representable_iff _ _ _ F).1 hF
    refine ⟨synthesisFun signFeature (uniformThreshold α) u, fun t => u t / ellAlpha α,
      memH1_synthesisFun α hα (Lp.memLp u), ?_⟩
    rw [← hu]
    exact coeFn_synthesis _ _ _ u
  · rintro ⟨f, g, h, hF⟩
    exact (representable_iff _ _ _ F).2 ⟨_, synthesis_toLp_uRep α h hF⟩

/-! #### (v) the kernel of `S_ϖ` -/

/-- **`thm:rkhs-H1` (v): the kernel of `S_ϖ`.**
`ker S_ϖ = {u ∈ L²(ϖ) : u = 0 a.e. on (−1, 1), ∫_{−ℓ_α}^{−1} u = ∫_1^{ℓ_α} u}`. -/
@[blueprint "thm:rkhs-H1-v"
  (statement := /-- $\ker S_\varpi=\{u\in L^2(\varpi):u=0\text{ a.e.\ on }(-1,1),\
    \int_{-\ell_\alpha}^{-1}u=\int_1^{\ell_\alpha}u\}$. ($S_\varpi u=0$ if and only if the
    $H^1$ function $h=S_\varpi u$ vanishes on $[-1,1]$, i.e.\ $h'=u/\ell_\alpha=0$ a.e.\ on
    $(-1,1)$ and
    $h(1)+h(-1)=\frac1{\ell_\alpha}[\int_{-\ell_\alpha}^{-1}u-\int_1^{\ell_\alpha}u]=0$;
    the first condition uses the Lebesgue differentiation theorem.) -/)]
theorem mem_ker_synthesis_iff (u : Lp ℝ 2 (uniformThreshold α)) :
    u ∈ (synthesis signFeature PX (uniformThreshold α)).ker ↔
      ((u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 ∧
        ∫ t in (-ellAlpha α)..(-1), u t = ∫ t in (1 : ℝ)..(ellAlpha α), u t) := by
  have hα : 0 < α := Fact.out
  have hℓ := one_lt_ellAlpha hα
  have hui := integrableOn_Icc_of_memLp_uniformThreshold hα (Lp.memLp u)
  have hI : ∀ a b, -ellAlpha α ≤ a → b ≤ ellAlpha α → a ≤ b →
      IntervalIntegrable (u : ℝ → ℝ) volume a b :=
    fun a b ha hb hab => intervalIntegrable_of_integrableOn_Icc hui ha hb hab
  have hF : MemH1 (synthesisFun signFeature (uniformThreshold α) u) (fun t => u t / ellAlpha α) :=
    memH1_synthesisFun α hα (Lp.memLp u)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h0
    /-- Step 1: `S_ϖ u = 0` a.e. on `[−1, 1]`, hence everywhere on `[−1, 1]` by continuity. -/
    have hae : synthesisFun signFeature (uniformThreshold α) u =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
        0 := by
      rw [Filter.EventuallyEq, ← ae_PX_iff]
      refine (coeFn_synthesis signFeature PX (uniformThreshold α) u).symm.trans ?_
      rw [h0]
      exact Lp.coeFn_zero _ _ _
    have hEq : EqOn (synthesisFun signFeature (uniformThreshold α) u) 0 (Icc (-1 : ℝ) 1) :=
      Measure.eqOn_of_ae_eq hae hF.continuousOn continuousOn_const
        (by rw [interior_Icc, closure_Ioo (by norm_num)])
    /-- Step 2: the primitive `∫_{−1}^x u = ℓ_α (S_ϖ u (x) − S_ϖ u (−1))` vanishes on `[−1, 1]`. -/
    have hint : ∀ x ∈ Icc (-1 : ℝ) 1, ∫ t in (-1 : ℝ)..x, u t = 0 := by
      intro x hx
      have h1 := hF.sub_eq_integral le_rfl hx.2 hx.1
      rw [hEq hx, hEq ⟨le_rfl, by norm_num⟩, intervalIntegral.integral_div] at h1
      simp only [Pi.zero_apply, sub_zero] at h1
      rw [eq_comm, div_eq_zero_iff] at h1
      exact h1.resolve_right (by linarith)
    refine ⟨ae_eq_zero_of_integral_eq_zero (hui.mono_set (Icc_subset_Icc (by linarith) hℓ.le)) hint,
      ?_⟩
    /-- Step 3: `S_ϖ u (1) = (1/(2ℓ_α)) [∫_{−ℓ}^{−1} u + ∫_{−1}^1 u − ∫_1^{ℓ} u] = 0`. -/
    have h1 := synthesisFun_signFeature_eq α hα hui (x := 1) ⟨by linarith, hℓ.le⟩
    rw [hEq ⟨by norm_num, le_rfl⟩, Pi.zero_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hI _ (-1) le_rfl (by linarith) (by linarith))
        (hI (-1) 1 (by linarith) hℓ.le (by norm_num)),
      hint 1 ⟨by norm_num, le_rfl⟩, add_zero, eq_comm, mul_eq_zero, sub_eq_zero] at h1
    exact h1.resolve_left (by positivity)
  · rintro ⟨h0, hAB⟩
    /-- The condition `u = 0` a.e. on `(−1, 1)`, as a Lebesgue-a.e. statement on `[−1, 1]`. -/
    have h0' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (-1 : ℝ) 1 → (u : ℝ → ℝ) t = 0 := by
      rw [Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ae_restrict_iff' measurableSet_Icc] at h0
      exact h0
    have hC : ∀ x ∈ Icc (-1 : ℝ) 1, ∫ t in (-1 : ℝ)..x, u t = 0 := by
      intro x hx
      rw [← intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := x) (μ := volume) (E := ℝ)]
      refine intervalIntegral.integral_congr_ae (h0'.mono fun t ht htx => ?_)
      rw [uIoc_of_le hx.1] at htx
      exact ht ⟨htx.1.le, htx.2.trans hx.2⟩
    /-- `S_ϖ u (x) = (1/(2ℓ_α)) [∫_{−ℓ}^{−1} u + ∫_{−1}^x u − ∫_x^1 u − ∫_1^{ℓ} u] = 0` on
    `[−1, 1]`. -/
    apply Lp.ext
    refine (coeFn_synthesis _ _ _ u).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 PX).symm)
    refine ae_PX_iff.2 ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx => ?_))
    rw [Pi.zero_apply,
      synthesisFun_signFeature_eq α hα hui ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hI _ (-1) le_rfl (by linarith) (by linarith))
        (hI (-1) x (by linarith) (by linarith [hx.2]) hx.1),
      ← intervalIntegral.integral_add_adjacent_intervals (hI x 1 (by linarith [hx.1]) (by linarith)
        hx.2) (hI 1 _ (by linarith) le_rfl (by linarith)),
      ← intervalIntegral.integral_interval_sub_left (hI (-1) 1 (by linarith) hℓ.le (by norm_num))
        (hI (-1) x (by linarith) (by linarith [hx.2]) hx.1),
      hC x hx, hC 1 ⟨by norm_num, le_rfl⟩, hAB]
    ring

/-! #### (iii) the minimum-norm representer and its norm -/

/-- The representer `u_ϖ†` is orthogonal to `ker S_ϖ`: for `k ∈ ker S_ϖ`,
`⟪k, u_ϖ†⟫ = (1/(2ℓ_α)) [a ∫_{−ℓ}^{−1} k + ℓ_α ∫_{−1}^1 k g − a ∫_1^{ℓ} k] = 0` by (v). -/
theorem toLp_uRep_mem_orthogonal_ker {f g : ℝ → ℝ} (h : MemH1 f g) :
    (memLp_uRep α Fact.out h).toLp (uRep α f g) ∈
      ((synthesis signFeature PX (uniformThreshold α)).ker)ᗮ := by
  have hα : 0 < α := Fact.out
  have hℓ := one_lt_ellAlpha hα
  rw [Submodule.mem_orthogonal]
  intro k hk
  obtain ⟨hk0, hkAB⟩ := (mem_ker_synthesis_iff α k).1 hk
  have hk0' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (-1 : ℝ) 1 → (k : ℝ → ℝ) t = 0 := by
    rw [Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Icc,
      ae_restrict_iff' measurableSet_Icc] at hk0
    exact hk0
  /-- The product `k u_ϖ†` is integrable on `[−ℓ_α, ℓ_α]` (both factors are in `L²`). -/
  have hprod : IntegrableOn (fun t => (k : ℝ → ℝ) t * uRep α f g t)
      (Icc (-ellAlpha α) (ellAlpha α)) volume :=
    ((memLp_uniformThreshold_iff hα).1 (Lp.memLp k)).integrable_mul
      ((memLp_uRep_volume α h).restrict _)
  have hI : ∀ a b, -ellAlpha α ≤ a → b ≤ ellAlpha α → a ≤ b →
      IntervalIntegrable (fun t => (k : ℝ → ℝ) t * uRep α f g t) volume a b :=
    fun a b ha hb hab => intervalIntegrable_of_integrableOn_Icc hprod ha hb hab
  set a := (1 + α) * ((f 1 + f (-1)) / 2) with ha
  /-- The three pieces of `∫ k u_ϖ† dϖ`. -/
  have hleft : ∫ t in (-ellAlpha α)..(-1), (k : ℝ → ℝ) t * uRep α f g t =
      (∫ t in (-ellAlpha α)..(-1), (k : ℝ → ℝ) t) * a := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [uRep_of_mem_left α f g ht]
  have hright : ∫ t in (1 : ℝ)..(ellAlpha α), (k : ℝ → ℝ) t * uRep α f g t =
      (∫ t in (1 : ℝ)..(ellAlpha α), (k : ℝ → ℝ) t) * -a := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [uRep_of_mem_right α f g ht]
  have hmid : ∫ t in (-1 : ℝ)..1, (k : ℝ → ℝ) t * uRep α f g t = 0 := by
    rw [← intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := 1) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr_ae (hk0'.mono fun t ht htx => ?_)
    rw [uIoc_of_le (by norm_num)] at htx
    rw [ht ⟨htx.1.le, htx.2⟩, zero_mul]
  have hinner : ∫ t, ⟪(k : ℝ → ℝ) t, ((memLp_uRep α hα h).toLp (uRep α f g) : ℝ → ℝ) t⟫
      ∂(uniformThreshold α) = ∫ t, (k : ℝ → ℝ) t * uRep α f g t ∂(uniformThreshold α) :=
    integral_congr_ae ((MemLp.coeFn_toLp (memLp_uRep α hα h)).mono fun t ht => by
      simp [ht, mul_comm])
  rw [L2.inner_def, hinner, integral_uniformThreshold α hα,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hI _ (-1) le_rfl (by linarith) (by linarith)) (hI (-1) _ (by linarith) le_rfl (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (-1) 1 (by linarith) hℓ.le (by norm_num))
      (hI 1 _ (by linarith) le_rfl hℓ.le),
    hleft, hmid, hright, hkAB]
  ring

/-- **`thm:rkhs-H1` (iii), the minimum-norm representer.** For `F ∈ L²(P_X)` with an `H¹`
representative `f` (`f' = g`), the canonical ridgelet transform `S_ϖ† F` is the representer
`u_ϖ†` of `eq:H1-representer`. -/
@[blueprint "thm:rkhs-H1-iii-representer"
  (statement := /-- For $f\in H^1(-1,1)$ the minimum-norm representer is
    $S_\varpi^\dagger f=u_\varpi^\dagger$ \eqref{eq:H1-representer}: $u_\varpi^\dagger$ is a
    representer of $f$ and is orthogonal to $\ker S_\varpi$ (by (v)), hence is the unique
    representer in $(\ker S_\varpi)^\perp$
    (Lemma~\ref{lem:minimum-norm-representer-unique}). -/)]
theorem canonicalRidgelet_eq_uRep {f g : ℝ → ℝ} (h : MemH1 f g) {F : Lp ℝ 2 PX}
    (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    canonicalRidgelet signFeature PX (uniformThreshold α) F =
      (memLp_uRep α Fact.out h).toLp (uRep α f g) := by
  refine (eq_canonicalRidgelet_of_mem_orthogonal _ _ _ ?_ ?_).symm
  · exact synthesis_toLp_uRep α h hF
  · exact toLp_uRep_mem_orthogonal_ker α h

/-- The squared `L²(ϖ)` norm of the representer is the `H∞` norm:
`‖u_ϖ†‖² = (1/(2ℓ_α)) [2(ℓ_α − 1) a² + ℓ_α² ∫_{−1}^1 g²] = ℓ_α ‖g‖²_{L²(P_X)} + (1+α) c₀²`. -/
theorem norm_toLp_uRep_sq {f g : ℝ → ℝ} (h : MemH1 f g) :
    ‖(memLp_uRep α Fact.out h).toLp (uRep α f g)‖ ^ 2 = h1NormSq α f g := by
  have hα : 0 < α := Fact.out
  have hℓ := one_lt_ellAlpha hα
  have hα' : α ≠ 0 := hα.ne'
  have hsq : Integrable (fun t => uRep α f g t ^ 2) volume := (memLp_uRep_volume α h).integrable_sq
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t => uRep α f g t ^ 2) volume a b :=
    fun a b => hsq.intervalIntegrable
  set a := (1 + α) * ((f 1 + f (-1)) / 2) with ha
  have hleft : ∫ t in (-ellAlpha α)..(-1), uRep α f g t ^ 2 = (ellAlpha α - 1) * a ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [uRep_of_mem_left α f g ht]),
      setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hright : ∫ t in (1 : ℝ)..(ellAlpha α), uRep α f g t ^ 2 = (ellAlpha α - 1) * a ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [uRep_of_mem_right α f g ht]),
      setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hmid : ∫ t in (-1 : ℝ)..1, uRep α f g t ^ 2 =
      ellAlpha α ^ 2 * ∫ t in (-1 : ℝ)..1, g t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [uRep_of_mem_Ioo α hα f g ht, mul_pow]
  rw [norm_sq_eq_integral_sq,
    integral_congr_ae ((MemLp.coeFn_toLp (memLp_uRep α hα h)).mono fun t ht => by rw [ht]),
    integral_uniformThreshold α hα,
    ← intervalIntegral.integral_add_adjacent_intervals (hI _ (-1)) (hI (-1) _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (-1) 1) (hI 1 _), hleft, hmid, hright,
    h1NormSq, integral_PX]
  unfold ellAlpha
  field_simp
  ring

/-- **`thm:rkhs-H1` (iii), the norm identity `eq:H1-norm`.** For `F ∈ L²(P_X)` with an `H¹`
representative `f` (`f' = g`),
`‖S_ϖ† F‖²_{L²(ϖ)} = ‖f‖²_{H∞} = ((1+α)/α) ‖f'‖²_{L²(P_X)} + (1+α) ((f(1) + f(−1))/2)²`. -/
@[blueprint "thm:rkhs-H1-iii"
  (statement := /-- For $f\in H^1(-1,1)$ with $c_0=\frac{f(1)+f(-1)}2$,
    $\|S_\varpi^\dagger f\|^2_{L^2(\varpi)}=\|f\|^2_{\calH_\infty}
    =\frac{1+\alpha}\alpha\|f'\|^2_{L^2(P_X)}+(1+\alpha)c_0^2$ \eqref{eq:H1-norm}.
    ($\|u_\varpi^\dagger\|^2=\frac1{2\ell_\alpha}\bigl[\ell_\alpha^2\int_{-1}^1f'{}^2\dd x
    +\frac{2\ell_\alpha^2c_0^2}{\ell_\alpha-1}\bigr]$ with $\ell_\alpha=\frac{1+\alpha}\alpha$,
    $\frac{\ell_\alpha}{\ell_\alpha-1}=1+\alpha$.) -/)]
theorem norm_canonicalRidgelet_sq_eq_h1NormSq {f g : ℝ → ℝ} (h : MemH1 f g) {F : Lp ℝ 2 PX}
    (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    ‖canonicalRidgelet signFeature PX (uniformThreshold α) F‖ ^ 2 = h1NormSq α f g := by
  rw [canonicalRidgelet_eq_uRep α h hF, norm_toLp_uRep_sq α h]

/-! #### (iv) comparison with the standard `H¹` norm -/

-- TODO(thm:rkhs-H1-iv): the identity `ran (K^{(∞)})^{1/2} = H¹(−1, 1)` and
-- `‖(K^{(∞)})^{-1/2} f‖² = ‖f‖²_{H∞}` (`lem:range-sqrt` applied to `S_ϖ`) are not stated: the
-- library has no square root of the kernel operator (only eigenbasis-based powers in
-- `ToOperatorRidgelet/SpectralPower`).  Only the two elementary norm comparisons follow.

/-- **`thm:rkhs-H1` (iv), first comparison.** `‖f‖²_{H∞} ≤ ((1+α)/α) ‖f'‖² + (1+α) ‖f‖²_∞`
(`|c₀| ≤ ‖f‖_∞`). -/
@[blueprint "thm:rkhs-H1-iv-upper"
  (statement := /-- $\|f\|^2_{\calH_\infty}\le\frac{1+\alpha}\alpha\|f'\|^2_{L^2(P_X)}
    +(1+\alpha)\|f\|_\infty^2$, since $|c_0|\le\|f\|_\infty$. -/)]
theorem h1NormSq_le {f g : ℝ → ℝ} {M : ℝ} (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ M) :
    h1NormSq α f g ≤ ellAlpha α * ∫ x, g x ^ 2 ∂PX + (1 + α) * M ^ 2 := by
  have hα : 0 < α := Fact.out
  have h1 := hM 1 ⟨by norm_num, le_rfl⟩
  have h2 := hM (-1) ⟨le_rfl, by norm_num⟩
  have hc : |(f 1 + f (-1)) / 2| ≤ M := by
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (f 1) (f (-1))]
  have hsq : ((f 1 + f (-1)) / 2) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 1 + α)
  unfold h1NormSq
  linarith

/-- Cauchy–Schwarz on `[−1, 1]`: `(∫_{−1}^1 |g|)² ≤ 2 ∫_{−1}^1 g²` (from
`0 ≤ ∫_{−1}^1 (|g| − m)²` with `m = ½ ∫_{−1}^1 |g|`). -/
theorem sq_integral_abs_le {g : ℝ → ℝ} (hg : IntegrableOn g (Icc (-1 : ℝ) 1) volume)
    (hg2 : IntegrableOn (fun t => g t ^ 2) (Icc (-1 : ℝ) 1) volume) :
    (∫ t in (-1 : ℝ)..1, |g t|) ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..1, g t ^ 2 := by
  have hI1 : IntervalIntegrable (fun t => |g t|) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 hg.abs
  have hI2 : IntervalIntegrable (fun t => g t ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 hg2
  set m := (∫ t in (-1 : ℝ)..1, |g t|) / 2 with hm
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, (|g t| - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have hexp : ∀ t, (|g t| - m) ^ 2 = g t ^ 2 - 2 * m * |g t| + m ^ 2 := fun t => by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hexp] at hnn
  rw [intervalIntegral.integral_add (hI2.sub (hI1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hI2 (hI1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  rw [hm] at hnn
  nlinarith [hnn]

/-- **`thm:rkhs-H1` (iv), second comparison.** `‖f‖²_{L²(P_X)} ≤ 4 ‖f'‖²_{L²(dx)} + 2 c₀²`
(from `|f(x) − c₀| ≤ ½ ∫_{−1}^1 |f'| ≤ (½ ∫_{−1}^1 f'{}^2)^{1/2}`). -/
@[blueprint "thm:rkhs-H1-iv-lower"
  (statement := /-- $\|f\|^2_{L^2(P_X)}\le4\|f'\|^2_{L^2(\dd x)}+2c_0^2$, since
    $|f(x)-c_0|\le\frac12\bigl(|f(x)-f(1)|+|f(x)-f(-1)|\bigr)\le\frac12\int_{-1}^1|f'|
    \le\frac1{\sqrt2}\|f'\|_{L^2(\dd x)}$. -/)]
theorem integral_sq_le_of_memH1 {f g : ℝ → ℝ} (h : MemH1 f g) :
    ∫ x, f x ^ 2 ∂PX ≤ 4 * (∫ x in (-1 : ℝ)..1, g x ^ 2) + 2 * ((f 1 + f (-1)) / 2) ^ 2 := by
  set c := (f 1 + f (-1)) / 2 with hc
  set G := ∫ t in (-1 : ℝ)..1, g t ^ 2 with hG
  set A := ∫ t in (-1 : ℝ)..1, |g t| with hA
  have hg2 : IntegrableOn (fun t => g t ^ 2) (Icc (-1 : ℝ) 1) volume :=
    (memLp_PX_iff.1 h.memLp).integrable_sq
  have hCS : A ^ 2 ≤ 2 * G := sq_integral_abs_le h.integrableOn hg2
  have hGnn : 0 ≤ G := intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have habs : IntervalIntegrable (fun t => |g t|) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 h.integrableOn.abs
  /-- Pointwise bound on `[−1, 1]`: `|f(x) − c₀| ≤ A/2`, hence `f(x)² ≤ 2 (f x − c₀)² + 2c₀²
  ≤ A²/2 + 2c₀² ≤ G + 2c₀²`. -/
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, f x ^ 2 ≤ 4 * G + 2 * c ^ 2 := by
    intro x hx
    have e1 := h.sub_eq_integral hx.1 le_rfl hx.2
    have e2 := h.sub_eq_integral le_rfl hx.2 hx.1
    have b1 : |∫ t in x..1, g t| ≤ ∫ t in x..1, |g t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.2
    have b2 : |∫ t in (-1 : ℝ)..x, g t| ≤ ∫ t in (-1 : ℝ)..x, |g t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have hsum : (∫ t in (-1 : ℝ)..x, |g t|) + ∫ t in x..1, |g t| = A :=
      intervalIntegral.integral_add_adjacent_intervals
        (habs.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl hx.2))
        (habs.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hx.1 le_rfl))
    have hfc : |f x - c| ≤ A / 2 := by
      have : f x - c = ((f x - f 1) + (f x - f (-1))) / 2 := by rw [hc]; ring
      rw [this, abs_div, abs_two, div_le_div_iff_of_pos_right (by norm_num), ← hsum]
      calc |(f x - f 1) + (f x - f (-1))| ≤ |f x - f 1| + |f x - f (-1)| := abs_add_le _ _
        _ = |∫ t in x..1, g t| + |∫ t in (-1 : ℝ)..x, g t| := by
          rw [← neg_sub (f 1) (f x), abs_neg, e1, e2]
        _ ≤ (∫ t in x..1, |g t|) + ∫ t in (-1 : ℝ)..x, |g t| := add_le_add b1 b2
        _ = (∫ t in (-1 : ℝ)..x, |g t|) + ∫ t in x..1, |g t| := add_comm _ _
    have hfc2 : (f x - c) ^ 2 ≤ (A / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfc 2
    nlinarith [sq_nonneg (f x - 2 * c), hfc2, hCS, hGnn]
  /-- Integrate the pointwise bound against the probability measure `P_X`. -/
  have hint : Integrable (fun x => f x ^ 2) PX := h.memLp_self.integrable_sq
  calc ∫ x, f x ^ 2 ∂PX ≤ ∫ _x, (4 * G + 2 * c ^ 2) ∂PX := by
        refine integral_mono_ae hint (integrable_const _) ?_
        exact ae_PX_iff.2 ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hpt))
    _ = 4 * G + 2 * c ^ 2 := by simp

/-! ### `thm:range-K-limit` (i): the range of `K^{(∞)}` -/

/-- The analysis map `v = S* g₀` of `g₀ ∈ L²(P_X)` for the sign feature: `v ∈ H¹(−1, 1)` with
derivative `−g₀`, `v(x) − v(−1) = −∫_{−1}^x g₀`. -/
theorem memH1_analysis_signFeature (g₀ : Lp ℝ 2 PX) :
    MemH1 (analysis signFeature PX g₀) (fun x => -(g₀ : ℝ → ℝ) x) where
  memLp := (Lp.memLp g₀).neg
  eq_integral := by
    intro x hx
    have hg := integrableOn_Icc_of_memLp_PX (Lp.memLp g₀)
    have hI : ∀ a b, -1 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable (g₀ : ℝ → ℝ) volume a b :=
      fun a b ha hb hab => intervalIntegrable_of_integrableOn_Icc hg ha hb hab
    rw [analysis_signFeature_eq hg hx, analysis_signFeature_eq hg ⟨le_rfl, by norm_num⟩,
      intervalIntegral.integral_same, intervalIntegral.integral_neg,
      ← intervalIntegral.integral_interval_sub_left (hI (-1) 1 le_rfl le_rfl (by norm_num))
        (hI (-1) x le_rfl hx.2 hx.1)]
    ring

/-- **`thm:range-K-limit` (i), `ran K^{(∞)} ⊆ {f ∈ H² : boundary conditions}` and
`(K^{(∞)})⁻¹ f = −((1+α)/α) f''`.** For `g₀ ∈ L²(P_X)`, `K^{(∞)} g₀` has a representative
`f ∈ H²(−1, 1)` with `f'' = −c_α g₀`, i.e. `g₀ = −((1+α)/α) f''`, and
`f'(±1) = ∓(α/2)(f(1) + f(−1))`. -/
@[blueprint "thm:range-K-limit-i-subset"
  (statement := /-- If $f=K^{(\infty)}g_0$ with $g_0\in L^2(P_X)$, then $f\in H^2(-1,1)$ with
    $f''=-c_\alpha g_0$, i.e.\ $g_0=(K^{(\infty)})^{-1}f=-\frac{1+\alpha}\alpha f''$, and
    $f'(1)=-\frac\alpha2(f(1)+f(-1))$, $f'(-1)=+\frac\alpha2(f(1)+f(-1))$
    \eqref{eq:range-K-limit}. ($f=S_\varpi v$ with $v=S_\varpi^*g_0$, so $f'=v/\ell_\alpha$
    by Theorem~\ref{thm:rkhs-H1}(ii) and $v'=-g_0$; the boundary values come from
    $v=\pm\frac12\int g_0$ outside $[-1,1]$.) -/)]
theorem memH2_kernelOp (g₀ : Lp ℝ 2 PX) :
    ∃ f g h : ℝ → ℝ, MemH2 f g h ∧
      (kernelOp signFeature PX (uniformThreshold α) g₀ : ℝ → ℝ) =ᵐ[PX] f ∧
      (g₀ : ℝ → ℝ) =ᵐ[PX] (fun x => -ellAlpha α * h x) ∧ RangeKInfBoundary α f g := by
  have hα : 0 < α := Fact.out
  have hℓ := one_lt_ellAlpha hα
  have hα' : α ≠ 0 := hα.ne'
  set v := analysis signFeature PX g₀ with hvdef
  have hv : MemLp v 2 (uniformThreshold α) := memLp_analysis signFeature PX (uniformThreshold α) g₀
  have hvH1 : MemH1 v (fun x => -(g₀ : ℝ → ℝ) x) := memH1_analysis_signFeature g₀
  have hvi := integrableOn_Icc_of_memLp_uniformThreshold hα hv
  have hI : ∀ a b, -ellAlpha α ≤ a → b ≤ ellAlpha α → a ≤ b → IntervalIntegrable v volume a b :=
    fun a b ha hb hab => intervalIntegrable_of_integrableOn_Icc hvi ha hb hab
  have hg := integrableOn_Icc_of_memLp_PX (Lp.memLp g₀)
  set m := ∫ x in (-1 : ℝ)..1, (g₀ : ℝ → ℝ) x with hm
  refine ⟨synthesisFun signFeature (uniformThreshold α) v, fun t => v t / ellAlpha α,
    fun x => -cAlpha α * (g₀ : ℝ → ℝ) x, ⟨memH1_synthesisFun α hα hv, ?_⟩, ?_, ?_, ?_⟩
  · /-- `f' = v/ℓ_α ∈ H¹` with derivative `−g₀/ℓ_α = −c_α g₀`. -/
    refine ⟨((Lp.memLp g₀).const_mul _), fun x hx => ?_⟩
    have e := hvH1.sub_eq_integral le_rfl hx.2 hx.1
    rw [intervalIntegral.integral_neg] at e
    rw [intervalIntegral.integral_const_mul,
      show (∫ x in (-1 : ℝ)..x, (g₀ : ℝ → ℝ) x) = -(v x - v (-1)) by linarith]
    unfold cAlpha ellAlpha
    field_simp
    ring
  · /-- `K^{(∞)} g₀ = S_ϖ (S_ϖ* g₀)` and `S_ϖ* g₀ = v` a.e. -/
    rw [kernelOp, ContinuousLinearMap.comp_apply]
    refine (coeFn_synthesis _ _ _ _).trans (Filter.EventuallyEq.of_eq ?_)
    exact synthesisFun_congr_ae signFeature (coeFn_synthesisAdjoint signFeature PX _ g₀)
  · refine Eventually.of_forall fun x => ?_
    have := cAlpha_mul_ellAlpha hα
    simp only
    linear_combination (-(g₀ : ℝ → ℝ) x) * this
  · /-- Boundary values: `f'(±1) = v(±1)/ℓ_α = ∓ m/(2ℓ_α)` and
    `f(1) + f(−1) = (1/ℓ_α)[∫_{−ℓ}^{−1} v − ∫_1^{ℓ} v] = ((ℓ_α − 1)/ℓ_α) m`, `m = ∫_{−1}^1 g₀`. -/
    have hv1 : v 1 = -(1 / 2 * m) := by
      rw [hvdef, analysis_signFeature_eq hg ⟨by norm_num, le_rfl⟩, intervalIntegral.integral_same]
      ring
    have hv2 : v (-1) = 1 / 2 * m := by
      rw [hvdef, analysis_signFeature_eq hg ⟨le_rfl, by norm_num⟩, intervalIntegral.integral_same]
      ring
    have hleft : ∫ t in (-ellAlpha α)..(-1), v t = (ellAlpha α - 1) * (1 / 2 * m) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => analysis_signFeature_of_lt ht.2),
        setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul]
      ring
    have hright : ∫ t in (1 : ℝ)..(ellAlpha α), v t = -((ellAlpha α - 1) * (1 / 2 * m)) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => analysis_signFeature_of_gt ht.1),
        setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul]
      ring
    have hf1 := synthesisFun_signFeature_eq α hα hvi (x := 1) ⟨by linarith, hℓ.le⟩
    have hf2 := synthesisFun_signFeature_eq α hα hvi (x := -1) ⟨by linarith, by linarith⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hI _ (-1) le_rfl (by linarith) (by linarith)) (hI (-1) 1 (by linarith) hℓ.le (by norm_num)),
      hleft, hright] at hf1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hI (-1) 1 (by linarith) hℓ.le (by norm_num)) (hI 1 _ (by linarith) le_rfl hℓ.le),
      hleft, hright] at hf2
    refine ⟨?_, ?_⟩
    · simp only
      rw [hf1, hf2, hv1]
      unfold ellAlpha
      field_simp
      ring
    · simp only
      rw [hf1, hf2, hv2]
      unfold ellAlpha
      field_simp
      ring

/-- **`thm:range-K-limit` (i), `{f ∈ H² : boundary conditions} ⊆ ran K^{(∞)}`.** If
`f ∈ H²(−1, 1)` satisfies `f'(±1) = ∓(α/2)(f(1) + f(−1))`, then `f = K^{(∞)} g₀` with
`g₀ = −((1+α)/α) f''`. -/
@[blueprint "thm:range-K-limit-i-supset"
  (statement := /-- If $f\in H^2(-1,1)$ with $f'(1)=-\frac\alpha2(f(1)+f(-1))$ and
    $f'(-1)=+\frac\alpha2(f(1)+f(-1))$, then $f=K^{(\infty)}g_0$ for
    $g_0:=-\frac{1+\alpha}\alpha f''\in L^2(P_X)$ \eqref{eq:range-K-limit}.
    ($S_\varpi^*g_0=\ell_\alpha f'-\frac{\ell_\alpha}2(f'(1)+f'(-1))=\ell_\alpha f'$ on $(-1,1)$
    and $=\pm\frac{\ell_\alpha}2(f'(-1)-f'(1))=\pm(1+\alpha)c_0$ outside, i.e.\
    $S_\varpi^*g_0=u_\varpi^\dagger$, and $S_\varpi u_\varpi^\dagger=f$ by
    Theorem~\ref{thm:rkhs-H1}(ii).) -/)]
theorem kernelOp_eq_of_memH2 {f g h : ℝ → ℝ} (h2 : MemH2 f g h) (hb : RangeKInfBoundary α f g)
    {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    kernelOp signFeature PX (uniformThreshold α) G₀ = F := by
  have hα : 0 < α := Fact.out
  have hℓ := one_lt_ellAlpha hα
  have hα' : α ≠ 0 := hα.ne'
  have hh : IntegrableOn (fun x => -ellAlpha α * h x) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_Icc_of_memLp_PX (h2.deriv_memH1.memLp.const_mul _)
  have hI : ∀ a b, -1 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable h volume a b :=
    fun a b ha hb hab => h2.deriv_memH1.intervalIntegrable ha hb hab
  obtain ⟨hb1, hb2⟩ := hb
  /-- `S* G₀ = S* (−ℓ_α h)` pointwise (the analysis map only sees the `P_X`-class). -/
  have hG' : ∀ t, analysis signFeature PX (G₀ : ℝ → ℝ) t =
      analysis signFeature PX (fun x => -ellAlpha α * h x) t := fun t =>
    integral_congr_ae (hG.mono fun x hx => by dsimp only; rw [hx])
  /-- `S* G₀ = u_ϖ†` on `(−ℓ, −1) ∪ (−1, 1) ∪ (1, ℓ)`, hence `ϖ`-a.e. -/
  have hae : analysis signFeature PX (G₀ : ℝ → ℝ) =ᵐ[uniformThreshold α] uRep α f g := by
    rw [Filter.EventuallyEq, ae_uniformThreshold_iff hα, ae_restrict_iff' measurableSet_Icc]
    have hpt : ∀ c : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := fun c => by
      rw [ae_iff]; simp
    filter_upwards [hpt (-ellAlpha α), hpt (-1), hpt 1, hpt (ellAlpha α)] with t h1 h2' h3 h4 ht
    rw [hG' t]
    rcases lt_or_gt_of_ne h2' with hlt | hgt
    · /-- `t ∈ (−ℓ_α, −1)`: `S* G₀ (t) = −(ℓ_α/2)(f'(1) − f'(−1)) = (1+α) c₀`. -/
      rw [analysis_signFeature_of_lt hlt, intervalIntegral.integral_const_mul,
        ← h2.deriv_memH1.sub_eq_integral le_rfl le_rfl (by norm_num),
        uRep_of_mem_left α f g ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), hlt⟩, hb1, hb2]
      unfold ellAlpha
      field_simp
      ring
    rcases lt_or_gt_of_ne h3 with hlt' | hgt'
    · /-- `t ∈ (−1, 1)`: `S* G₀ (t) = ℓ_α f'(t) − (ℓ_α/2)(f'(1) + f'(−1)) = ℓ_α f'(t)`. -/
      rw [analysis_signFeature_eq hh ⟨hgt.le, hlt'.le⟩, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, ← h2.deriv_memH1.sub_eq_integral hgt.le le_rfl hlt'.le,
        ← h2.deriv_memH1.sub_eq_integral le_rfl hlt'.le hgt.le,
        uRep_of_mem_Ioo α hα f g ⟨hgt, hlt'⟩, hb1, hb2]
      ring
    · /-- `t ∈ (1, ℓ_α)`: `S* G₀ (t) = (ℓ_α/2)(f'(1) − f'(−1)) = −(1+α) c₀`. -/
      rw [analysis_signFeature_of_gt hgt', intervalIntegral.integral_const_mul,
        ← h2.deriv_memH1.sub_eq_integral le_rfl le_rfl (by norm_num),
        uRep_of_mem_right α f g ⟨hgt', lt_of_le_of_ne ht.2 h4⟩, hb1, hb2]
      unfold ellAlpha
      field_simp
      ring
  rw [kernelOp, ContinuousLinearMap.comp_apply, synthesisAdjoint_eq_toLp,
    (MemLp.toLp_eq_toLp_iff _ (memLp_uRep α hα h2.memH1)).2 hae]
  exact synthesis_toLp_uRep α h2.memH1 hF

end Main

end LeanTends2Ridgelet
