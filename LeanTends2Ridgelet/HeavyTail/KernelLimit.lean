import Mathlib
import Architect
import LeanTends2Ridgelet.HeavyTail.BiasIntegral

/-!
# Heavy-tailed hidden laws: the explicit decomposition of `K^{(L)}` and its limit

Section 12 of the paper, `prop:kernel-decomposition` and `thm:kernel-limit`:

* the elementary bounds `1 ≤ s coth s ≤ 1 + s²/3` (`one_le_xcoth`, `xcoth_sub_one_le`), the
  continuity of `s coth s` and the bound `2s/(e^{2s} − 1) ≤ e^{−s}`;
* `eq:I-alpha`: `I_α(S) = S^{1+α}/(1+α) − S^α/α + J_α(S)`, `0 ≤ J_α(S) ≤ min(S^α/α, D_α)`,
  `0 ≤ I_α(S) ≤ S^{2+α}/(3(2+α))`;
* `eq:Psi-L`: `Ψ_L(d) = M_L + |d|^{−α} (I_α(L|d|) − I_α(|d|/L))` for `d ≠ 0`;
* `eq:kernel-decomposition`: `K^{(L)}(x, x') = 1 − Ψ_L(d)/(L M_L) + ℰ_L(x, x')/(4 L M_L)` and
  `0 ≤ ℰ_L ≤ 2^{3−α} L^{α−1} + 8 e^{−L} M_L`;
* `eq:kernel-difference`: `K^{(L)} − K^{(∞)} = T₁ − T₂ − T₃ + T₄ + T₅` for `x ≠ x'`, the bounds on
  the five terms, the diagonal `K^{(L)}(x, x) = 1 − 1/L + T₅` and the uniform bound
  `|K^{(L)} − K^{(∞)}| ≤ C_α L^{−min(1, 2α)}` (`eq:eps-L`).

The operator-norm bound `‖K^{(L)} − K^{(∞)}‖ ≤ sup |K^{(L)} − K^{(∞)}|` of `eq:eps-L` is in
`LeanTends2Ridgelet.HeavyTail.Resolvent`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

/-! ### Monotonicity from a nonnegative derivative -/

/-- A function with a nonnegative derivative on `[0, ∞)` is monotone there. -/
theorem monotoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) : MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact fun x _ => (hf x).continuousAt.continuousWithinAt
  · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hf x).deriv]
    exact h x (le_of_lt hx)

/-! ### Elementary bounds on `s coth s` -/

/-- `sinh s ≤ s cosh s` for `s ≥ 0`. -/
theorem sinh_le_self_mul_cosh {s : ℝ} (hs : 0 ≤ s) : Real.sinh s ≤ s * Real.cosh s := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := by
    intro x
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hmono := monotoneOn_Ici_of_hasDerivAt hderiv fun x hx =>
    mul_nonneg hx (Real.sinh_nonneg_iff.mpr hx)
  have := hmono (self_mem_Ici) hs hs
  simpa using this

/-- `s cosh s ≤ (1 + s²/3) sinh s` for `s ≥ 0` (the Langevin bound `coth s − 1/s ≤ s/3`). -/
theorem self_mul_cosh_le {s : ℝ} (hs : 0 ≤ s) :
    s * Real.cosh s ≤ (1 + s ^ 2 / 3) * Real.sinh s := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => (1 + x ^ 2 / 3) * Real.sinh x - x * Real.cosh x)
      (x / 3 * (x * Real.cosh x - Real.sinh x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 3) (2 * x / 3) x := by
      have := ((hasDerivAt_pow 2 x).div_const 3).const_add 1
      exact this.congr_deriv (by norm_num)
    have := (h1.mul (Real.hasDerivAt_sinh x)).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x))
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hmono := monotoneOn_Ici_of_hasDerivAt hderiv fun x hx =>
    mul_nonneg (by positivity) (by linarith [sinh_le_self_mul_cosh hx])
  have := hmono (self_mem_Ici) hs hs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.sinh_zero, mul_zero, zero_mul, sub_zero] at this
  linarith

/-- `1 ≤ s coth s`. -/
theorem one_le_xcoth (s : ℝ) : 1 ≤ xcoth s := by
  wlog hs : 0 ≤ s generalizing s
  · rw [← xcoth_neg]; exact this (-s) (by linarith)
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · rw [xcoth_of_ne_zero h.ne', le_div_iff₀ (Real.sinh_pos_iff.mpr h), one_mul]
    exact sinh_le_self_mul_cosh hs

/-- `s coth s − 1 ≤ s²/3`. -/
theorem xcoth_sub_one_le (s : ℝ) : xcoth s - 1 ≤ s ^ 2 / 3 := by
  wlog hs : 0 ≤ s generalizing s
  · rw [← xcoth_neg, ← neg_sq]; exact this (-s) (by linarith)
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · rw [xcoth_of_ne_zero h.ne', sub_le_iff_le_add, div_le_iff₀ (Real.sinh_pos_iff.mpr h)]
    linarith [self_mul_cosh_le hs]

/-- `|s coth s| ≤ 1 + s²/3`. -/
theorem abs_xcoth_le (s : ℝ) : |xcoth s| ≤ 1 + s ^ 2 / 3 := by
  rw [abs_of_pos (by linarith [one_le_xcoth s])]
  linarith [xcoth_sub_one_le s]

/-- `s coth s` is continuous (at `0` by the squeeze `1 ≤ s coth s ≤ 1 + s²/3`). -/
theorem continuous_xcoth : Continuous xcoth := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, xcoth_zero]
    have h1 : Tendsto (fun s : ℝ => (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
    have h2 : Tendsto (fun s : ℝ => 1 + s ^ 2 / 3) (𝓝 0) (𝓝 1) := by
      have : Tendsto (fun s : ℝ => 1 + s ^ 2 / 3) (𝓝 0) (𝓝 (1 + 0 ^ 2 / 3)) :=
        (continuous_const.add ((continuous_pow 2).div_const 3)).tendsto 0
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun t => one_le_xcoth t)
      (fun t => by linarith [xcoth_sub_one_le t])
  · have hc : ContinuousAt (fun s => s * Real.cosh s / Real.sinh s) s :=
      (continuousAt_id.mul Real.continuous_cosh.continuousAt).div
        Real.continuous_sinh.continuousAt (by
          intro h; exact hs (Real.sinh_injective (by rw [h, Real.sinh_zero])))
    refine hc.congr (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hs) fun t ht => ?_)
    exact (xcoth_of_ne_zero ht).symm

/-- `s coth s` is measurable. -/
theorem measurable_xcoth : Measurable xcoth := continuous_xcoth.measurable

/-! ### The function `2s / (e^{2s} − 1)` -/

/-- `0 ≤ 2s/(e^{2s} − 1)` for `s ≥ 0`. -/
theorem two_mul_div_exp_sub_one_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 2 * s / (Real.exp (2 * s) - 1) :=
  div_nonneg (by linarith) (by linarith [Real.one_le_exp (by linarith : 0 ≤ 2 * s)])

/-- `2s/(e^{2s} − 1) ≤ e^{−s}` for `s > 0` (from `e^{2s} − 1 = 2 e^s sinh s ≥ 2 e^s s`). -/
theorem two_mul_div_exp_sub_one_le {s : ℝ} (hs : 0 < s) :
    2 * s / (Real.exp (2 * s) - 1) ≤ Real.exp (-s) := by
  have hE : 0 < Real.exp s := Real.exp_pos s
  have h1 : Real.exp (2 * s) - 1 = 2 * Real.exp s * Real.sinh s := by
    rw [Real.sinh_eq, Real.exp_neg, two_mul, Real.exp_add]; field_simp
  have h2 : s ≤ Real.sinh s := Real.self_le_sinh_iff.mpr hs.le
  have h3 : 0 < Real.exp (2 * s) - 1 := by
    rw [h1]; exact mul_pos (by positivity) (Real.sinh_pos_iff.mpr hs)
  rw [div_le_iff₀ h3, h1, Real.exp_neg]
  have h4 : (Real.exp s)⁻¹ * (2 * Real.exp s * Real.sinh s) = 2 * Real.sinh s := by
    field_simp
  rw [h4]
  linarith

/-- `2s/(e^{2s} − 1) ≤ 1` for `s ≥ 0`. -/
theorem two_mul_div_exp_sub_one_le_one {s : ℝ} (hs : 0 ≤ s) :
    2 * s / (Real.exp (2 * s) - 1) ≤ 1 := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · exact (two_mul_div_exp_sub_one_le h).trans (Real.exp_le_one_iff.mpr (by linarith))

/-- `2s^α/(e^{2s} − 1) = s^{α−1} · 2s/(e^{2s} − 1)` for `s > 0`. -/
theorem jfun_eq {α s : ℝ} (hs : 0 < s) :
    2 * s ^ α / (Real.exp (2 * s) - 1) = s ^ (α - 1) * (2 * s / (Real.exp (2 * s) - 1)) := by
  have : s ^ α = s ^ (α - 1) * s := by
    rw [← Real.rpow_add_one hs.ne']; ring_nf
  rw [this]; ring

/-- `0 ≤ 2s^α/(e^{2s} − 1)` for `s ≥ 0`. -/
theorem jfun_nonneg {α s : ℝ} (hs : 0 ≤ s) : 0 ≤ 2 * s ^ α / (Real.exp (2 * s) - 1) :=
  div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hs _))
    (by linarith [Real.one_le_exp (by linarith : 0 ≤ 2 * s)])

/-- `2s^α/(e^{2s} − 1) ≤ s^{α−1}` for `s ≥ 0`. -/
theorem jfun_le_rpow {α s : ℝ} (hs : 0 ≤ s) :
    2 * s ^ α / (Real.exp (2 * s) - 1) ≤ s ^ (α - 1) := by
  rcases hs.eq_or_lt with h | h
  · subst h
    simp only [mul_zero, Real.exp_zero, sub_self, div_zero]
    exact Real.rpow_nonneg le_rfl _
  · rw [jfun_eq h]
    exact mul_le_of_le_one_right (Real.rpow_nonneg h.le _) (two_mul_div_exp_sub_one_le_one hs)

/-- `2s^α/(e^{2s} − 1) ≤ e^{−s} s^{α−1}` for `s > 0`. -/
theorem jfun_le_exp_mul_rpow {α s : ℝ} (hs : 0 < s) :
    2 * s ^ α / (Real.exp (2 * s) - 1) ≤ Real.exp (-s) * s ^ (α - 1) := by
  rw [jfun_eq hs, mul_comm]
  exact mul_le_mul_of_nonneg_right (two_mul_div_exp_sub_one_le hs) (Real.rpow_nonneg hs.le _)

/-- The integrand of `J_α` is measurable. -/
theorem measurable_jfun (α : ℝ) :
    Measurable fun s : ℝ => 2 * s ^ α / (Real.exp (2 * s) - 1) :=
  ((measurable_id.pow_const α).const_mul 2).div
    ((Real.measurable_exp.comp (measurable_id.const_mul 2)).sub measurable_const)

/-- The integrand of `J_α` is integrable on `(0, ∞)` for `α > 0` (`D_α < ∞`): it is bounded
by `e^{−s} s^{α−1}`, the Gamma integrand. -/
theorem integrableOn_jfun_Ioi (α : ℝ) (hα : 0 < α) :
    IntegrableOn (fun s : ℝ => 2 * s ^ α / (Real.exp (2 * s) - 1)) (Ioi 0) := by
  have hG := Real.GammaIntegral_convergent hα
  refine hG.mono' (measurable_jfun α).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (jfun_nonneg (le_of_lt hs))]
  exact jfun_le_exp_mul_rpow hs

/-- The integrand of `J_α` is interval integrable on `[0, S]` for `α > 0`. -/
theorem intervalIntegrable_jfun (α S : ℝ) (hα : 0 < α) (hS : 0 ≤ S) :
    IntervalIntegrable (fun s : ℝ => 2 * s ^ α / (Real.exp (2 * s) - 1)) volume 0 S := by
  refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)).mono_fun
    (measurable_jfun α).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
  rw [uIoc_of_le hS] at hs
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (jfun_nonneg hs.1.le),
    abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  exact jfun_le_rpow hs.1.le

/-! ### `J_α` and `D_α` -/

/-- `0 ≤ J_α(S)` for `S ≥ 0`. -/
@[blueprint "lem:ht-J-alpha-nonneg"
  (statement := /-- For $S\ge0$, $J_\alpha(S)\ge0$. -/)]
theorem Jalpha_nonneg (α S : ℝ) (hS : 0 ≤ S) : 0 ≤ Jalpha α S :=
  intervalIntegral.integral_nonneg hS fun _ hs => jfun_nonneg hs.1

/-- `J_α(S) ≤ S^α/α` for `S ≥ 0`, `α > 0` (from `2s/(e^{2s} − 1) ≤ 1`). -/
@[blueprint "lem:ht-J-alpha-le-rpow"
  (statement := /-- For $0<\alpha$ and $S\ge0$, $J_\alpha(S)\le S^\alpha/\alpha$
    (from $\frac{2s}{e^{2s}-1}\le1$). -/)]
theorem Jalpha_le_rpow (α S : ℝ) (hα : 0 < α) (hS : 0 ≤ S) : Jalpha α S ≤ S ^ α / α := by
  unfold Jalpha
  calc ∫ s in (0 : ℝ)..S, 2 * s ^ α / (Real.exp (2 * s) - 1)
      ≤ ∫ s in (0 : ℝ)..S, s ^ (α - 1) :=
        intervalIntegral.integral_mono_on hS (intervalIntegrable_jfun α S hα hS)
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun s hs => jfun_le_rpow hs.1
    _ = S ^ α / α := by
        rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne']
        ring

/-- `J_α(S) ≤ D_α` for `S ≥ 0`, `α > 0` (`J_α ↑ D_α`, `eq:I-alpha`). -/
@[blueprint "lem:ht-J-alpha-le-D"
  (statement := /-- For $0<\alpha$ and $S\ge0$, $J_\alpha(S)\le D_\alpha
    =\int_0^\infty\frac{2s^\alpha}{e^{2s}-1}\dd s<\infty$ \eqref{eq:I-alpha}. -/)]
theorem Jalpha_le_Dalpha (α S : ℝ) (hα : 0 < α) (hS : 0 ≤ S) : Jalpha α S ≤ Dalpha α := by
  unfold Jalpha Dalpha
  rw [intervalIntegral.integral_of_le hS]
  refine setIntegral_mono_set (integrableOn_jfun_Ioi α hα) ?_ Ioc_subset_Ioi_self.eventuallyLE
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => jfun_nonneg (le_of_lt hs)

/-- `D_α ≥ 0`. -/
theorem Dalpha_nonneg (α : ℝ) : 0 ≤ Dalpha α :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => jfun_nonneg (le_of_lt hs)

/-! ### `I_α` -/

/-- The integrand `(s coth s − 1) s^{α−1}` of `I_α` is nonnegative for `s ≥ 0`. -/
theorem ifun_nonneg (α s : ℝ) (hs : 0 ≤ s) : 0 ≤ (xcoth s - 1) * s ^ (α - 1) :=
  mul_nonneg (by linarith [one_le_xcoth s]) (Real.rpow_nonneg hs _)

/-- The integrand of `I_α` is bounded by `s^{α+1}/3` for `s ≥ 0`. -/
theorem ifun_le (α s : ℝ) (hs : 0 ≤ s) : (xcoth s - 1) * s ^ (α - 1) ≤ s ^ (α + 1) / 3 := by
  rcases hs.eq_or_lt with h | h
  · subst h
    simp only [xcoth_zero, sub_self, zero_mul]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) (by norm_num)
  · have : s ^ (α + 1) = s ^ 2 * s ^ (α - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_add h]; ring_nf
    rw [this]
    have := xcoth_sub_one_le s
    have h2 := Real.rpow_nonneg h.le (α - 1)
    calc (xcoth s - 1) * s ^ (α - 1) ≤ s ^ 2 / 3 * s ^ (α - 1) := by gcongr
      _ = s ^ 2 * s ^ (α - 1) / 3 := by ring

/-- The integrand of `I_α` is measurable. -/
theorem measurable_ifun (α : ℝ) : Measurable fun s : ℝ => (xcoth s - 1) * s ^ (α - 1) :=
  (measurable_xcoth.sub measurable_const).mul (measurable_id.pow_const _)

/-- The integrand of `I_α` is interval integrable on `[0, S]` (`S ≥ 0`). -/
theorem intervalIntegrable_ifun (α S : ℝ) (hα : 0 < α) (hS : 0 ≤ S) :
    IntervalIntegrable (fun s : ℝ => (xcoth s - 1) * s ^ (α - 1)) volume 0 S := by
  have hc : IntervalIntegrable (fun s : ℝ => s ^ (α + 1) / 3) volume 0 S :=
    ((continuous_id.rpow_const fun s => Or.inr (by linarith)).div_const 3).intervalIntegrable 0 S
  refine hc.mono_fun (measurable_ifun α).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
  rw [uIoc_of_le hS] at hs
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (ifun_nonneg α s hs.1.le),
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) (by norm_num))]
  exact ifun_le α s hs.1.le

/-- `0 ≤ I_α(S)` for `S ≥ 0`. -/
@[blueprint "lem:ht-I-alpha-nonneg"
  (statement := /-- For $S\ge0$, $I_\alpha(S)\ge0$ (the integrand $(s\coth s-1)s^{\alpha-1}$
    is nonnegative). -/)]
theorem Ialpha_nonneg (α S : ℝ) (hS : 0 ≤ S) : 0 ≤ Ialpha α S :=
  intervalIntegral.integral_nonneg hS fun _ hs => ifun_nonneg α _ hs.1

/-- `I_α(S) ≤ S^{2+α}/(3(2+α))` for `S ≥ 0`, `α > 0` (from `s coth s − 1 ≤ s²/3`). -/
@[blueprint "lem:ht-I-alpha-le"
  (statement := /-- For $0<\alpha$ and $S\ge0$, $I_\alpha(S)\le\frac{S^{2+\alpha}}{3(2+\alpha)}$
    (from the Langevin bound $s\coth s-1\le s^2/3$). -/)]
theorem Ialpha_le (α S : ℝ) (hα : 0 < α) (hS : 0 ≤ S) :
    Ialpha α S ≤ S ^ (2 + α) / (3 * (2 + α)) := by
  unfold Ialpha
  have hc : IntervalIntegrable (fun s : ℝ => s ^ (α + 1) / 3) volume 0 S :=
    ((continuous_id.rpow_const fun s => Or.inr (by linarith)).div_const 3).intervalIntegrable 0 S
  calc ∫ s in (0 : ℝ)..S, (xcoth s - 1) * s ^ (α - 1)
      ≤ ∫ s in (0 : ℝ)..S, s ^ (α + 1) / 3 :=
        intervalIntegral.integral_mono_on hS (intervalIntegrable_ifun α S hα hS) hc
          fun s hs => ifun_le α s hs.1
    _ = S ^ (2 + α) / (3 * (2 + α)) := by
        rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith), sub_zero, show α + 1 + 1 = 2 + α by ring]
        field_simp

/-- **`eq:I-alpha`**: `I_α(S) = S^{1+α}/(1+α) − S^α/α + J_α(S)` for `S ≥ 0`, `0 < α`. -/
@[blueprint "lem:ht-I-alpha-eq"
  (statement := /-- For $0<\alpha$ and $S\ge0$,
    $I_\alpha(S)=\frac{S^{1+\alpha}}{1+\alpha}-\frac{S^\alpha}\alpha+J_\alpha(S)$
    \eqref{eq:I-alpha}: integrate $(s\coth s-1)s^{\alpha-1}=s^\alpha-s^{\alpha-1}
    +\frac{2s^\alpha}{e^{2s}-1}$, each term being integrable at $0$. -/)]
theorem Ialpha_eq (α S : ℝ) (hα : 0 < α) (hα1 : α < 1) (hS : 0 ≤ S) :
    Ialpha α S = S ^ (1 + α) / (1 + α) - S ^ α / α + Jalpha α S := by
  unfold Ialpha Jalpha
  /-- Step 1: the pointwise identity of the integrands on `[0, S]` (at `s = 0` both sides
  vanish). -/
  have hpt : ∀ s ∈ uIcc (0 : ℝ) S, (xcoth s - 1) * s ^ (α - 1) =
      (s ^ α - s ^ (α - 1)) + 2 * s ^ α / (Real.exp (2 * s) - 1) := by
    intro s hs
    rw [uIcc_of_le hS] at hs
    rcases hs.1.eq_or_lt with h | h
    · subst h
      simp [Real.zero_rpow hα.ne', Real.zero_rpow (sub_ne_zero.mpr hα1.ne)]
    · rw [jfun_eq h, xcoth_eq_of_pos h]
      have : s ^ α = s ^ (α - 1) * s := by
        rw [← Real.rpow_add_one h.ne']; ring_nf
      rw [this]; ring
  rw [intervalIntegral.integral_congr hpt]
  /-- Step 2: integrate term by term. -/
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ α) volume 0 S :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun s : ℝ => s ^ (α - 1)) volume 0 S :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_add (h1.sub h2) (intervalIntegrable_jfun α S hα hS),
    intervalIntegral.integral_sub h1 h2, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow (by positivity : α + 1 ≠ 0), Real.zero_rpow hα.ne',
    show α + 1 = 1 + α by ring]
  ring

/-! ### Even integrands on the annulus -/

/-- For an even integrable `f`, `∫_{1/L ≤ |w| ≤ L} f = 2 ∫_{1/L}^L f`. -/
theorem integral_annulusL_of_even {f : ℝ → ℝ} (L : ℝ) (hL : 1 ≤ L) (hf : ∀ w, f (-w) = f w)
    (hint : IntegrableOn f (annulusL L)) :
    ∫ w in annulusL L, f w = 2 * ∫ w in (1 / L)..L, f w := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 < 1 / L := by positivity
  have h1L : 1 / L ≤ L := by
    rw [div_le_iff₀ hL0]; nlinarith
  rw [annulusL_eq L hL0] at hint ⊢
  rw [setIntegral_union (Set.disjoint_left.mpr fun w hw hw' => by
        simp only [mem_Icc] at hw hw'; linarith) measurableSet_Icc
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)]
  have hpos : ∫ w in Icc (1 / L) L, f w = ∫ w in (1 / L)..L, f w := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h1L]
  have hneg : ∫ w in Icc (-L) (-(1 / L)), f w = ∫ w in (1 / L)..L, f w := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_neg f]
    simp only [hf]
  rw [hpos, hneg]; ring

/-! ### The inner bias integral over `[−L, L]` -/

/-- `{|b| > L}ᶜ = [−L, L]`. -/
theorem compl_setOf_abs_gt (L : ℝ) : {b : ℝ | L < |b|}ᶜ = Icc (-L) L := by
  ext b; simp [abs_le]

/-- The inner bias integral over `[−L, L]`:
`∫_{−L}^L tanh(wx − b) tanh(wx' − b) db = 2L − 2 (wd) coth(wd) + E_L(w; x, x')`, `d = x − x'`
(`eq:bias-integral-2` and `eq:bias-truncation`). -/
@[blueprint "lem:ht-inner-bias-integral"
  (statement := /-- For $L\ge0$ and $g_w(b)=\tanh(wx-b)\tanh(wx'-b)$,
    $\int_{-L}^Lg_w(b)\dd b=2L-\int_\R(1-g_w)\dd b+E_L(w;x,x')=2L-2wd\coth(wd)+E_L(w;x,x')$
    with $d=x-x'$ (\eqref{eq:bias-integral-2}, \eqref{eq:bias-truncation}). -/)]
theorem integral_Icc_tanh_mul_tanh (L w x x' : ℝ) (hL : 0 ≤ L) :
    ∫ b in Icc (-L) L, Real.tanh (w * x - b) * Real.tanh (w * x' - b) =
      2 * L - 2 * xcoth (w * (x - x')) + EL L w x x' := by
  have hf := integrable_one_sub_tanh_mul_tanh (w * x) (w * x')
  /-- Step 1: `∫_ℝ (1 − g_w) = ∫_{|b| > L} (1 − g_w) + ∫_{[−L, L]} (1 − g_w)`. -/
  have hsplit := integral_add_compl (measurableSet_abs_gt L) hf
  rw [compl_setOf_abs_gt, integral_one_sub_tanh_mul_tanh, ← mul_sub] at hsplit
  /-- Step 2: `∫_{[−L, L]} g_w = 2L − ∫_{[−L, L]} (1 − g_w)`. -/
  have hsub : ∫ b in Icc (-L) L, Real.tanh (w * x - b) * Real.tanh (w * x' - b) =
      (∫ _ in Icc (-L) L, (1 : ℝ)) -
        ∫ b in Icc (-L) L, (1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b)) := by
    have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-L) L) volume :=
      integrableOn_const measure_Icc_lt_top.ne
    rw [← integral_sub hone hf.integrableOn]
    congr 1; funext b; ring
  rw [hsub, setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  unfold EL
  linarith [hsplit]

/-! ### The kernel as an integral over the box -/

/-- The integrand `tanh(wx − b) tanh(wx' − b) |w|^{α−1}` is integrable on the box. -/
theorem integrableOn_tanh_mul_tanh_boxL (α L x x' : ℝ) (hL : 0 < L) :
    IntegrableOn (fun p : ℝ × ℝ =>
      Real.tanh (p.1 * x - p.2) * Real.tanh (p.1 * x' - p.2) * |p.1| ^ (α - 1)) (boxL L) := by
  refine (integrableOn_abs_rpow_boxL α L hL).mono' ?_ ?_
  · have h1 : Measurable fun p : ℝ × ℝ => Real.tanh (p.1 * x - p.2) :=
      Real.continuous_tanh.measurable.comp ((measurable_fst.mul_const x).sub measurable_snd)
    have h2 : Measurable fun p : ℝ × ℝ => Real.tanh (p.1 * x' - p.2) :=
      Real.continuous_tanh.measurable.comp ((measurable_fst.mul_const x').sub measurable_snd)
    exact ((h1.mul h2).mul (measurable_fst.abs.pow_const _)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
      (mul_le_one₀ (Real.abs_tanh_le_one _) (abs_nonneg _) (Real.abs_tanh_le_one _))

/-- `K^{(L)}(x, x') = Z_L^{−1} ∫_{B_L} tanh(wx − b) tanh(wx' − b) |w|^{α−1} dw db`. -/
@[blueprint "lem:ht-K-L-integral"
  (statement := /-- $Z_LK^{(L)}(x,x')=\int_{B_L}\tanh(wx-b)\tanh(wx'-b)\,|w|^{\alpha-1}\dd w\dd b$
    (Definition~\ref{def:truncated-law}). -/)]
theorem KL_eq_integral_boxL (α L x x' : ℝ) (hα : 0 < α) (hL : 1 < L) :
    KL α L x x' = (∫ p in boxL L,
      Real.tanh (p.1 * x - p.2) * Real.tanh (p.1 * x' - p.2) * |p.1| ^ (α - 1)) / ZL α L := by
  have hZ := ZL_pos α L hα hL
  unfold KL Feature.kernelFun truncatedLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| ^ (α - 1) / ZL α L))
    ((measurable_fst.abs.pow_const _).div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  congr 1; funext p
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hZ.le), smul_eq_mul,
    tanhFeature1_apply, tanhFeature1_apply]
  ring

/-! ### Integrability of the truncation error -/

/-- `w ↦ E_L(w; x, x')` is measurable (a parametric integral of a continuous function). -/
theorem measurable_EL (L x x' : ℝ) : Measurable fun w : ℝ => EL L w x x' := by
  unfold EL
  have hc : Continuous fun p : ℝ × ℝ =>
      1 - Real.tanh (p.1 * x - p.2) * Real.tanh (p.1 * x' - p.2) :=
    continuous_const.sub
      ((Real.continuous_tanh.comp ((continuous_fst.mul continuous_const).sub continuous_snd)).mul
        (Real.continuous_tanh.comp ((continuous_fst.mul continuous_const).sub continuous_snd)))
  exact (hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict {b : ℝ | L < |b|})).measurable

/-- `E_L(w; x, x') |w|^{α−1}` is integrable on the annulus (`E_L ≤ 4` there). -/
theorem integrableOn_EL_mul (α L x x' : ℝ) (hL : 0 < L) (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    IntegrableOn (fun w : ℝ => EL L w x x' * |w| ^ (α - 1)) (annulusL L) := by
  refine ((integrableOn_abs_rpow_annulusL α L hL).const_mul 4).mono'
    ((measurable_EL L x x').mul (measurable_id.abs.pow_const _)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_annulusL L hL) fun w hw => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (EL_nonneg _ _ _ _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  calc EL L w x x' ≤ 4 * Real.exp (-(2 * (L - |w|))) := EL_le hx hx' hw.2
    _ ≤ 4 * 1 := by gcongr; exact Real.exp_le_one_iff.mpr (by linarith [hw.2])
    _ = 4 := mul_one 4

/-- `(wd) coth(wd) |w|^{α−1}` is integrable on the annulus. -/
theorem integrableOn_xcoth_mul (α L d : ℝ) (hL : 0 < L) :
    IntegrableOn (fun w : ℝ => xcoth (w * d) * |w| ^ (α - 1)) (annulusL L) := by
  refine ContinuousOn.integrableOn_compact (isCompact_annulusL L hL) ?_
  refine (continuous_xcoth.comp (continuous_id.mul continuous_const)).continuousOn.mul
    (continuous_abs.continuousOn.rpow_const fun w hw => Or.inl ?_)
  have h : 0 < 1 / L := by positivity
  exact (lt_of_lt_of_le h hw.1).ne'

/-! ### The decomposition `eq:kernel-decomposition` -/

/-- `Z_L K^{(L)}(x, x') = 4 L M_L − 4 Ψ_L(d) + ℰ_L(x, x')`, `d = x − x'`. -/
@[blueprint "lem:ht-Z-L-K-L"
  (statement := /-- For $0<\alpha$, $L>1$ and $x,x'\in[-1,1]$, $d=x-x'$:
    $Z_LK^{(L)}(x,x')=2L\cdot2M_L-4\Psi_L(d)+\calE_L(x,x')$ (Fubini over $B_L$, the inner
    integral of Lemma~\ref{lem:ht-inner-bias-integral}, and the evenness of $wd\coth(wd)$
    in $w$). -/)]
theorem ZL_mul_KL (α L x x' : ℝ) (hα : 0 < α) (hL : 1 < L) (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    ZL α L * KL α L x x' = 4 * L * MLconst α L - 4 * PsiL α L (x - x') + calEL α L x x' := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 < 1 / L := by positivity
  have h1L : 1 / L ≤ L := by
    rw [div_le_iff₀ hL0]; nlinarith
  rw [KL_eq_integral_boxL α L x x' hα hL, mul_div_cancel₀ _ (ZL_pos α L hα hL).ne']
  /-- Step 1: Fubini over `B_L = A_L × [−L, L]`. -/
  have hint := integrableOn_tanh_mul_tanh_boxL α L x x' hL0
  rw [boxL_eq_prod, Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  /-- Step 2: the inner integral (`lem:ht-inner-bias-integral`). -/
  have hinner : ∀ w : ℝ, ∫ b in Icc (-L) L,
      Real.tanh (w * x - b) * Real.tanh (w * x' - b) * |w| ^ (α - 1) =
        2 * L * |w| ^ (α - 1) - 2 * (xcoth (w * (x - x')) * |w| ^ (α - 1)) +
          EL L w x x' * |w| ^ (α - 1) := by
    intro w
    rw [integral_mul_const, integral_Icc_tanh_mul_tanh L w x x' hL0.le]; ring
  simp only [hinner]
  /-- Step 3: split the outer integral into its three parts. -/
  have hi1 : IntegrableOn (fun w : ℝ => |w| ^ (α - 1)) (annulusL L) :=
    integrableOn_abs_rpow_annulusL α L hL0
  have hi2 := integrableOn_xcoth_mul α L (x - x') hL0
  have hi3 := integrableOn_EL_mul α L x x' hL0 hx hx'
  have hi12 : IntegrableOn (fun w : ℝ =>
      2 * L * |w| ^ (α - 1) - 2 * (xcoth (w * (x - x')) * |w| ^ (α - 1))) (annulusL L) :=
    (hi1.const_mul _).sub (hi2.const_mul _)
  rw [integral_add hi12 hi3, integral_sub (hi1.const_mul (2 * L)) (hi2.const_mul 2),
    integral_const_mul, integral_const_mul, integral_annulusL α L hα hL.le]
  /-- Step 4: `∫_{A_L} (wd) coth(wd) |w|^{α−1} dw = 2 Ψ_L(d)` by evenness. -/
  rw [integral_annulusL_of_even L hL.le (fun w => by simp only [neg_mul, xcoth_neg, abs_neg]) hi2]
  have hPsi : ∫ w in (1 / L)..L, xcoth (w * (x - x')) * |w| ^ (α - 1) = PsiL α L (x - x') := by
    unfold PsiL
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le h1L] at hw
    rw [abs_of_pos (lt_of_lt_of_le h1 hw.1)]
  rw [hPsi]
  unfold calEL
  ring

/-- **`eq:kernel-decomposition` (a)**: `K^{(L)}(x, x') = 1 − Ψ_L(d)/(L M_L) + ℰ_L(x, x')/(4 L M_L)`,
`d = x − x'`. -/
@[blueprint "prop:kernel-decomposition"
  (statement := /-- For $0<\alpha$, $L>1$, $x,x'\in[-1,1]$ and $d=x-x'$,
    $K^{(L)}(x,x')=1-\frac{\Psi_L(d)}{LM_L}+\frac{\calE_L(x,x')}{4LM_L}$
    \eqref{eq:kernel-decomposition}. -/)]
theorem KL_eq (α L x x' : ℝ) (hα : 0 < α) (hL : 1 < L) (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    KL α L x x' = 1 - PsiL α L (x - x') / (L * MLconst α L) +
      calEL α L x x' / (4 * L * MLconst α L) := by
  have hM := MLconst_pos α L hα hL
  have hL0 : 0 < L := by linarith
  have h := ZL_mul_KL α L x x' hα hL hx hx'
  have hZ : ZL α L = 4 * L * MLconst α L := rfl
  rw [hZ] at h
  have hne : 4 * L * MLconst α L ≠ 0 := by positivity
  rw [← mul_div_cancel_left₀ (KL α L x x') hne, h]
  field_simp

/-! ### The bound on `ℰ_L` -/

/-- `ℰ_L(x, x') ≥ 0`. -/
theorem calEL_nonneg (α L x x' : ℝ) (hL : 0 < L) : 0 ≤ calEL α L x x' :=
  setIntegral_nonneg (measurableSet_annulusL L hL) fun _ _ =>
    mul_nonneg (EL_nonneg _ _ _ _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- `∫_{L/2}^L e^{−2(L − w)} dw = (1 − e^{−L})/2`. -/
theorem integral_exp_neg_two_mul_sub (L : ℝ) :
    ∫ w in (L / 2)..L, Real.exp (-(2 * (L - w))) = (1 - Real.exp (-L)) / 2 := by
  have h : (fun w : ℝ => Real.exp (-(2 * (L - w)))) = fun w => Real.exp (2 * w + -(2 * L)) := by
    funext w; ring_nf
  rw [h, intervalIntegral.integral_comp_mul_add Real.exp two_ne_zero, integral_exp, smul_eq_mul,
    show 2 * L + -(2 * L) = 0 by ring, show 2 * (L / 2) + -(2 * L) = -L by ring, Real.exp_zero]
  ring

/-- `4 (L/2)^{α−1} = 2^{3−α} L^{α−1}`. -/
theorem four_mul_half_rpow (α L : ℝ) (hL : 0 < L) :
    4 * (L / 2) ^ (α - 1) = 2 ^ (3 - α) * L ^ (α - 1) := by
  rw [Real.div_rpow hL.le (by norm_num), show (3 - α) = 2 - (α - 1) by ring,
    Real.rpow_sub two_pos 2 (α - 1), Real.rpow_two]
  have : (2 : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp
  ring

/-- **`eq:kernel-decomposition` (b)**: `ℰ_L(x, x') ≤ 4 (L/2)^{α−1} + 8 e^{−L} M_L` for `L ≥ 2`,
`|x|, |x'| ≤ 1` (`4 (L/2)^{α−1} = 2^{3−α} L^{α−1}`). -/
@[blueprint "prop:kernel-decomposition-b"
  (statement := /-- For $0<\alpha<1$, $L\ge2$ and $x,x'\in[-1,1]$,
    $0\le\calE_L(x,x')\le2^{3-\alpha}L^{\alpha-1}+8e^{-L}M_L$ \eqref{eq:kernel-decomposition}:
    by \eqref{eq:bias-truncation}, $\calE_L\le8\int_{1/L}^Le^{-2(L-w)}w^{\alpha-1}\dd w$; on
    $[1/L,L/2]$, $e^{-2(L-w)}\le e^{-L}$, and on $[L/2,L]$, $w^{\alpha-1}\le(L/2)^{\alpha-1}$ and
    $\int_{L/2}^Le^{-2(L-w)}\dd w\le\frac12$. -/)]
theorem calEL_le (α L x x' : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 2 ≤ L) (hx : |x| ≤ 1)
    (hx' : |x'| ≤ 1) :
    calEL α L x x' ≤ 4 * (L / 2) ^ (α - 1) + 8 * Real.exp (-L) * MLconst α L := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 < 1 / L := by positivity
  have h1L2 : 1 / L ≤ L / 2 := by
    rw [div_le_div_iff₀ hL0 two_pos]; nlinarith
  have hL2 : L / 2 ≤ L := by linarith
  /-- Step 1: `E_L ≤ 4 e^{−2(L − |w|)}` pointwise (`lem:bias-truncation`). -/
  have hg : IntegrableOn (fun w : ℝ => 4 * Real.exp (-(2 * (L - |w|))) * |w| ^ (α - 1))
      (annulusL L) := by
    refine ContinuousOn.integrableOn_compact (isCompact_annulusL L hL0) ?_
    refine (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_abs).const_mul 2).neg)).continuousOn.mul
      (continuous_abs.continuousOn.rpow_const fun w hw => Or.inl ?_)
    exact (lt_of_lt_of_le h1 hw.1).ne'
  have step1 : calEL α L x x' ≤
      ∫ w in annulusL L, 4 * Real.exp (-(2 * (L - |w|))) * |w| ^ (α - 1) := by
    unfold calEL
    refine setIntegral_mono_on (integrableOn_EL_mul α L x x' hL0 hx hx') hg
      (measurableSet_annulusL L hL0) fun w hw => ?_
    exact mul_le_mul_of_nonneg_right (EL_le hx hx' hw.2) (Real.rpow_nonneg (abs_nonneg _) _)
  /-- Step 2: evenness and `|w| = w` on `[1/L, L]`. -/
  rw [integral_annulusL_of_even L (by linarith) (fun w => by simp only [abs_neg]) hg] at step1
  have step2 : ∫ w in (1 / L)..L, 4 * Real.exp (-(2 * (L - |w|))) * |w| ^ (α - 1) =
      4 * ∫ w in (1 / L)..L, Real.exp (-(2 * (L - w))) * w ^ (α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le (h1L2.trans hL2)] at hw
    rw [abs_of_pos (lt_of_lt_of_le h1 hw.1)]; ring
  rw [step2] at step1
  /-- Step 3: split at `L/2`. -/
  have hii : ∀ a b : ℝ, 1 / L ≤ a → a ≤ b →
      IntervalIntegrable (fun w : ℝ => Real.exp (-(2 * (L - w))) * w ^ (α - 1)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).const_mul 2).neg).continuousOn.mul
      (continuous_id.continuousOn.rpow_const fun w hw => Or.inl ?_)
    exact (lt_of_lt_of_le h1 (ha.trans hw.1)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ _ le_rfl h1L2)
    (hii _ _ h1L2 hL2)] at step1
  /-- Step 4: on `[1/L, L/2]`, `e^{−2(L − w)} ≤ e^{−L}` and `∫_{1/L}^{L/2} w^{α−1} ≤ M_L`. -/
  have hI1 : ∫ w in (1 / L)..(L / 2), Real.exp (-(2 * (L - w))) * w ^ (α - 1) ≤
      Real.exp (-L) * MLconst α L := by
    calc ∫ w in (1 / L)..(L / 2), Real.exp (-(2 * (L - w))) * w ^ (α - 1)
        ≤ ∫ w in (1 / L)..(L / 2), Real.exp (-L) * w ^ (α - 1) := by
          refine intervalIntegral.integral_mono_on h1L2 (hii _ _ le_rfl h1L2)
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
            fun w hw => ?_
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hw.2]))
            (Real.rpow_nonneg (by linarith [hw.1]) _)
      _ = Real.exp (-L) * ∫ w in (1 / L)..(L / 2), w ^ (α - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp (-L) * MLconst α L := by
          gcongr
          rw [← integral_rpow_annulus_pos α L hα hL0]
          refine intervalIntegral.integral_mono_interval le_rfl h1L2 hL2 ?_
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))
          exact ae_restrict_of_forall_mem measurableSet_Ioc fun w hw =>
            Real.rpow_nonneg (by linarith [hw.1]) _
  /-- Step 5: on `[L/2, L]`, `w^{α−1} ≤ (L/2)^{α−1}` and `∫_{L/2}^L e^{−2(L − w)} ≤ 1/2`. -/
  have hI2 : ∫ w in (L / 2)..L, Real.exp (-(2 * (L - w))) * w ^ (α - 1) ≤
      (L / 2) ^ (α - 1) / 2 := by
    have hc : IntervalIntegrable (fun w : ℝ => Real.exp (-(2 * (L - w))) * (L / 2) ^ (α - 1))
        volume (L / 2) L :=
      ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul 2).neg).mul
        continuous_const).intervalIntegrable _ _
    calc ∫ w in (L / 2)..L, Real.exp (-(2 * (L - w))) * w ^ (α - 1)
        ≤ ∫ w in (L / 2)..L, Real.exp (-(2 * (L - w))) * (L / 2) ^ (α - 1) := by
          refine intervalIntegral.integral_mono_on hL2 (hii _ _ h1L2 hL2) hc fun w hw => ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hw.1 (by linarith)) (Real.exp_pos _).le
      _ = (L / 2) ^ (α - 1) * ((1 - Real.exp (-L)) / 2) := by
          rw [intervalIntegral.integral_mul_const, integral_exp_neg_two_mul_sub, mul_comm]
      _ ≤ (L / 2) ^ (α - 1) / 2 := by
          have := Real.exp_pos (-L)
          have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ L / 2) (α - 1)
          nlinarith
  linarith

/-- **`eq:kernel-decomposition` (b)** in the paper's form:
`ℰ_L(x, x') ≤ 2^{3−α} L^{α−1} + 8 e^{−L} M_L`. -/
theorem calEL_le' (α L x x' : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 2 ≤ L) (hx : |x| ≤ 1)
    (hx' : |x'| ≤ 1) :
    calEL α L x x' ≤ 2 ^ (3 - α) * L ^ (α - 1) + 8 * Real.exp (-L) * MLconst α L := by
  rw [← four_mul_half_rpow α L (by linarith)]
  exact calEL_le α L x x' hα hα1 hL hx hx'

/-! ### `eq:Psi-L` -/

/-- `Ψ_L(0) = M_L`. -/
@[blueprint "lem:ht-Psi-L-zero"
  (statement := /-- $\Psi_L(0)=M_L$ \eqref{eq:Psi-L}. -/)]
theorem PsiL_zero (α L : ℝ) (hα : 0 < α) (hL : 0 < L) : PsiL α L 0 = MLconst α L := by
  unfold PsiL
  simp only [mul_zero, xcoth_zero, one_mul]
  exact integral_rpow_annulus_pos α L hα hL

/-- **`eq:Psi-L`**: `Ψ_L(d) = M_L + |d|^{−α} (I_α(L|d|) − I_α(|d|/L))` for `d ≠ 0`
(substitution `s = w|d|`). -/
@[blueprint "prop:kernel-decomposition-c"
  (statement := /-- For $0<\alpha$, $L\ge1$ and $d\ne0$,
    $\Psi_L(d)=\int_{1/L}^Lwd\coth(wd)\,w^{\alpha-1}\dd w
    =M_L+|d|^{-\alpha}\bigl[I_\alpha(L|d|)-I_\alpha(|d|/L)\bigr]$ \eqref{eq:Psi-L}
    (substitute $s=w|d|$). -/)]
theorem PsiL_eq (α L d : ℝ) (hα : 0 < α) (hL : 1 ≤ L) (hd : d ≠ 0) :
    PsiL α L d = MLconst α L + |d| ^ (-α) * (Ialpha α (L * |d|) - Ialpha α (|d| / L)) := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 < 1 / L := by positivity
  have h1L : 1 / L ≤ L := by
    rw [div_le_iff₀ hL0]; nlinarith
  have hc : 0 < |d| := abs_pos.mpr hd
  unfold PsiL
  /-- Step 1: on `[1/L, L]`,
  `(wd) coth(wd) w^{α−1} = w^{α−1} + |d|^{1−α} (s coth s − 1) s^{α−1}` with `s = |d| w`. -/
  have hpt : ∀ w ∈ uIcc (1 / L) L, xcoth (w * d) * w ^ (α - 1) =
      w ^ (α - 1) + |d| ^ (1 - α) * ((xcoth (|d| * w) - 1) * (|d| * w) ^ (α - 1)) := by
    intro w hw
    rw [uIcc_of_le h1L] at hw
    have hw0 : 0 < w := lt_of_lt_of_le h1 hw.1
    rw [Real.mul_rpow hc.le hw0.le, ← xcoth_abs (w * d), abs_mul, abs_of_pos hw0, mul_comm w |d|]
    have hP : |d| ^ (1 - α) * |d| ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hc, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    linear_combination (-(xcoth (|d| * w) - 1) * w ^ (α - 1)) * hP
  rw [intervalIntegral.integral_congr hpt]
  /-- Step 2: the first part is `M_L`. -/
  have hf : IntervalIntegrable (fun w : ℝ => (xcoth (|d| * w) - 1) * (|d| * w) ^ (α - 1))
      volume (1 / L) L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1L]
    refine ((continuous_xcoth.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn.mul
      ((continuous_const.mul continuous_id).continuousOn.rpow_const fun w hw => Or.inl ?_)
    exact (mul_pos hc (lt_of_lt_of_le h1 hw.1)).ne'
  rw [intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    (hf.const_mul _), intervalIntegral.integral_const_mul, integral_rpow_annulus_pos α L hα hL0]
  congr 1
  /-- Step 3: the substitution `s = |d| w`. -/
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ => (xcoth s - 1) * s ^ (α - 1)) hc.ne' (a := 1 / L) (b := L)
  rw [hsub, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_ifun α (|d| * L) hα (by positivity))
    (intervalIntegrable_ifun α (|d| * (1 / L)) hα (by positivity))]
  unfold Ialpha
  rw [mul_comm |d| L, mul_one_div, Real.rpow_neg hc.le, show (1 - α) = 1 + -α by ring,
    Real.rpow_add hc, Real.rpow_one, Real.rpow_neg hc.le]
  have hB : (|d| ^ α)⁻¹ ≠ 0 := (inv_pos.mpr (Real.rpow_pos_of_pos hc α)).ne'
  field_simp

/-! ### Algebraic preliminaries -/

/-- `L^{−2α} < 1` for `L > 1`, `α > 0`. -/
theorem rpow_neg_two_mul_lt_one (α L : ℝ) (hα : 0 < α) (hL : 1 < L) : L ^ (-(2 * α)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)

/-- `0 < 1 − L^{−2α}` for `L > 1`, `α > 0`. -/
theorem one_sub_rpow_pos (α L : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 < 1 - L ^ (-(2 * α)) := by
  linarith [rpow_neg_two_mul_lt_one α L hα hL]

/-- `L M_L = L^{1+α} (1 − L^{−2α}) / α`. -/
theorem L_mul_MLconst_eq (α L : ℝ) (hα : 0 < α) (hL : 0 < L) :
    L * MLconst α L = L ^ (1 + α) * (1 - L ^ (-(2 * α))) / α := by
  unfold MLconst
  have e1 : L ^ (-α) = L ^ α * L ^ (-(2 * α)) := by rw [← Real.rpow_add hL]; ring_nf
  have e2 : L ^ (1 + α) = L * L ^ α := by rw [Real.rpow_add hL, Real.rpow_one]
  rw [e1, e2]
  field_simp

/-- `L M_L > 0` for `L > 1`, `α > 0`. -/
theorem L_mul_MLconst_pos (α L : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 < L * MLconst α L :=
  mul_pos (by linarith) (MLconst_pos α L hα hL)

/-! ### `eq:kernel-difference` -/

/-- **`eq:kernel-difference`**: for `x ≠ x'`,
`K^{(L)}(x, x') − K^{(∞)}(x, x') = T₁ − T₂ − T₃ + T₄ + T₅`. -/
@[blueprint "thm:kernel-limit-decomposition"
  (statement := /-- For $0<\alpha<1$, $L>1$, $x,x'\in[-1,1]$ with $d=x-x'\ne0$,
    $K^{(L)}(x,x')-K^{(\infty)}(x,x')=T_1-T_2-T_3+T_4+T_5$ \eqref{eq:kernel-difference}:
    insert \eqref{eq:Psi-L} and \eqref{eq:I-alpha} into \eqref{eq:kernel-decomposition} and
    use $LM_L=L^{1+\alpha}(1-L^{-2\alpha})/\alpha$. -/)]
theorem KL_sub_kernelInf_eq (α L x x' : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 1 < L)
    (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) (hne : x ≠ x') :
    KL α L x x' - kernelInf α x x' =
      kernelT1 α L - kernelT2 α L (x - x') - kernelT3 α L (x - x') + kernelT4 α L (x - x') +
        kernelT5 α L x x' := by
  have hd0 : x - x' ≠ 0 := sub_ne_zero.mpr hne
  have hc : 0 < |x - x'| := abs_pos.mpr hd0
  have hL0 : 0 < L := by linarith
  rw [KL_eq α L x x' hα hL hx hx', PsiL_eq α L (x - x') hα hL.le hd0,
    Ialpha_eq α (L * |x - x'|) hα hα1 (by positivity)]
  unfold kernelT1 kernelT2 kernelT3 kernelT4 kernelT5 kernelInf cAlpha MLconst
  /-- Step 1: the powers of `L` and `|d|` in terms of `A = L^α` and `B = |d|^α`. -/
  have e1 : L ^ (-α) = (L ^ α)⁻¹ := Real.rpow_neg hL0.le α
  have e2 : L ^ (-(2 * α)) = ((L ^ α)⁻¹) ^ 2 := by
    rw [show -(2 * α) = (-α) * 2 by ring, Real.rpow_mul hL0.le, e1, Real.rpow_two]
  have e3 : |x - x'| ^ (-α) = (|x - x'| ^ α)⁻¹ := Real.rpow_neg hc.le α
  have e4 : (L * |x - x'|) ^ (1 + α) = L * L ^ α * (|x - x'| * |x - x'| ^ α) := by
    rw [Real.mul_rpow hL0.le hc.le, Real.rpow_add hL0, Real.rpow_add hc, Real.rpow_one,
      Real.rpow_one]
  have e5 : (L * |x - x'|) ^ α = L ^ α * |x - x'| ^ α := Real.mul_rpow hL0.le hc.le
  rw [e2, e3, e4, e5, e1]
  have hA1 : 1 < L ^ α := Real.one_lt_rpow hL hα
  have hB0 : 0 < |x - x'| ^ α := Real.rpow_pos_of_pos hc α
  generalize L ^ α = A at hA1 ⊢
  generalize |x - x'| ^ α = B at hB0 ⊢
  /-- Step 2: clear denominators. -/
  have hA0 : A ≠ 0 := by positivity
  have hAi : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
  have hAi0 : 0 < A⁻¹ := by positivity
  have h1 : A - A⁻¹ ≠ 0 := by linarith
  have h2 : 1 - A⁻¹ ^ 2 ≠ 0 := by nlinarith
  have h3 : (1 + α) ≠ 0 := by positivity
  have h4 : A ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : -1 + A ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **The diagonal**: `K^{(L)}(x, x) = 1 − 1/L + T₅` (`thm:kernel-limit`). -/
@[blueprint "thm:kernel-limit-diagonal"
  (statement := /-- For $0<\alpha$, $L>1$ and $x\in[-1,1]$, $K^{(L)}(x,x)=1-\frac1L+T_5$
    (Theorem~\ref{thm:kernel-limit}; $\Psi_L(0)=M_L$). -/)]
theorem KL_diag (α L x : ℝ) (hα : 0 < α) (hL : 1 < L) (hx : |x| ≤ 1) :
    KL α L x x = 1 - 1 / L + kernelT5 α L x x := by
  have hL0 : 0 < L := by linarith
  have hM := MLconst_pos α L hα hL
  rw [KL_eq α L x x hα hL hx hx, sub_self, PsiL_zero α L hα hL0]
  unfold kernelT5
  field_simp

/-! ### Bounds on the five terms -/

/-- `T₁ ≥ 0`. -/
theorem kernelT1_nonneg (α L : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 ≤ kernelT1 α L :=
  div_nonneg (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg (by linarith) (one_sub_rpow_pos α L hα hL).le)

/-- `T₂ ≥ 0`. -/
theorem kernelT2_nonneg (α L d : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 ≤ kernelT2 α L d :=
  mul_nonneg (div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg (by linarith) (one_sub_rpow_pos α L hα hL).le)) (abs_nonneg d)

/-- `T₃ ≥ 0`. -/
theorem kernelT3_nonneg (α L d : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 ≤ kernelT3 α L d :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg d) _)
    (Jalpha_nonneg α _ (mul_nonneg (by linarith) (abs_nonneg d)))) (L_mul_MLconst_pos α L hα hL).le

/-- `T₄ ≥ 0`. -/
theorem kernelT4_nonneg (α L d : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 ≤ kernelT4 α L d :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg d) _)
    (Ialpha_nonneg α _ (div_nonneg (abs_nonneg d) (by linarith)))) (L_mul_MLconst_pos α L hα hL).le

/-- `T₅ ≥ 0`. -/
theorem kernelT5_nonneg (α L x x' : ℝ) (hα : 0 < α) (hL : 1 < L) : 0 ≤ kernelT5 α L x x' :=
  div_nonneg (calEL_nonneg α L x x' (by linarith))
    (by have := L_mul_MLconst_pos α L hα hL; linarith)

/-- **`thm:kernel-limit`, `T₃`**: `T₃ ≤ 1 / (L (1 − L^{−2α}))` (from `J_α(S) ≤ S^α/α`). -/
@[blueprint "thm:kernel-limit-T3"
  (statement := /-- For $0<\alpha$ and $L>1$,
    $0\le T_3\le\frac1{L(1-L^{-2\alpha})}$ (from $J_\alpha(S)\le S^\alpha/\alpha$). -/)]
theorem kernelT3_le (α L d : ℝ) (hα : 0 < α) (hL : 1 < L) :
    kernelT3 α L d ≤ 1 / (L * (1 - L ^ (-(2 * α)))) := by
  have hL0 : 0 < L := by linarith
  have hLM := L_mul_MLconst_pos α L hα hL
  have hu := one_sub_rpow_pos α L hα hL
  /-- Step 1: `|d|^{−α} J_α(L|d|) ≤ |d|^{−α} (L|d|)^α / α = L^α / α`. -/
  have hnum : |d| ^ (-α) * Jalpha α (L * |d|) ≤ L ^ α / α := by
    by_cases hd : d = 0
    · subst hd
      simp only [abs_zero, Real.zero_rpow (neg_ne_zero.mpr hα.ne'), zero_mul]
      positivity
    · have hc : 0 < |d| := abs_pos.mpr hd
      calc |d| ^ (-α) * Jalpha α (L * |d|)
          ≤ |d| ^ (-α) * ((L * |d|) ^ α / α) :=
            mul_le_mul_of_nonneg_left (Jalpha_le_rpow α _ hα (by positivity))
              (Real.rpow_nonneg hc.le _)
        _ = L ^ α / α := by
            rw [Real.mul_rpow hL0.le hc.le, Real.rpow_neg hc.le]
            have hB : |d| ^ α ≠ 0 := (Real.rpow_pos_of_pos hc α).ne'
            field_simp
  /-- Step 2: `1 / (L (1 − L^{−2α})) = (L^α / α) / (L M_L)`. -/
  have hR : 1 / (L * (1 - L ^ (-(2 * α)))) = (L ^ α / α) / (L * MLconst α L) := by
    rw [L_mul_MLconst_eq α L hα hL0, Real.rpow_add hL0, Real.rpow_one]
    have hA : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL0 α).ne'
    field_simp
  unfold kernelT3
  rw [hR]
  exact div_le_div_of_nonneg_right hnum hLM.le

/-- **`thm:kernel-limit`, `T₃` (second bound)**:
`T₃ ≤ α D_α |d|^{−α} / (L^{1+α} (1 − L^{−2α}))` (from `J_α ≤ D_α`). -/
@[blueprint "thm:kernel-limit-T3-D"
  (statement := /-- For $0<\alpha$ and $L>1$,
    $T_3\le\frac{\alpha D_\alpha|d|^{-\alpha}}{L^{1+\alpha}(1-L^{-2\alpha})}$ (from
    $J_\alpha\le D_\alpha$). -/)]
theorem kernelT3_le_Dalpha (α L d : ℝ) (hα : 0 < α) (hL : 1 < L) :
    kernelT3 α L d ≤ α * Dalpha α * |d| ^ (-α) / (L ^ (1 + α) * (1 - L ^ (-(2 * α)))) := by
  have hL0 : 0 < L := by linarith
  have hu := one_sub_rpow_pos α L hα hL
  unfold kernelT3
  rw [L_mul_MLconst_eq α L hα hL0, div_div_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hJ := Jalpha_le_Dalpha α (L * |d|) hα (by positivity)
  have hB := Real.rpow_nonneg (abs_nonneg d) (-α)
  nlinarith [mul_le_mul_of_nonneg_left hJ hB]

/-- **`thm:kernel-limit`, `T₄`**: `T₄ ≤ 4 α L^{−3−2α} / (3 (2 + α) (1 − L^{−2α}))` for
`|d| ≤ 2` (from `I_α(S) ≤ S^{2+α}/(3(2+α))`). The exponent `−3 − 2α` is one better than the
paper's `−2 − 2α`. -/
@[blueprint "thm:kernel-limit-T4"
  (statement := /-- For $0<\alpha$, $L>1$ and $|d|\le2$,
    $0\le T_4\le\frac{4\alpha L^{-3-2\alpha}}{3(2+\alpha)(1-L^{-2\alpha})}$ (from
    $I_\alpha(S)\le\frac{S^{2+\alpha}}{3(2+\alpha)}$); this is sharper than the bound
    $\frac{4\alpha L^{-2-2\alpha}}{3(2+\alpha)(1-L^{-2\alpha})}$ stated in
    Theorem~\ref{thm:kernel-limit}. -/)]
theorem kernelT4_le (α L d : ℝ) (hα : 0 < α) (hL : 1 < L) (hd : |d| ≤ 2) :
    kernelT4 α L d ≤ 4 * α * L ^ (-(3 + 2 * α)) / (3 * (2 + α) * (1 - L ^ (-(2 * α)))) := by
  have hL0 : 0 < L := by linarith
  have hu := one_sub_rpow_pos α L hα hL
  /-- Step 1: `|d|^{−α} I_α(|d|/L) ≤ |d|² L^{−2−α} / (3(2+α)) ≤ 4 L^{−2−α} / (3(2+α))`. -/
  have hnum : |d| ^ (-α) * Ialpha α (|d| / L) ≤ 4 * L ^ (-(2 + α)) / (3 * (2 + α)) := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [abs_zero, Real.zero_rpow (neg_ne_zero.mpr hα.ne'), zero_mul]
      positivity
    · have hc : 0 < |d| := abs_pos.mpr hd0
      calc |d| ^ (-α) * Ialpha α (|d| / L)
          ≤ |d| ^ (-α) * ((|d| / L) ^ (2 + α) / (3 * (2 + α))) :=
            mul_le_mul_of_nonneg_left (Ialpha_le α _ hα (by positivity))
              (Real.rpow_nonneg hc.le _)
        _ = |d| ^ 2 * L ^ (-(2 + α)) / (3 * (2 + α)) := by
            rw [Real.div_rpow hc.le hL0.le, Real.rpow_neg hL0.le, Real.rpow_neg hc.le,
              Real.rpow_add hc, Real.rpow_two]
            have hB : |d| ^ α ≠ 0 := (Real.rpow_pos_of_pos hc α).ne'
            have hC : L ^ (2 + α) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
            field_simp
        _ ≤ 4 * L ^ (-(2 + α)) / (3 * (2 + α)) := by
            have h4 : |d| ^ 2 ≤ 4 := by nlinarith [abs_nonneg d]
            have := Real.rpow_nonneg hL0.le (-(2 + α))
            gcongr
  /-- Step 2: divide by `L M_L = L^{1+α}(1 − L^{−2α})/α`. -/
  unfold kernelT4
  rw [L_mul_MLconst_eq α L hα hL0, div_div_eq_mul_div]
  calc |d| ^ (-α) * Ialpha α (|d| / L) * α / (L ^ (1 + α) * (1 - L ^ (-(2 * α))))
      ≤ 4 * L ^ (-(2 + α)) / (3 * (2 + α)) * α / (L ^ (1 + α) * (1 - L ^ (-(2 * α)))) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hα.le) (by positivity)
    _ = 4 * α * L ^ (-(3 + 2 * α)) / (3 * (2 + α) * (1 - L ^ (-(2 * α)))) := by
        have e : L ^ (-(3 + 2 * α)) = L ^ (-(2 + α)) / L ^ (1 + α) := by
          rw [← Real.rpow_sub hL0]; ring_nf
        rw [e]
        have hC : L ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
        field_simp

/-- **`thm:kernel-limit`, `T₅`**:
`T₅ ≤ 2^{1−α} α L^{−2} / (1 − L^{−2α}) + 2 e^{−L} / L` for `L ≥ 2`, `|x|, |x'| ≤ 1`. -/
@[blueprint "thm:kernel-limit-T5"
  (statement := /-- For $0<\alpha<1$, $L\ge2$ and $x,x'\in[-1,1]$,
    $0\le T_5\le\frac{2^{1-\alpha}\alpha L^{-2}}{1-L^{-2\alpha}}+\frac{2e^{-L}}L$
    (from \eqref{eq:kernel-decomposition}). -/)]
theorem kernelT5_le (α L x x' : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 2 ≤ L) (hx : |x| ≤ 1)
    (hx' : |x'| ≤ 1) :
    kernelT5 α L x x' ≤
      2 ^ (1 - α) * α * L ^ (-(2 : ℝ)) / (1 - L ^ (-(2 * α))) + 2 * Real.exp (-L) / L := by
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hM := MLconst_pos α L hα hL1
  have hu := one_sub_rpow_pos α L hα hL1
  unfold kernelT5
  calc calEL α L x x' / (4 * L * MLconst α L)
      ≤ (4 * (L / 2) ^ (α - 1) + 8 * Real.exp (-L) * MLconst α L) / (4 * L * MLconst α L) :=
        div_le_div_of_nonneg_right (calEL_le α L x x' hα hα1 hL hx hx') (by positivity)
    _ = (L / 2) ^ (α - 1) / (L * MLconst α L) + 2 * Real.exp (-L) / L := by
        field_simp
        ring
    _ = 2 ^ (1 - α) * α * L ^ (-(2 : ℝ)) / (1 - L ^ (-(2 * α))) + 2 * Real.exp (-L) / L := by
        congr 1
        rw [L_mul_MLconst_eq α L hα hL0, Real.div_rpow hL0.le two_pos.le, Real.rpow_sub hL0 α 1,
          Real.rpow_sub two_pos α 1, Real.rpow_sub two_pos 1 α, Real.rpow_add hL0 1 α,
          Real.rpow_neg hL0.le 2, Real.rpow_two]
        simp only [Real.rpow_one]
        have hA : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL0 α).ne'
        have h2 : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
        have hu' : 1 - L ^ (-(2 * α)) ≠ 0 := hu.ne'
        field_simp

/-! ### The uniform bound `eq:eps-L` -/

/-- The sum of the five bounds: pure algebra. -/
theorem abs_sum_terms_le {α Q P T₁ T₂ T₃ T₄ T₅ : ℝ} (hn1 : 0 ≤ T₁) (hn2 : 0 ≤ T₂)
    (hn3 : 0 ≤ T₃) (hn4 : 0 ≤ T₄) (hn5 : 0 ≤ T₅) (h1 : T₁ ≤ Q * P)
    (h2 : T₂ ≤ Q * (2 * α / (1 + α)) * P) (h3 : T₃ ≤ Q * P)
    (h4 : T₄ ≤ Q * (4 * α / (3 * (2 + α))) * P) (h5 : T₅ ≤ Q * (2 ^ (1 - α) * α) * P + P) :
    |T₁ - T₂ - T₃ + T₄ + T₅| ≤
      (Q * (2 + 2 * α / (1 + α) + 4 * α / (3 * (2 + α)) + 2 ^ (1 - α) * α) + 1) * P := by
  have : |T₁ - T₂ - T₃ + T₄ + T₅| ≤ T₁ + T₂ + T₃ + T₄ + T₅ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc |T₁ - T₂ - T₃ + T₄ + T₅| ≤ T₁ + T₂ + T₃ + T₄ + T₅ := this
    _ ≤ Q * P + Q * (2 * α / (1 + α)) * P + Q * P + Q * (4 * α / (3 * (2 + α))) * P +
        (Q * (2 ^ (1 - α) * α) * P + P) := by linarith
    _ = (Q * (2 + 2 * α / (1 + α) + 4 * α / (3 * (2 + α)) + 2 ^ (1 - α) * α) + 1) * P := by
        ring

/-- `2 e^{−L} ≤ 1` for `L ≥ 1`. -/
theorem two_mul_exp_neg_le_one {L : ℝ} (hL : 1 ≤ L) : 2 * Real.exp (-L) ≤ 1 := by
  have h1 : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
  have h2 : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h3 := Real.exp_pos (-L)
  nlinarith

/-- **`thm:kernel-limit`, `eq:eps-L`**: uniform convergence of `K^{(L)}` to `K^{(∞)}`:
`|K^{(L)}(x, x') − K^{(∞)}(x, x')| ≤ C_α L^{−min(1, 2α)}` for `L ≥ 2`, `x, x' ∈ [−1, 1]`. -/
@[blueprint "thm:kernel-limit"
  (statement := /-- Let $K^{(\infty)}(x,x'):=1-c_\alpha|x-x'|$. For $0<\alpha<1$, $L\ge2$ and
    $x,x'\in[-1,1]$, $|K^{(L)}(x,x')-K^{(\infty)}(x,x')|\le C_\alpha L^{-\min(1,2\alpha)}$
    with $C_\alpha=\frac1{1-2^{-2\alpha}}\bigl(2+\frac{2\alpha}{1+\alpha}
    +\frac{4\alpha}{3(2+\alpha)}+2^{1-\alpha}\alpha\bigr)+1$ \eqref{eq:eps-L}: the sum of
    the bounds on $T_1,\dots,T_5$ with $1-L^{-2\alpha}\ge1-2^{-2\alpha}$, $|d|\le2$ and
    $2e^{-L}\le1$; on the diagonal $K^{(L)}(x,x)-1=-\frac1L+T_5$. -/)]
theorem abs_KL_sub_kernelInf_le (α L x x' : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 2 ≤ L)
    (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    |KL α L x x' - kernelInf α x x'| ≤ Calpha α * L ^ (-min 1 (2 * α)) := by
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hL1' : 1 ≤ L := by linarith
  have hd2 : |x - x'| ≤ 2 := by
    calc |x - x'| ≤ |x| + |x'| := abs_sub _ _
      _ ≤ 2 := by linarith
  /-- Step 1: `1/(1 − L^{−2α}) ≤ Q := 1/(1 − 2^{−2α})`, `Q ≥ 1`. -/
  have hu := one_sub_rpow_pos α L hα hL1
  have hv := one_sub_rpow_pos α 2 hα one_lt_two
  have hv1 : 1 - (2 : ℝ) ^ (-(2 * α)) ≤ 1 := by
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 * α))]
  have hq : 1 / (1 - L ^ (-(2 * α))) ≤ 1 / (1 - 2 ^ (-(2 * α))) := by
    apply one_div_le_one_div_of_le hv
    linarith [Real.rpow_le_rpow_of_nonpos two_pos hL (by linarith : -(2 * α) ≤ 0)]
  have hQ1 : 1 ≤ 1 / (1 - (2 : ℝ) ^ (-(2 * α))) := one_le_one_div hv hv1
  have hQ0 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(2 * α))) := by linarith
  have hq0 : 0 ≤ 1 / (1 - L ^ (-(2 * α))) := by positivity
  /-- Step 2: `L^{−k} ≤ P := L^{−min(1, 2α)}` for `k ≥ min(1, 2α)`. -/
  have hpow : ∀ k : ℝ, min 1 (2 * α) ≤ k → L ^ (-k) ≤ L ^ (-min 1 (2 * α)) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
  have hm1 : min 1 (2 * α) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (2 * α) ≤ 2 * α := min_le_right _ _
  have hP0 : 0 ≤ L ^ (-min 1 (2 * α)) := Real.rpow_nonneg hL0.le _
  have hinvL : L⁻¹ ≤ L ^ (-min 1 (2 * α)) := by
    rw [← Real.rpow_neg_one]; exact hpow 1 hm1
  have hinvL1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1'
  have hinvL0 : 0 ≤ L⁻¹ := by positivity
  have hu0 : 0 ≤ L ^ (-(2 * α)) := Real.rpow_nonneg hL0.le _
  /-- Step 3: the five bounds in the form `Tᵢ ≤ cᵢ Q P`. -/
  have hT1 : kernelT1 α L ≤ 1 / (1 - 2 ^ (-(2 * α))) * L ^ (-min 1 (2 * α)) := by
    unfold kernelT1
    calc L ^ (-(2 * α)) / (L * (1 - L ^ (-(2 * α))))
        = L ^ (-(2 * α)) * L⁻¹ * (1 / (1 - L ^ (-(2 * α)))) := by field_simp
      _ ≤ L ^ (-min 1 (2 * α)) * 1 * (1 / (1 - 2 ^ (-(2 * α)))) := by gcongr
      _ = 1 / (1 - 2 ^ (-(2 * α))) * L ^ (-min 1 (2 * α)) := by ring
  have hT2 : kernelT2 α L (x - x') ≤
      1 / (1 - 2 ^ (-(2 * α))) * (2 * α / (1 + α)) * L ^ (-min 1 (2 * α)) := by
    unfold kernelT2
    calc α * L ^ (-(2 * α)) / ((1 + α) * (1 - L ^ (-(2 * α)))) * |x - x'|
        = (α / (1 + α)) * (L ^ (-(2 * α)) * (1 / (1 - L ^ (-(2 * α)))) * |x - x'|) := by
          field_simp
      _ ≤ (α / (1 + α)) * (L ^ (-min 1 (2 * α)) * (1 / (1 - 2 ^ (-(2 * α)))) * 2) := by
          gcongr
      _ = 1 / (1 - 2 ^ (-(2 * α))) * (2 * α / (1 + α)) * L ^ (-min 1 (2 * α)) := by ring
  have hT3 : kernelT3 α L (x - x') ≤ 1 / (1 - 2 ^ (-(2 * α))) * L ^ (-min 1 (2 * α)) := by
    calc kernelT3 α L (x - x') ≤ 1 / (L * (1 - L ^ (-(2 * α)))) := kernelT3_le α L _ hα hL1
      _ = L⁻¹ * (1 / (1 - L ^ (-(2 * α)))) := by field_simp
      _ ≤ L ^ (-min 1 (2 * α)) * (1 / (1 - 2 ^ (-(2 * α)))) := by gcongr
      _ = 1 / (1 - 2 ^ (-(2 * α))) * L ^ (-min 1 (2 * α)) := by ring
  have hT4 : kernelT4 α L (x - x') ≤
      1 / (1 - 2 ^ (-(2 * α))) * (4 * α / (3 * (2 + α))) * L ^ (-min 1 (2 * α)) := by
    calc kernelT4 α L (x - x')
        ≤ 4 * α * L ^ (-(3 + 2 * α)) / (3 * (2 + α) * (1 - L ^ (-(2 * α)))) :=
          kernelT4_le α L _ hα hL1 hd2
      _ = (4 * α / (3 * (2 + α))) * (L ^ (-(3 + 2 * α)) * (1 / (1 - L ^ (-(2 * α))))) := by
          field_simp
      _ ≤ (4 * α / (3 * (2 + α))) * (L ^ (-min 1 (2 * α)) * (1 / (1 - 2 ^ (-(2 * α))))) := by
          gcongr
          linarith
      _ = 1 / (1 - 2 ^ (-(2 * α))) * (4 * α / (3 * (2 + α))) * L ^ (-min 1 (2 * α)) := by ring
  have hT5 : kernelT5 α L x x' ≤
      1 / (1 - 2 ^ (-(2 * α))) * (2 ^ (1 - α) * α) * L ^ (-min 1 (2 * α)) +
        L ^ (-min 1 (2 * α)) := by
    have h2e : 2 * Real.exp (-L) / L ≤ L ^ (-min 1 (2 * α)) := by
      calc 2 * Real.exp (-L) / L = 2 * Real.exp (-L) * L⁻¹ := div_eq_mul_inv _ _
        _ ≤ 1 * L ^ (-min 1 (2 * α)) := by
            gcongr
            exact two_mul_exp_neg_le_one hL1'
        _ = L ^ (-min 1 (2 * α)) := one_mul _
    calc kernelT5 α L x x'
        ≤ 2 ^ (1 - α) * α * L ^ (-(2 : ℝ)) / (1 - L ^ (-(2 * α))) + 2 * Real.exp (-L) / L :=
          kernelT5_le α L x x' hα hα1 hL hx hx'
      _ = (2 ^ (1 - α) * α) * (L ^ (-(2 : ℝ)) * (1 / (1 - L ^ (-(2 * α))))) +
          2 * Real.exp (-L) / L := by field_simp
      _ ≤ (2 ^ (1 - α) * α) * (L ^ (-min 1 (2 * α)) * (1 / (1 - 2 ^ (-(2 * α))))) +
          L ^ (-min 1 (2 * α)) := by
          gcongr
          linarith
      _ = _ := by ring
  /-- Step 4: sum the bounds (off the diagonal) or use `K^{(L)}(x, x) = 1 − 1/L + T₅`. -/
  by_cases hne : x = x'
  · subst hne
    rw [KL_diag α L x hα hL1 hx, kernelInf, sub_self, abs_zero, mul_zero, sub_zero]
    have hn5 := kernelT5_nonneg α L x x hα hL1
    have ha : 0 ≤ 2 * α / (1 + α) := by positivity
    have hb : 0 ≤ 4 * α / (3 * (2 + α)) := by positivity
    have hc : 0 ≤ (2 : ℝ) ^ (1 - α) * α := by positivity
    calc |1 - 1 / L + kernelT5 α L x x - 1| = |kernelT5 α L x x - L⁻¹| := by
          rw [one_div]; ring_nf
      _ ≤ kernelT5 α L x x + L⁻¹ := by
          rw [abs_le]; constructor <;> linarith [abs_nonneg (kernelT5 α L x x - L⁻¹)]
      _ ≤ (1 / (1 - 2 ^ (-(2 * α))) * (2 ^ (1 - α) * α) * L ^ (-min 1 (2 * α)) +
            L ^ (-min 1 (2 * α))) + L ^ (-min 1 (2 * α)) := add_le_add hT5 hinvL
      _ ≤ Calpha α * L ^ (-min 1 (2 * α)) := by
          unfold Calpha
          have : L ^ (-min 1 (2 * α)) ≤
              1 / (1 - 2 ^ (-(2 * α))) * (2 + 2 * α / (1 + α) + 4 * α / (3 * (2 + α))) *
                L ^ (-min 1 (2 * α)) :=
            le_mul_of_one_le_left hP0 (by nlinarith)
          nlinarith [mul_nonneg (mul_nonneg hQ0 hc) hP0]
  · rw [KL_sub_kernelInf_eq α L x x' hα hα1 hL1 hx hx' hne]
    unfold Calpha
    exact abs_sum_terms_le (kernelT1_nonneg α L hα hL1) (kernelT2_nonneg α L _ hα hL1)
      (kernelT3_nonneg α L _ hα hL1) (kernelT4_nonneg α L _ hα hL1)
      (kernelT5_nonneg α L x x' hα hL1) hT1 hT2 hT3 hT4 hT5

/-- **`eq:eps-L`, the supremum**: `sup_{x, x' ∈ [−1, 1]} |K^{(L)} − K^{(∞)}| ≤ C_α L^{−min(1, 2α)}`
(as a bound on the `iSup` over the compact square; the operator-norm bound
`‖K^{(L)} − K^{(∞)}‖_{L²(P_X) → L²(P_X)} ≤ sup |K^{(L)} − K^{(∞)}|` is in
`LeanTends2Ridgelet.HeavyTail.Resolvent`). -/
@[blueprint "thm:kernel-limit-sup"
  (statement := /-- For $0<\alpha<1$ and $L\ge2$,
    $\sup_{x,x'\in[-1,1]}|K^{(L)}(x,x')-K^{(\infty)}(x,x')|\le C_\alpha L^{-\min(1,2\alpha)}$
    \eqref{eq:eps-L}. -/)]
theorem iSup_abs_KL_sub_kernelInf_le (α L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 2 ≤ L) :
    ⨆ p : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1, |KL α L p.1 p.2 - kernelInf α p.1 p.2| ≤
      Calpha α * L ^ (-min 1 (2 * α)) := by
  haveI : Nonempty (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) :=
    ⟨(⟨0, by norm_num⟩, ⟨0, by norm_num⟩)⟩
  refine ciSup_le fun p => ?_
  exact abs_KL_sub_kernelInf_le α L p.1 p.2 hα hα1 hL (abs_le.mpr p.1.2) (abs_le.mpr p.2.2)

end LeanTends2Ridgelet
