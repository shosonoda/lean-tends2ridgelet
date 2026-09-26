import Mathlib
import Architect
import LeanTends2Ridgelet.HeavyTail.BiasIntegral
import LeanTends2Ridgelet.Setting.Operators

/-!
# The spectrum of the limit kernel `K^{(∞)}(x, x') = 1 − c_α |x − x'|` (Section 12)

`thm:limit-spectrum`, `cor:two-sided` and `thm:finite-L-window` (a), (b) of the paper, for the
integral operator `K^{(∞)} g(x) = ∫ K^{(∞)}(x, x') g(x') P_X(dx')`, `P_X = ½ dx` on `[−1, 1]`,
taken here as an operator on functions `ℝ → ℝ` (`Kinf`; the `L²(P_X)` version is the kernel
operator `kernelOp signFeature PX (uniformThreshold α)` of `Setting/Operators`).

* The explicit eigenpairs (`thm:limit-spectrum` (iii)): with `T g(x) = ∫_{−1}^1 |x − t| g(t) dt`
  (`Tabs`), `T[sin κ·](x) = −(2/κ²) sin κx + (2 cos κ/κ) x` and
  `T[cos κ·](x) = −(2/κ²) cos κx + 2 sin κ/κ + 2 cos κ/κ²` (`Tabs_sin`, `Tabs_cos`, by the
  fundamental theorem of calculus with explicit antiderivatives), hence
  `K^{(∞)} sin κ· = (c_α/κ²) sin κ·` when `cos κ = 0` (`Kinf_sin`) and
  `K^{(∞)} cos κ· = (c_α/κ²) cos κ·` when `κ tan κ = α` (`Kinf_cos`).
* The even roots: `κ tan κ = α` has exactly one root `κ^e_j` in each `(jπ, jπ + π/2)`
  (`existsUnique_evenRoot`, `kappaEven`), with `κ^e_j < jπ + α/(jπ)` for `j ≥ 1`
  (`kappaEven_lt`), `(κ^e_0)² ≤ α` (`kappaEven_zero_sq_le`) and `(κ^e_0)² > c_α`
  (`cAlpha_lt_kappaEven_zero_sq`, which gives `μ_0 < 1`).
* The ordered sequence `κ_(2j) = κ^e_j`, `κ_(2j+1) = (j + ½)π` (`kappa`), strictly increasing
  (`kappa_lt_succ`), with `kπ/2 ≤ κ_(k) ≤ (k+1)π/2` (`thm:limit-spectrum` (iv)), and
  `μ_k = c_α/κ_(k)²` (`mu`), strictly decreasing.
* `cor:two-sided`: `4c_α/(π²(k+1)²) ≤ μ_k ≤ 4c_α/(π²k²)` for `k ≥ 1`, `1/(1+α) ≤ μ_0 < 1`.
* (ii) and the exhaustion in (iii): a continuous eigenfunction `g` with eigenvalue `μ > 0` is
  `C²` on `(−1, 1)` with `μ g'' = −c_α g` (`limit_spectrum_ii`), because `x ↦ T g(x)` has the
  derivatives `∫_{−1}^x g − ∫_x^1 g` and `2 g(x)`; the boundary values
  `g'(±1) = ∓(α/2)(g(1) + g(−1))` then force `g = A sin κx + B cos κx` with `A cos κ = 0` and
  `B (κ sin κ − α cos κ) = 0` (`ode_solution_eq`, by the energy `h'² + κ² h²` of the difference
  `h` with the trigonometric solution having the same Cauchy data at `0`), so every eigenpair
  is one of the explicit ones (`limit_spectrum_iii_exhaustion`).
* (i) `K^{(∞)}` is injective on continuous functions (`Kinf_eq_zero_imp`, by the same
  differentiation) and positive semidefinite (`integral_kernelInf_mul_nonneg`, by the sign-network
  representation `rem:sign-network` and Fubini); compactness (Hilbert–Schmidt) is the business
  of the `L²` operator and not stated here.
* `thm:finite-L-window` (a): the min-max values
  `μ_k(A) = sup_{dim V = k+1} inf_{g ∈ V, ‖g‖=1} ⟪Ag, g⟫` (`minmaxEigen`) satisfy Weyl's
  inequality `|μ_k(A) − μ_k(B)| ≤ ‖A − B‖` (`abs_minmaxEigen_sub_le`);
  their identification with the eigenvalues `μ_k` of `K^{(∞)}` (the spectral theorem for compact
  self-adjoint operators) is not available in Mathlib and is left as `sorry`. (b) is the
  arithmetic consequence of (a) and `cor:two-sided` (`finite_L_window_b`).
* (v) `∑ μ_k = 1` needs the Hadamard factorization of `κ sin κ − α cos κ` and is left as `sorry`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory Real Set Filter Topology intervalIntegral
open scoped ENNReal

/-! ### The limit kernel operator on functions -/

/-- `Kinf α g x = ∫ K^{(∞)}(x, x') g(x') P_X(dx')`. -/
theorem Kinf_eq_integral_PX (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    Kinf α g x = ∫ x', kernelInf α x x' * g x' ∂PX := by
  unfold Kinf PX
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    MeasureTheory.integral_div]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- `K^{(∞)} g = ½ ∫ g − (c_α/2) T g` for `g` integrable on `[−1, 1]`. -/
theorem Kinf_eq (α : ℝ) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1) 1) (x : ℝ) :
    Kinf α g x = (∫ t in (-1 : ℝ)..1, g t) / 2 - cAlpha α / 2 * Tabs g x := by
  unfold Kinf Tabs
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h1 : IntervalIntegrable (fun t => |x - t| * g t) volume (-1) 1 :=
    hg.continuousOn_mul (by fun_prop)
  have h : ∀ t, kernelInf α x t * g t / 2 = g t / 2 - cAlpha α / 2 * (|x - t| * g t) := by
    intro t; unfold kernelInf; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (hg.div_const 2) (h1.const_mul _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul]

/-! ### Explicit antiderivatives and the action of `T` on `sin κx`, `cos κx` -/

/-- `d/dt [−(x − t) cos(κt)/κ − sin(κt)/κ²] = (x − t) sin(κt)`. -/
theorem hasDerivAt_sinAntideriv (κ x t : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (fun t => -((x - t) * Real.cos (κ * t)) / κ - Real.sin (κ * t) / κ ^ 2)
      ((x - t) * Real.sin (κ * t)) t := by
  have h1 : HasDerivAt (fun t => κ * t) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have hc : HasDerivAt (fun t => Real.cos (κ * t)) (-Real.sin (κ * t) * κ) t := h1.cos
  have hs : HasDerivAt (fun t => Real.sin (κ * t)) (Real.cos (κ * t) * κ) t := h1.sin
  have hx : HasDerivAt (fun t => x - t) (-1) t := (hasDerivAt_id t).const_sub x
  have := ((hx.mul hc).neg.div_const κ).sub (hs.div_const (κ ^ 2))
  exact this.congr_deriv (by field_simp; ring)

/-- `d/dt [(x − t) sin(κt)/κ − cos(κt)/κ²] = (x − t) cos(κt)`. -/
theorem hasDerivAt_cosAntideriv (κ x t : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (fun t => (x - t) * Real.sin (κ * t) / κ - Real.cos (κ * t) / κ ^ 2)
      ((x - t) * Real.cos (κ * t)) t := by
  have h1 : HasDerivAt (fun t => κ * t) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have hc : HasDerivAt (fun t => Real.cos (κ * t)) (-Real.sin (κ * t) * κ) t := h1.cos
  have hs : HasDerivAt (fun t => Real.sin (κ * t)) (Real.cos (κ * t) * κ) t := h1.sin
  have hx : HasDerivAt (fun t => x - t) (-1) t := (hasDerivAt_id t).const_sub x
  have := ((hx.mul hs).div_const κ).sub (hc.div_const (κ ^ 2))
  exact this.congr_deriv (by field_simp; ring)

/-- `∫_a^b (x − t) sin(κt) dt` in closed form. -/
theorem integral_sub_mul_sin (κ x a b : ℝ) (hκ : κ ≠ 0) :
    ∫ t in a..b, (x - t) * Real.sin (κ * t) =
      (-((x - b) * Real.cos (κ * b)) / κ - Real.sin (κ * b) / κ ^ 2) -
        (-((x - a) * Real.cos (κ * a)) / κ - Real.sin (κ * a) / κ ^ 2) :=
  integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sinAntideriv κ x t hκ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- `∫_a^b (x − t) cos(κt) dt` in closed form. -/
theorem integral_sub_mul_cos (κ x a b : ℝ) (hκ : κ ≠ 0) :
    ∫ t in a..b, (x - t) * Real.cos (κ * t) =
      ((x - b) * Real.sin (κ * b) / κ - Real.cos (κ * b) / κ ^ 2) -
        ((x - a) * Real.sin (κ * a) / κ - Real.cos (κ * a) / κ ^ 2) :=
  integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosAntideriv κ x t hκ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- `∫_a^b sin(κt) dt = (cos κa − cos κb)/κ`. -/
theorem integral_sin_mul_const (κ a b : ℝ) (hκ : κ ≠ 0) :
    ∫ t in a..b, Real.sin (κ * t) = (Real.cos (κ * a) - Real.cos (κ * b)) / κ := by
  have := integral_eq_sub_of_hasDerivAt (f := fun t => -Real.cos (κ * t) / κ)
    (f' := fun t => Real.sin (κ * t)) (a := a) (b := b) (fun t _ => by
      have h1 : HasDerivAt (fun t => κ * t) κ t := by simpa using (hasDerivAt_id t).const_mul κ
      exact (h1.cos.neg.div_const κ).congr_deriv (by field_simp))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [this]; ring

/-- `∫_a^b cos(κt) dt = (sin κb − sin κa)/κ`. -/
theorem integral_cos_mul_const (κ a b : ℝ) (hκ : κ ≠ 0) :
    ∫ t in a..b, Real.cos (κ * t) = (Real.sin (κ * b) - Real.sin (κ * a)) / κ := by
  have := integral_eq_sub_of_hasDerivAt (f := fun t => Real.sin (κ * t) / κ)
    (f' := fun t => Real.cos (κ * t)) (a := a) (b := b) (fun t _ => by
      have h1 : HasDerivAt (fun t => κ * t) κ t := by simpa using (hasDerivAt_id t).const_mul κ
      exact (h1.sin.div_const κ).congr_deriv (by field_simp))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [this]; ring

/-- Splitting `T g(x)` at `t = x`: `T g(x) = ∫_{−1}^x (x − t) g − ∫_x^1 (x − t) g`
for `x ∈ [−1, 1]`. -/
theorem Tabs_eq_split (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1) 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tabs g x = (∫ t in (-1 : ℝ)..x, (x - t) * g t) - ∫ t in x..1, (x - t) * g t := by
  unfold Tabs
  have hsub1 : uIcc (-1 : ℝ) x ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl hx.2
  have hsub2 : uIcc x (1 : ℝ) ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hx.2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hx.1 le_rfl
  have h1 : IntervalIntegrable (fun t => |x - t| * g t) volume (-1) x :=
    (hg.mono_set hsub1).continuousOn_mul (by fun_prop)
  have h2 : IntervalIntegrable (fun t => |x - t| * g t) volume x 1 :=
    (hg.mono_set hsub2).continuousOn_mul (by fun_prop)
  rw [← integral_add_adjacent_intervals h1 h2, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  · apply integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    simp only [abs_of_nonneg (sub_nonneg.2 ht.2)]
  · apply integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    change |x - t| * g t = -((x - t) * g t)
    rw [abs_of_nonpos (by linarith [ht.1])]; ring

/-- `T[sin κ·](x) = −(2/κ²) sin κx + (2 cos κ/κ) x` on `[−1, 1]`. -/
@[blueprint "lem:ht-T-sin"
  (statement := /-- For $\varkappa\ne0$ and $x\in[-1,1]$,
    $T[\sin\varkappa\,\cdot](x)=-\frac2{\varkappa^2}\sin\varkappa x
    +\frac{2\cos\varkappa}\varkappa x$ (proof of Theorem~\ref{thm:limit-spectrum}). -/)]
theorem Tabs_sin (κ : ℝ) (hκ : κ ≠ 0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tabs (fun t => Real.sin (κ * t)) x =
      -2 / κ ^ 2 * Real.sin (κ * x) + 2 * Real.cos κ / κ * x := by
  rw [Tabs_eq_split _ (Continuous.intervalIntegrable (by fun_prop) _ _) hx,
    integral_sub_mul_sin κ x _ _ hκ, integral_sub_mul_sin κ x _ _ hκ]
  simp only [mul_neg, mul_one, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

/-- `T[cos κ·](x) = −(2/κ²) cos κx + 2 sin κ/κ + 2 cos κ/κ²` on `[−1, 1]`. -/
@[blueprint "lem:ht-T-cos"
  (statement := /-- For $\varkappa\ne0$ and $x\in[-1,1]$,
    $T[\cos\varkappa\,\cdot](x)=-\frac2{\varkappa^2}\cos\varkappa x+\frac{2\sin\varkappa}\varkappa
    +\frac{2\cos\varkappa}{\varkappa^2}$ (proof of Theorem~\ref{thm:limit-spectrum}). -/)]
theorem Tabs_cos (κ : ℝ) (hκ : κ ≠ 0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tabs (fun t => Real.cos (κ * t)) x =
      -2 / κ ^ 2 * Real.cos (κ * x) + 2 * Real.sin κ / κ + 2 * Real.cos κ / κ ^ 2 := by
  rw [Tabs_eq_split _ (Continuous.intervalIntegrable (by fun_prop) _ _) hx,
    integral_sub_mul_cos κ x _ _ hκ, integral_sub_mul_cos κ x _ _ hκ]
  simp only [mul_neg, mul_one, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

/-! ### The explicit eigenpairs (`thm:limit-spectrum` (iii), the computation) -/

/-- **Odd eigenpairs.** If `cos κ = 0` (`κ = (j + ½)π`), then
`K^{(∞)} sin κ· = (c_α/κ²) sin κ·` on `[−1, 1]`. -/
@[blueprint "thm:limit-spectrum-iii-odd"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(iii), odd case.) If $\varkappa>0$ and
    $\cos\varkappa=0$, i.e.\ $\varkappa\in\calK^o=\{(j+\frac12)\pi\}$, then
    $K^{(\infty)}[\sin\varkappa\,\cdot](x)=\frac{c_\alpha}{\varkappa^2}\sin\varkappa x$ for
    $x\in[-1,1]$. -/)]
theorem Kinf_sin (α κ : ℝ) (hκ : 0 < κ) (hcos : Real.cos κ = 0) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Kinf α (fun t => Real.sin (κ * t)) x = cAlpha α / κ ^ 2 * Real.sin (κ * x) := by
  rw [Kinf_eq _ _ (Continuous.intervalIntegrable (by fun_prop) _ _), Tabs_sin κ hκ.ne' hx,
    integral_sin_mul_const κ _ _ hκ.ne']
  simp only [mul_neg, mul_one, Real.cos_neg, hcos]
  field_simp
  ring

/-- **Even eigenpairs.** If `κ sin κ = α cos κ` (`κ tan κ = α`), then
`K^{(∞)} cos κ· = (c_α/κ²) cos κ·` on `[−1, 1]`. -/
@[blueprint "thm:limit-spectrum-iii-even"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(iii), even case.) If $\varkappa>0$ and
    $\varkappa\sin\varkappa=\alpha\cos\varkappa$, i.e.\ $\varkappa\tan\varkappa=\alpha$, then
    $K^{(\infty)}[\cos\varkappa\,\cdot](x)=\frac{c_\alpha}{\varkappa^2}\cos\varkappa x$ for
    $x\in[-1,1]$. -/)]
theorem Kinf_cos (α κ : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hroot : κ * Real.sin κ = α * Real.cos κ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Kinf α (fun t => Real.cos (κ * t)) x = cAlpha α / κ ^ 2 * Real.cos (κ * x) := by
  rw [Kinf_eq _ _ (Continuous.intervalIntegrable (by fun_prop) _ _), Tabs_cos κ hκ.ne' hx,
    integral_cos_mul_const κ _ _ hκ.ne']
  simp only [mul_neg, mul_one, Real.sin_neg]
  unfold cAlpha
  have h1 : (1 + α) ≠ 0 := by positivity
  field_simp
  linear_combination 2 * hroot

/-- `κ tan κ = α > 0` is the same as `κ sin κ = α cos κ` (then `cos κ ≠ 0`). -/
theorem mul_sin_eq_of_mul_tan_eq {α κ : ℝ} (hα : 0 < α) (h : κ * Real.tan κ = α) :
    κ * Real.sin κ = α * Real.cos κ := by
  have hc : Real.cos κ ≠ 0 := by
    intro hc
    rw [Real.tan_eq_sin_div_cos, hc, div_zero, mul_zero] at h
    exact hα.ne h
  rw [Real.tan_eq_sin_div_cos] at h
  field_simp at h
  linear_combination h

/-! ### The even roots `κ tan κ = α` -/

/-- `θ ↦ (θ + jπ) tan θ` is strictly increasing on `(0, π/2)`. -/
theorem strictMonoOn_evenRootFun (j : ℕ) :
    StrictMonoOn (fun θ : ℝ => (θ + j * π) * Real.tan θ) (Ioo 0 (π / 2)) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have ht₁ : 0 < Real.tan θ₁ := Real.tan_pos_of_pos_of_lt_pi_div_two h₁.1 h₁.2
  have ht : Real.tan θ₁ < Real.tan θ₂ :=
    Real.strictMonoOn_tan ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
      ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩ hlt
  have hj : (0 : ℝ) ≤ j * π := by positivity
  exact mul_lt_mul'' (by linarith) ht (by linarith [h₁.1]) ht₁.le

/-- `(θ + jπ) tan θ → +∞` as `θ ↑ π/2`. -/
theorem tendsto_evenRootFun (j : ℕ) :
    Tendsto (fun θ : ℝ => (θ + j * π) * Real.tan θ) (𝓝[<] (π / 2)) atTop :=
  Filter.Tendsto.pos_mul_atTop (C := π / 2 + j * π) (by positivity)
    (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.add continuous_const).tendsto _))
    Real.tendsto_tan_pi_div_two

/-- Existence of a root `θ ∈ (0, π/2)` of `(θ + jπ) tan θ = α`. -/
theorem exists_evenRootFun_eq (α : ℝ) (hα : 0 < α) (j : ℕ) :
    ∃ θ ∈ Ioo (0 : ℝ) (π / 2), (θ + j * π) * Real.tan θ = α := by
  obtain ⟨θ₂, hθ₂, hmem⟩ := (((tendsto_evenRootFun j).eventually (eventually_gt_atTop α)).and
    (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2))).exists
  have hcont : ContinuousOn (fun θ : ℝ => (θ + j * π) * Real.tan θ) (Icc 0 θ₂) := by
    refine (continuous_id.add continuous_const).continuousOn.mul
      (Real.continuousOn_tan_Ioo.mono ?_)
    intro θ hθ
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hmem.2]⟩
  have hmem0 : α ∈ Ioo ((0 + j * π) * Real.tan 0) ((θ₂ + j * π) * Real.tan θ₂) :=
    ⟨by simpa using hα, hθ₂⟩
  obtain ⟨θ, hθ, hθα⟩ := intermediate_value_Ioo hmem.1.le hcont hmem0
  exact ⟨θ, ⟨hθ.1, hθ.2.trans hmem.2⟩, hθα⟩

/-- **The even roots** (`thm:limit-spectrum` (iii)): for `α > 0` and `j ≥ 0` there is exactly
one `κ ∈ (jπ, jπ + π/2)` with `κ tan κ = α`. -/
@[blueprint "lem:ht-even-root"
  (statement := /-- For $\alpha>0$ and $j\ge0$ the equation $\varkappa\tan\varkappa=\alpha$ has
    exactly one root $\varkappa^e_j$ in $(j\pi,j\pi+\frac\pi2)$: $\varkappa\tan\varkappa$ is
    continuous and strictly increasing from $0$ to $+\infty$ there
    (proof of Theorem~\ref{thm:limit-spectrum}(iii)). -/)]
theorem existsUnique_evenRoot (α : ℝ) (hα : 0 < α) (j : ℕ) :
    ∃! κ : ℝ, κ ∈ Ioo (j * π) (j * π + π / 2) ∧ κ * Real.tan κ = α := by
  obtain ⟨θ, hθ, hθα⟩ := exists_evenRootFun_eq α hα j
  refine ⟨θ + j * π, ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩, ?_⟩
  · rw [Real.tan_add_nat_mul_pi]; exact hθα
  · rintro κ ⟨hκ, hκα⟩
    have hmem : κ - j * π ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
    have : (κ - j * π + j * π) * Real.tan (κ - j * π) = α := by
      rw [Real.tan_sub_nat_mul_pi, sub_add_cancel]; exact hκα
    have := (strictMonoOn_evenRootFun j).injOn hmem hθ (this.trans hθα.symm)
    linarith

/-- `κ^e_j` (`kappaEven`, the infimum of the root set) is the root of `lem:ht-even-root`:
the root set is a singleton, so its infimum is the root. -/
theorem kappaEven_spec {α : ℝ} (hα : 0 < α) (j : ℕ) :
    kappaEven α j ∈ Ioo (j * π) (j * π + π / 2) ∧
      kappaEven α j * Real.tan (kappaEven α j) = α := by
  obtain ⟨κ, hκ, huniq⟩ := existsUnique_evenRoot α hα j
  have hset : {κ' : ℝ | κ' ∈ Ioo (j * π) (j * π + π / 2) ∧ κ' * Real.tan κ' = α} = {κ} := by
    ext κ'
    simp only [mem_setOf_eq, mem_singleton_iff]
    exact ⟨fun h => huniq κ' h, fun h => h ▸ hκ⟩
  rw [kappaEven, hset, csInf_singleton]
  exact hκ

/-- `κ^e_j ∈ (jπ, jπ + π/2)`. -/
theorem kappaEven_mem {α : ℝ} (hα : 0 < α) (j : ℕ) :
    kappaEven α j ∈ Ioo (j * π) (j * π + π / 2) :=
  (kappaEven_spec hα j).1

/-- `κ^e_j tan κ^e_j = α`. -/
theorem kappaEven_mul_tan {α : ℝ} (hα : 0 < α) (j : ℕ) :
    kappaEven α j * Real.tan (kappaEven α j) = α :=
  (kappaEven_spec hα j).2

/-- `κ^e_j sin κ^e_j = α cos κ^e_j`. -/
theorem kappaEven_mul_sin {α : ℝ} (hα : 0 < α) (j : ℕ) :
    kappaEven α j * Real.sin (kappaEven α j) = α * Real.cos (kappaEven α j) :=
  mul_sin_eq_of_mul_tan_eq hα (kappaEven_mul_tan hα j)

/-- `κ^e_j > 0`. -/
theorem kappaEven_pos {α : ℝ} (hα : 0 < α) (j : ℕ) : 0 < kappaEven α j :=
  lt_of_le_of_lt (by positivity) (kappaEven_mem hα j).1

/-- Uniqueness: a root of `κ tan κ = α` in `(jπ, jπ + π/2)` is `κ^e_j`. -/
theorem eq_kappaEven {α : ℝ} (hα : 0 < α) (j : ℕ) {κ : ℝ} (hκ : κ ∈ Ioo (j * π) (j * π + π / 2))
    (h : κ * Real.tan κ = α) : κ = kappaEven α j :=
  (existsUnique_evenRoot α hα j).unique ⟨hκ, h⟩ ⟨kappaEven_mem hα j, kappaEven_mul_tan hα j⟩

/-- Every positive root of `κ tan κ = α` is some `κ^e_j`: `𝒦^e = {κ^e_j}_{j ≥ 0}`. -/
theorem exists_eq_kappaEven {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (h : κ * Real.tan κ = α) :
    ∃ j : ℕ, κ = kappaEven α j := by
  set j : ℕ := ⌊κ / π⌋₊ with hj
  have hπ := Real.pi_pos
  have hj1 : (j : ℝ) ≤ κ / π := Nat.floor_le (by positivity)
  have hj2 : κ / π < j + 1 := Nat.lt_floor_add_one _
  have hlo : (j : ℝ) * π ≤ κ := by rwa [le_div_iff₀ hπ] at hj1
  have hhi : κ < (j + 1) * π := by rwa [div_lt_iff₀ hπ] at hj2
  set θ := κ - j * π with hθ
  have htan : Real.tan θ = Real.tan κ := by rw [hθ, Real.tan_sub_nat_mul_pi]
  have htpos : 0 < Real.tan θ := by
    rw [htan]
    have : 0 < κ * Real.tan κ := h ▸ hα
    exact pos_of_mul_pos_right this hκ.le
  have hθ0 : 0 ≤ θ := by linarith
  have hθπ : θ < π := by linarith
  -- `tan θ > 0` with `θ ∈ [0, π)` forces `θ ∈ (0, π/2)`
  have hθmem : θ ∈ Ioo (0 : ℝ) (π / 2) := by
    refine ⟨?_, ?_⟩
    · rcases hθ0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, Real.tan_zero] at htpos; exact absurd htpos (lt_irrefl 0)
    · by_contra hge
      have hge' : π / 2 ≤ θ := not_lt.1 hge
      rcases hge'.lt_or_eq with hgt | heq
      · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθπ
        have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
        rw [Real.tan_eq_sin_div_cos] at htpos
        exact absurd htpos (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hs.le hc.le))
      · rw [← heq, Real.tan_pi_div_two] at htpos; exact absurd htpos (lt_irrefl 0)
  exact ⟨j, eq_kappaEven hα j ⟨by linarith [hθmem.1], by linarith [hθmem.2]⟩ h⟩

/-- `κ^e_j < jπ + α/(jπ)` for `j ≥ 1` (`thm:limit-spectrum` (iii)): from `tan(κ − jπ) = α/κ`
and `tan θ > θ`. -/
@[blueprint "lem:ht-even-root-bound"
  (statement := /-- $\varkappa^e_j\in(j\pi,j\pi+\frac\alpha{j\pi})$ for $j\ge1$
    (Theorem~\ref{thm:limit-spectrum}(iii)). -/)]
theorem kappaEven_lt {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    kappaEven α j < j * π + α / (j * π) := by
  have hmem := kappaEven_mem hα j
  have hroot := kappaEven_mul_tan hα j
  set κ := kappaEven α j
  have hjπ : 0 < (j : ℝ) * π := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hθ : κ - j * π ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have htan : κ - j * π < Real.tan κ := by
    rw [← Real.tan_sub_nat_mul_pi κ j]; exact Real.lt_tan hθ.1 hθ.2
  have hκ : 0 < κ := lt_trans hjπ hmem.1
  -- `α = κ tan κ > κ (κ − jπ) > jπ (κ − jπ)`
  have : (j : ℝ) * π * (κ - j * π) < α := by
    calc (j : ℝ) * π * (κ - j * π) < κ * (κ - j * π) := by
          exact mul_lt_mul_of_pos_right hmem.1 hθ.1
      _ < κ * Real.tan κ := mul_lt_mul_of_pos_left htan hκ
      _ = α := hroot
  have h2 : κ - j * π < α / (j * π) := by
    rw [lt_div_iff₀ hjπ]; linarith [this]
  linarith

/-- `(κ^e_0)² ≤ α` (`thm:limit-spectrum` (iii)): from `tan κ ≥ κ` on `(0, π/2)`. -/
@[blueprint "lem:ht-even-root-zero"
  (statement := /-- $(\varkappa^e_0)^2\le\alpha$ (Theorem~\ref{thm:limit-spectrum}(iii)). -/)]
theorem kappaEven_zero_sq_le {α : ℝ} (hα : 0 < α) : kappaEven α 0 ^ 2 ≤ α := by
  have hmem := kappaEven_mem hα 0
  have hroot := kappaEven_mul_tan hα 0
  simp only [Nat.cast_zero, zero_mul, zero_add] at hmem
  set κ := kappaEven α 0
  have htan : κ < Real.tan κ := Real.lt_tan hmem.1 hmem.2
  calc κ ^ 2 = κ * κ := sq κ
    _ ≤ κ * Real.tan κ := mul_le_mul_of_nonneg_left htan.le hmem.1.le
    _ = α := hroot

/-- `c_α < (κ^e_0)²`, i.e. `μ_0 = c_α/(κ^e_0)² < 1`: from `sin κ < κ`, `cos κ ≥ 1 − κ²/2`
one has `tan κ (1 − κ²) < κ`, so `κ² (1 + κ tan κ) > κ tan κ = α`. -/
theorem cAlpha_lt_kappaEven_zero_sq {α : ℝ} (hα : 0 < α) : cAlpha α < kappaEven α 0 ^ 2 := by
  have hmem := kappaEven_mem hα 0
  have hroot := kappaEven_mul_tan hα 0
  simp only [Nat.cast_zero, zero_mul, zero_add] at hmem
  set κ := kappaEven α 0
  have hκ : 0 < κ := hmem.1
  have hcos : 0 < Real.cos κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmem.2⟩
  have htpos : 0 < Real.tan κ := Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hmem.2
  -- `tan κ (1 − κ²) < κ`
  have key : Real.tan κ * (1 - κ ^ 2) < κ := by
    rcases le_or_gt 1 κ with h1 | h1
    · have : 1 - κ ^ 2 ≤ 0 := by nlinarith
      nlinarith
    · have hsin : Real.sin κ < κ := Real.sin_lt hκ
      have hcb : 1 - κ ^ 2 / 2 ≤ Real.cos κ := Real.one_sub_sq_div_two_le_cos
      have h2 : 0 < 1 - κ ^ 2 := by nlinarith
      rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_lt_iff₀ hcos]
      nlinarith
  unfold cAlpha
  rw [div_lt_iff₀ (by positivity), ← hroot]
  nlinarith

/-! ### The ordered eigenvalues (`thm:limit-spectrum` (iv)) -/

/-- `κ_(2j) = κ^e_j`. -/
theorem kappa_two_mul (α : ℝ) (j : ℕ) : kappa α (2 * j) = kappaEven α j := by
  simp [kappa]

/-- `κ_(2j+1) = (j + ½)π`. -/
theorem kappa_two_mul_add_one (α : ℝ) (j : ℕ) : kappa α (2 * j + 1) = (j + 1 / 2) * π := by
  have : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)
  simp only [kappa, this, if_false]
  push_cast; ring

/-- `κ_(2j) tan κ_(2j) = α`. -/
theorem kappa_two_mul_mul_tan {α : ℝ} (hα : 0 < α) (j : ℕ) :
    kappa α (2 * j) * Real.tan (kappa α (2 * j)) = α := by
  rw [kappa_two_mul]; exact kappaEven_mul_tan hα j

/-- `cos κ_(2j+1) = 0`. -/
theorem cos_kappa_two_mul_add_one (α : ℝ) (j : ℕ) : Real.cos (kappa α (2 * j + 1)) = 0 := by
  rw [kappa_two_mul_add_one, Real.cos_eq_zero_iff]
  exact ⟨j, by push_cast; ring⟩

/-- `kπ/2 ≤ κ_(k)` (`eq:eigen-bounds-limit`). -/
@[blueprint "thm:limit-spectrum-iv"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(iv), \eqref{eq:eigen-bounds-limit}.)
    $\frac{k\pi}2\le\varkappa_{(k)}\le\frac{(k+1)\pi}2$ for all $k\ge0$, and
    $\varkappa_{(k)}$ is strictly increasing (interlacing
    $\varkappa^e_0<\frac\pi2<\varkappa^e_1<\frac{3\pi}2<\cdots$). -/)]
theorem kappa_ge {α : ℝ} (hα : 0 < α) (k : ℕ) : k * π / 2 ≤ kappa α k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [kappa_two_mul]
    have := (kappaEven_mem hα j).1
    push_cast; linarith
  · rw [kappa_two_mul_add_one]; push_cast; ring_nf; exact le_rfl

/-- `κ_(k) ≤ (k+1)π/2` (`eq:eigen-bounds-limit`). -/
theorem kappa_le {α : ℝ} (hα : 0 < α) (k : ℕ) : kappa α k ≤ (k + 1) * π / 2 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [kappa_two_mul]
    have := (kappaEven_mem hα j).2
    push_cast; linarith
  · rw [kappa_two_mul_add_one]; push_cast; linarith [Real.pi_pos]

/-- `κ_(k) > 0`. -/
theorem kappa_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < kappa α k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [kappa_two_mul]; exact kappaEven_pos hα j
  · rw [kappa_two_mul_add_one]; positivity

/-- The interlacing `κ_(k) < κ_(k+1)`. -/
theorem kappa_lt_succ {α : ℝ} (hα : 0 < α) (k : ℕ) : kappa α k < kappa α (k + 1) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [kappa_two_mul, kappa_two_mul_add_one]
    have := (kappaEven_mem hα j).2
    linarith
  · rw [kappa_two_mul_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, kappa_two_mul]
    have := (kappaEven_mem hα (j + 1)).1
    push_cast at this ⊢
    linarith [Real.pi_pos]

/-- `κ_(k)` is strictly increasing. -/
theorem kappa_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (kappa α) :=
  strictMono_nat_of_lt_succ (kappa_lt_succ hα)

/-- `μ_k > 0`. -/
theorem mu_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < mu α k := by
  unfold mu cAlpha
  have := kappa_pos hα k
  positivity

/-- `μ_k` is strictly decreasing: `μ_0 > μ_1 > ⋯`. -/
theorem mu_strictAnti {α : ℝ} (hα : 0 < α) : StrictAnti (mu α) := by
  intro k l hkl
  unfold mu cAlpha
  have hk := kappa_pos hα k
  have hl := kappa_pos hα l
  have hlt := kappa_strictMono hα hkl
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact pow_lt_pow_left₀ hlt hk.le (n := 2) two_ne_zero

/-- `K^{(∞)} sin κ_(2j+1)· = μ_{2j+1} sin κ_(2j+1)·`: the odd eigenpairs of the ordered
sequence. -/
theorem Kinf_sin_kappa {α : ℝ} (hα : 0 < α) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Kinf α (fun t => Real.sin (kappa α (2 * j + 1) * t)) x =
      mu α (2 * j + 1) * Real.sin (kappa α (2 * j + 1) * x) :=
  Kinf_sin α _ (kappa_pos hα _) (cos_kappa_two_mul_add_one α j) hx

/-- `K^{(∞)} cos κ_(2j)· = μ_{2j} cos κ_(2j)·`: the even eigenpairs of the ordered sequence. -/
theorem Kinf_cos_kappa {α : ℝ} (hα : 0 < α) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Kinf α (fun t => Real.cos (kappa α (2 * j) * t)) x =
      mu α (2 * j) * Real.cos (kappa α (2 * j) * x) :=
  Kinf_cos α _ hα (kappa_pos hα _) (mul_sin_eq_of_mul_tan_eq hα (kappa_two_mul_mul_tan hα j)) hx

/-! ### `cor:two-sided` -/

/-- **Two-sided bounds** (`cor:two-sided`, `eq:two-sided`): for `k ≥ 1`,
`4c_α/(π²(k+1)²) ≤ μ_k ≤ 4c_α/(π²k²)`. -/
@[blueprint "cor:two-sided"
  (statement := /-- For $k\ge1$,
    $\frac{4c_\alpha}{\pi^2(k+1)^2}\le\mu_k(K^{(\infty)})\le\frac{4c_\alpha}{\pi^2k^2}$,
    $c_\alpha=\frac\alpha{1+\alpha}$ \eqref{eq:two-sided}, and $\frac1{1+\alpha}\le\mu_0<1$.
    In particular $\mu_k\asymp k^{-2}$, and the exponent does not depend on $\alpha$. -/)]
theorem two_sided {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    4 * cAlpha α / (π ^ 2 * (k + 1) ^ 2) ≤ mu α k ∧ mu α k ≤ 4 * cAlpha α / (π ^ 2 * k ^ 2) := by
  have hc : 0 < cAlpha α := by unfold cAlpha; positivity
  have hκ := kappa_pos hα k
  have hlo := kappa_ge hα k
  have hhi := kappa_le hα k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hπ := Real.pi_pos
  unfold mu
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : kappa α k ^ 2 ≤ ((k + 1) * π / 2) ^ 2 := pow_le_pow_left₀ hκ.le hhi 2
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k * π / 2) ^ 2 ≤ kappa α k ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    nlinarith

/-- `1/(1+α) ≤ μ_0 < 1` (`cor:two-sided`). -/
theorem mu_zero_bounds {α : ℝ} (hα : 0 < α) : 1 / (1 + α) ≤ mu α 0 ∧ mu α 0 < 1 := by
  have h0 : kappa α 0 = kappaEven α 0 := by simpa using kappa_two_mul α 0
  have hκ := kappaEven_pos hα 0
  have hsq := kappaEven_zero_sq_le hα
  have hgt := cAlpha_lt_kappaEven_zero_sq hα
  unfold mu
  rw [h0]
  constructor
  · unfold cAlpha at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : α / (1 + α) * (1 + α) = α := by field_simp
    rw [this]; linarith
  · rw [div_lt_one (by positivity)]; exact hgt

/-! ### Differentiation of `T g` and `K^{(∞)} g` (`thm:limit-spectrum` (i), (ii)) -/

/-- A function continuous on `[−1, 1]` is interval integrable on `[−1, 1]`. -/
theorem intervalIntegrable_of_continuousOn_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    IntervalIntegrable g volume (-1) 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])

/-- `uIcc (−1) x ⊆ Icc (−1) 1` for `x ∈ [−1, 1]`. -/
theorem uIcc_neg_one_subset {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    uIcc (-1 : ℝ) x ⊆ Icc (-1 : ℝ) 1 := by
  rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2

/-- `T g(x) = 2x ∫_{−1}^x g − 2 ∫_{−1}^x t g(t) dt + ∫_{−1}^1 t g(t) dt − x ∫_{−1}^1 g` on
`[−1, 1]`: `T g` is `x ↦ 2 x A(x) − 2 B(x) + const − x I₀` with the primitives `A`, `B`. -/
theorem Tabs_eq_affine (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1) 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tabs g x = 2 * x * (∫ t in (-1 : ℝ)..x, g t) - 2 * (∫ t in (-1 : ℝ)..x, t * g t)
      + (∫ t in (-1 : ℝ)..1, t * g t) - x * ∫ t in (-1 : ℝ)..1, g t := by
  rw [Tabs_eq_split g hg hx]
  have hsub1 : uIcc (-1 : ℝ) x ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl hx.2
  have hsub2 : uIcc x (1 : ℝ) ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hx.2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hx.1 le_rfl
  have htg : IntervalIntegrable (fun t => t * g t) volume (-1) 1 :=
    hg.continuousOn_mul continuousOn_id
  have e1 : ∀ a b : ℝ, IntervalIntegrable g volume a b →
      IntervalIntegrable (fun t => t * g t) volume a b →
      ∫ t in a..b, (x - t) * g t = x * (∫ t in a..b, g t) - ∫ t in a..b, t * g t := by
    intro a b h1 h2
    have : (fun t => (x - t) * g t) = fun t => x * g t - t * g t := by ext t; ring
    rw [this, intervalIntegral.integral_sub (h1.const_mul x) h2,
      intervalIntegral.integral_const_mul]
  rw [e1 _ _ (hg.mono_set hsub1) (htg.mono_set hsub1), e1 _ _ (hg.mono_set hsub2)
    (htg.mono_set hsub2), ← integral_interval_sub_left hg (hg.mono_set hsub1),
    ← integral_interval_sub_left htg (htg.mono_set hsub1)]
  ring

/-- The primitive `x ↦ ∫_{−1}^x g` of a function continuous on `[−1, 1]` has derivative `g x`
at interior points (fundamental theorem of calculus). -/
theorem hasDerivAt_primitive (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => ∫ t in (-1 : ℝ)..x, g t) (g x) x :=
  integral_hasDerivAt_right
    (hg.mono (uIcc_neg_one_subset (Ioo_subset_Icc_self hx))).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) x hx)
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- The primitive `x ↦ ∫_{−1}^x g` is continuous on `[−1, 1]`. -/
theorem continuousOn_primitive (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) :
    ContinuousOn (fun x => ∫ t in (-1 : ℝ)..x, g t) (Icc (-1) 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (-1 : ℝ)) (b := 1)
    (f := g) (by rw [uIcc_of_le (by norm_num)]; exact hg.integrableOn_compact isCompact_Icc)
  rwa [uIcc_of_le (by norm_num)] at this

/-- `KinfDeriv` is continuous on `[−1, 1]`. -/
theorem continuousOn_KinfDeriv (α : ℝ) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) :
    ContinuousOn (KinfDeriv α g) (Icc (-1) 1) := by
  unfold KinfDeriv
  exact continuousOn_const.mul
    ((continuousOn_const.mul (continuousOn_primitive g hg)).sub continuousOn_const)

/-- `(T g)'(x) = 2 ∫_{−1}^x g − ∫_{−1}^1 g = ∫_{−1}^x g − ∫_x^1 g` on `(−1, 1)`. -/
theorem hasDerivAt_Tabs (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (Tabs g) (2 * (∫ t in (-1 : ℝ)..x, g t) - ∫ t in (-1 : ℝ)..1, g t) x := by
  have hgi := intervalIntegrable_of_continuousOn_Icc hg
  have heq : Tabs g =ᶠ[𝓝 x] fun y => 2 * y * (∫ t in (-1 : ℝ)..y, g t)
      - 2 * (∫ t in (-1 : ℝ)..y, t * g t) + (∫ t in (-1 : ℝ)..1, t * g t)
      - y * ∫ t in (-1 : ℝ)..1, g t := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact Tabs_eq_affine g hgi hy
  have h1 := hasDerivAt_primitive g hg hx
  have h2 := hasDerivAt_primitive (fun t => t * g t) (continuousOn_id.mul hg) hx
  have h3 := (((((hasDerivAt_id x).const_mul 2).mul h1).sub (h2.const_mul 2)).add_const
    (∫ t in (-1 : ℝ)..1, t * g t)).sub ((hasDerivAt_id x).mul_const (∫ t in (-1 : ℝ)..1, g t))
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [id]; ring

/-- `K^{(∞)} g` is differentiable on `(−1, 1)` with derivative `KinfDeriv α g`. -/
theorem hasDerivAt_Kinf (α : ℝ) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (Kinf α g) (KinfDeriv α g x) x := by
  have hgi := intervalIntegrable_of_continuousOn_Icc hg
  have heq : Kinf α g = fun x => (∫ t in (-1 : ℝ)..1, g t) / 2 - cAlpha α / 2 * Tabs g x :=
    funext (Kinf_eq α g hgi)
  rw [heq]
  have := ((hasDerivAt_Tabs g hg hx).const_mul (cAlpha α / 2)).const_sub
    ((∫ t in (-1 : ℝ)..1, g t) / 2)
  exact this.congr_deriv (by unfold KinfDeriv; ring)

/-- `(K^{(∞)} g)'' = −c_α g` on `(−1, 1)`. -/
theorem hasDerivAt_KinfDeriv (α : ℝ) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (KinfDeriv α g) (-cAlpha α * g x) x := by
  unfold KinfDeriv
  have := (((hasDerivAt_primitive g hg hx).const_mul 2).sub_const
    (∫ t in (-1 : ℝ)..1, g t)).const_mul (-(cAlpha α / 2))
  exact this.congr_deriv (by ring)

/-- `K^{(∞)} g(1) + K^{(∞)} g(−1) = (1 − c_α) ∫_{−1}^1 g`. -/
theorem Kinf_one_add_Kinf_neg_one (α : ℝ) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1) 1) :
    Kinf α g 1 + Kinf α g (-1) = (1 - cAlpha α) * ∫ t in (-1 : ℝ)..1, g t := by
  rw [Kinf_eq α g hg, Kinf_eq α g hg, Tabs_eq_split g hg (right_mem_Icc.2 (by norm_num)),
    Tabs_eq_split g hg (left_mem_Icc.2 (by norm_num))]
  simp only [integral_same]
  have htg : IntervalIntegrable (fun t => t * g t) volume (-1) 1 :=
    hg.continuousOn_mul continuousOn_id
  have e1 : ∫ t in (-1 : ℝ)..1, (1 - t) * g t =
      (∫ t in (-1 : ℝ)..1, g t) - ∫ t in (-1 : ℝ)..1, t * g t := by
    rw [← intervalIntegral.integral_sub hg htg]; congr 1; ext t; ring
  have e2 : ∫ t in (-1 : ℝ)..1, (-1 - t) * g t =
      -(∫ t in (-1 : ℝ)..1, g t) - ∫ t in (-1 : ℝ)..1, t * g t := by
    have h := intervalIntegral.integral_sub (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun t => -g t) (g := fun t => t * g t) hg.neg htg
    rw [intervalIntegral.integral_neg] at h
    rw [← h]; congr 1; ext t; ring
  rw [e1, e2]; ring

/-- `KinfDeriv α g 1 = −(c_α/2) ∫_{−1}^1 g`. -/
theorem KinfDeriv_one (α : ℝ) (g : ℝ → ℝ) :
    KinfDeriv α g 1 = -(cAlpha α / 2) * ∫ t in (-1 : ℝ)..1, g t := by
  unfold KinfDeriv; ring

/-- `KinfDeriv α g (−1) = (c_α/2) ∫_{−1}^1 g`. -/
theorem KinfDeriv_neg_one (α : ℝ) (g : ℝ → ℝ) :
    KinfDeriv α g (-1) = cAlpha α / 2 * ∫ t in (-1 : ℝ)..1, g t := by
  unfold KinfDeriv; simp only [integral_same]; ring

/-- **Injectivity** (`thm:limit-spectrum` (i)): if `K^{(∞)} g = 0` on `[−1, 1]` for a continuous
`g`, then `g = 0` on `[−1, 1]` (differentiate twice: `(K^{(∞)} g)'' = −c_α g`). -/
@[blueprint "thm:limit-spectrum-i-injective"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(i), injectivity.) If $g\in C[-1,1]$ and
    $K^{(\infty)}g=0$ on $[-1,1]$, then $g=0$: $K^{(\infty)}g=\langle g,1\rangle\mathbf1
    -\frac{c_\alpha}2Tg$ with $(Tg)''=2g$, so differentiating twice gives $-c_\alpha g=0$. -/)]
theorem Kinf_eq_zero_imp (α : ℝ) (hα : 0 < α) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1))
    (h0 : ∀ x ∈ Icc (-1 : ℝ) 1, Kinf α g x = 0) : ∀ x ∈ Icc (-1 : ℝ) 1, g x = 0 := by
  have hc : cAlpha α ≠ 0 := by unfold cAlpha; positivity
  /-- Step 1: `(K^{(∞)} g)' = 0` on `(−1, 1)`. -/
  have h1 : ∀ x ∈ Ioo (-1 : ℝ) 1, KinfDeriv α g x = 0 := by
    intro x hx
    have hK : HasDerivAt (Kinf α g) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using h0 y hy
    exact (hasDerivAt_Kinf α g hg hx).unique hK
  /-- Step 2: `(K^{(∞)} g)'' = −c_α g = 0` on `(−1, 1)`. -/
  have h2 : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = 0 := by
    intro x hx
    have hK : HasDerivAt (KinfDeriv α g) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h1 y hy
    have := (hasDerivAt_KinfDeriv α g hg hx).unique hK
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (neg_eq_zero.1 h) hc
    · exact h
  /-- Step 3: extend to `[−1, 1]` by continuity. -/
  have h3 : EqOn g 0 (Icc (-1 : ℝ) 1) :=
    Set.EqOn.of_subset_closure (s := Ioo (-1 : ℝ) 1) (fun x hx => h2 x hx) hg continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm.subset
  exact fun x hx => h3 hx

/-- The eigenfunction equation `K^{(∞)} g = μ g` on `[−1, 1]` gives `g' = (K^{(∞)} g)'/μ` on
`(−1, 1)`. -/
theorem eigenfunction_hasDerivAt (α μ : ℝ) (hμ : 0 < μ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) (heig : ∀ x ∈ Icc (-1 : ℝ) 1, Kinf α g x = μ * g x)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt g (KinfDeriv α g x / μ) x := by
  refine ((hasDerivAt_Kinf α g hg hx).div_const μ).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  rw [heig y hy]; field_simp

/-- The second derivative of an eigenfunction: `(g')' = −(c_α/μ) g` on `(−1, 1)`, for
`g' = (K^{(∞)} g)'/μ`. -/
theorem eigenfunction_hasDerivAt_deriv (α μ : ℝ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => KinfDeriv α g x / μ) (-(cAlpha α / μ) * g x) x :=
  ((hasDerivAt_KinfDeriv α g hg hx).div_const μ).congr_deriv (by ring)

/-- **The eigenvalue ODE** (`thm:limit-spectrum` (ii), `eq:eigen-ode`): a continuous
eigenfunction `g` of `K^{(∞)}` with eigenvalue `μ > 0` is twice differentiable on `(−1, 1)` and
`μ g'' = −c_α g` there. -/
@[blueprint "thm:limit-spectrum-ii"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(ii).) If $\mu>0$ and $g\in C[-1,1]$ satisfy
    $K^{(\infty)}g=\mu g$ on $[-1,1]$, then $g$ is twice differentiable on $(-1,1)$ and
    $\mu\,g''=-c_\alpha\,g$ there \eqref{eq:eigen-ode}. (The paper states $g\in C^\infty[-1,1]$;
    the Lean statement records $C^2$ on the open interval, which is what the exhaustion uses.) -/)]
theorem limit_spectrum_ii (α μ : ℝ) (hμ : 0 < μ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) (heig : ∀ x ∈ Icc (-1 : ℝ) 1, Kinf α g x = μ * g x) :
    (∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ g x) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv g) x) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, μ * deriv (deriv g) x = -cAlpha α * g x) := by
  /-- Step 1: `g' = (K^{(∞)} g)'/μ` on `(−1, 1)`. -/
  have h1 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (KinfDeriv α g x / μ) x :=
    fun x hx => eigenfunction_hasDerivAt α μ hμ g hg heig hx
  /-- Step 2: `deriv g` coincides with `(K^{(∞)} g)'/μ` near every interior point, whose
  derivative is `−(c_α/μ) g`. -/
  have h2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv g) (-(cAlpha α / μ) * g x) x := by
    intro x hx
    refine (eigenfunction_hasDerivAt_deriv α μ g hg hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (h1 y hy).deriv
  refine ⟨fun x hx => (h1 x hx).differentiableAt, fun x hx => (h2 x hx).differentiableAt,
    fun x hx => ?_⟩
  rw [(h2 x hx).deriv]; field_simp

/-! ### Exhaustion of the spectrum (`thm:limit-spectrum` (iii)) -/

/-- **Solutions of `g'' = −κ² g` with the Robin-type boundary conditions.** If `g` is continuous
on `[−1, 1]`, `C²` on `(−1, 1)` with `g'' = −κ² g`, `g'` extends continuously to `[−1, 1]`, and
`g'(±1) = ∓(α/2)(g(1) + g(−1))`, then `g = A sin κx + B cos κx` with `A cos κ = 0` and
`B (κ sin κ − α cos κ) = 0`. The uniqueness is by the energy `h'² + κ² h²` of the difference
`h` with the trigonometric solution having the same Cauchy data at `0`. -/
@[blueprint "lem:ht-ode-solution"
  (statement := /-- Let $\varkappa>0$, $g\in C[-1,1]$ with $g'\in C[-1,1]$, $g''=-\varkappa^2g$
    on $(-1,1)$ and $g'(\pm1)=\mp\frac\alpha2(g(1)+g(-1))$. Then
    $g=A\sin\varkappa x+B\cos\varkappa x$ with $A\cos\varkappa=0$ and
    $B(\varkappa\sin\varkappa-\alpha\cos\varkappa)=0$ (proof of
    Theorem~\ref{thm:limit-spectrum}(iii)). -/)]
theorem ode_solution_eq (κ α : ℝ) (hκ : 0 < κ) (g g' : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) (hg' : ContinuousOn g' (Icc (-1) 1))
    (hd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hd' : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g' (-κ ^ 2 * g x) x)
    (hb1 : g' 1 = -(α / 2) * (g 1 + g (-1))) (hb2 : g' (-1) = α / 2 * (g 1 + g (-1))) :
    ∃ A B : ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, g x = A * Real.sin (κ * x) + B * Real.cos (κ * x)) ∧
      A * Real.cos κ = 0 ∧ B * (κ * Real.sin κ - α * Real.cos κ) = 0 := by
  set A := g' 0 / κ with hA
  set B := g 0 with hB
  set h : ℝ → ℝ := fun x => g x - A * Real.sin (κ * x) - B * Real.cos (κ * x) with hh
  set h' : ℝ → ℝ := fun x => g' x - A * κ * Real.cos (κ * x) + B * κ * Real.sin (κ * x) with hh'
  have hκx : ∀ x : ℝ, HasDerivAt (fun x => κ * x) κ x := fun x => by
    simpa using (hasDerivAt_id x).const_mul κ
  /-- Step 1: the difference `h = g − A sin κx − B cos κx` solves the same equation. -/
  have hdh : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x hx
    have := ((hd x hx).sub ((hκx x).sin.const_mul A)).sub ((hκx x).cos.const_mul B)
    exact this.congr_deriv (by simp only [hh']; ring)
  have hdh' : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt h' (-κ ^ 2 * h x) x := by
    intro x hx
    have := ((hd' x hx).sub ((hκx x).cos.const_mul (A * κ))).add ((hκx x).sin.const_mul (B * κ))
    exact this.congr_deriv (by simp only [hh]; ring)
  /-- Step 2: the energy `E = h'² + κ² h²` is constant on `(−1, 1)` and vanishes at `0`. -/
  set E : ℝ → ℝ := fun x => h' x ^ 2 + κ ^ 2 * h x ^ 2 with hE
  have hdE : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt E 0 x := by
    intro x hx
    have := ((hdh' x hx).pow 2).add (((hdh x hx).pow 2).const_mul (κ ^ 2))
    exact this.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hE0 : E 0 = 0 := by
    have hAκ : A * κ = g' 0 := by rw [hA]; field_simp
    simp only [hE, hh, hh', mul_zero, Real.sin_zero, Real.cos_zero, mul_one, sub_zero, add_zero,
      hAκ, sub_self, ← hB, zero_pow two_ne_zero]
  have hEconst : ∀ x ∈ Ioo (-1 : ℝ) 1, E x = 0 := by
    intro x hx
    rw [← hE0]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hdE y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hdE y hy).deriv) hx ⟨by norm_num, by norm_num⟩
  /-- Step 3: hence `h = 0` and `h' = 0` on `(−1, 1)`, and on `[−1, 1]` by continuity. -/
  have hh0 : ∀ x ∈ Ioo (-1 : ℝ) 1, h x = 0 ∧ h' x = 0 := by
    intro x hx
    have hEx := hEconst x hx
    simp only [hE] at hEx
    have h1 : 0 ≤ h' x ^ 2 := sq_nonneg _
    have h2 : 0 ≤ κ ^ 2 * h x ^ 2 := by positivity
    have h3 : κ ^ 2 * h x ^ 2 = 0 := by linarith
    have h4 : h x ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    exact ⟨(pow_eq_zero_iff two_ne_zero).1 h4, (pow_eq_zero_iff two_ne_zero).1 (by linarith)⟩
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
  have hhc : ContinuousOn h (Icc (-1) 1) := (hg.sub (by fun_prop)).sub (by fun_prop)
  have hh'c : ContinuousOn h' (Icc (-1) 1) := (hg'.sub (by fun_prop)).add (by fun_prop)
  have hh0' : EqOn h 0 (Icc (-1 : ℝ) 1) :=
    Set.EqOn.of_subset_closure (s := Ioo (-1 : ℝ) 1) (fun x hx => (hh0 x hx).1) hhc
      continuousOn_const Ioo_subset_Icc_self hcl.symm.subset
  have hh'0' : EqOn h' 0 (Icc (-1 : ℝ) 1) :=
    Set.EqOn.of_subset_closure (s := Ioo (-1 : ℝ) 1) (fun x hx => (hh0 x hx).2) hh'c
      continuousOn_const Ioo_subset_Icc_self hcl.symm.subset
  /-- Step 4: the boundary conditions at `±1` give the constraints on `A`, `B`. -/
  have e1 := hh'0' (right_mem_Icc.2 (by norm_num))
  have e2 := hh'0' (left_mem_Icc.2 (by norm_num))
  have f1 := hh0' (right_mem_Icc.2 (by norm_num))
  have f2 := hh0' (left_mem_Icc.2 (by norm_num))
  simp only [hh, hh', Pi.zero_apply, mul_one, mul_neg, Real.sin_neg, Real.cos_neg] at e1 e2 f1 f2
  refine ⟨A, B, fun x hx => ?_, ?_, ?_⟩
  · have := hh0' hx; simp only [hh, Pi.zero_apply] at this; linarith
  · have : A * κ * Real.cos κ = 0 := by
      linear_combination (-(1 : ℝ) / 2) * e1 + (-(1 : ℝ) / 2) * e2 + (1 / 2 : ℝ) * hb1
        + (1 / 2 : ℝ) * hb2
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rw [h, zero_mul]
      · exact absurd h hκ.ne'
    · rw [h, mul_zero]
  · linear_combination (1 / 2 : ℝ) * e1 + (-(1 : ℝ) / 2) * e2 + (-(1 : ℝ) / 2) * hb1
      + (1 / 2 : ℝ) * hb2 + (α / 2) * f1 + (α / 2) * f2

/-- **Exhaustion of the spectrum** (`thm:limit-spectrum` (iii)): every eigenpair `(μ, g)` of
`K^{(∞)}` with `μ > 0` and `g` continuous and not identically zero on `[−1, 1]` is one of the
explicit ones: `μ = c_α/κ²` with `κ > 0` and either `cos κ = 0` and `g = A sin κx`, or
`κ tan κ = α` and `g = B cos κx`. Together with `Kinf_sin`, `Kinf_cos` and `exists_eq_kappaEven`
this is the complete list of eigenpairs; in particular every eigenvalue is simple. -/
@[blueprint "thm:limit-spectrum-iii"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(iii), exhaustion.) If $\mu>0$ and
    $g\in C[-1,1]$, $g\not\equiv0$, satisfy $K^{(\infty)}g=\mu g$ on $[-1,1]$, then
    $\mu=c_\alpha/\varkappa^2$ for some $\varkappa>0$ and either $\cos\varkappa=0$
    ($\varkappa\in\calK^o$) and $g=A\sin\varkappa x$, or $\varkappa\tan\varkappa=\alpha$
    ($\varkappa\in\calK^e$) and $g=B\cos\varkappa x$, with $A,B\ne0$. Hence the eigenvalues
    and eigenfunctions are exhausted by Theorem~\ref{thm:limit-spectrum}(iii) and all
    eigenvalues are simple. -/)]
theorem limit_spectrum_iii_exhaustion (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) (hne : ∃ x ∈ Icc (-1 : ℝ) 1, g x ≠ 0)
    (heig : ∀ x ∈ Icc (-1 : ℝ) 1, Kinf α g x = μ * g x) :
    ∃ κ : ℝ, 0 < κ ∧ μ = cAlpha α / κ ^ 2 ∧
      ((Real.cos κ = 0 ∧ ∃ A : ℝ, A ≠ 0 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g x = A * Real.sin (κ * x)) ∨
       (κ * Real.tan κ = α ∧
        ∃ B : ℝ, B ≠ 0 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g x = B * Real.cos (κ * x))) := by
  have hc : 0 < cAlpha α := by unfold cAlpha; positivity
  set κ := Real.sqrt (cAlpha α / μ) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκsq : κ ^ 2 = cAlpha α / μ := Real.sq_sqrt (by positivity)
  have hgi := intervalIntegrable_of_continuousOn_Icc hg
  /-- Step 1: `g' = (K^{(∞)} g)'/μ` on `(−1, 1)`, continuous on `[−1, 1]`, with
  `g'' = −(c_α/μ) g = −κ² g`. -/
  set g' : ℝ → ℝ := fun x => KinfDeriv α g x / μ with hg'def
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x :=
    fun x hx => eigenfunction_hasDerivAt α μ hμ g hg heig hx
  have hd' : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g' (-κ ^ 2 * g x) x := fun x hx =>
    (eigenfunction_hasDerivAt_deriv α μ g hg hx).congr_deriv (by rw [hκsq])
  have hg' : ContinuousOn g' (Icc (-1) 1) := (continuousOn_KinfDeriv α g hg).div_const μ
  /-- Step 2: the boundary values `g'(±1) = ∓(α/2)(g(1) + g(−1))`, from
  `μ(g(1) + g(−1)) = (1 − c_α) ∫ g` and `(K^{(∞)} g)'(±1) = ∓(c_α/2) ∫ g`. -/
  have hsum : μ * (g 1 + g (-1)) = (1 - cAlpha α) * ∫ t in (-1 : ℝ)..1, g t := by
    rw [← Kinf_one_add_Kinf_neg_one α g hgi, heig 1 (right_mem_Icc.2 (by norm_num)),
      heig (-1) (left_mem_Icc.2 (by norm_num))]; ring
  have hcα : cAlpha α = α * (1 - cAlpha α) := by unfold cAlpha; field_simp; ring
  have hb1 : g' 1 = -(α / 2) * (g 1 + g (-1)) := by
    simp only [hg'def, KinfDeriv_one]
    rw [div_eq_iff hμ.ne']
    linear_combination (α / 2) * hsum + (-(1 : ℝ) / 2 * ∫ t in (-1 : ℝ)..1, g t) * hcα
  have hb2 : g' (-1) = α / 2 * (g 1 + g (-1)) := by
    simp only [hg'def, KinfDeriv_neg_one]
    rw [div_eq_iff hμ.ne']
    linear_combination (-(α / 2)) * hsum + (1 / 2 * ∫ t in (-1 : ℝ)..1, g t) * hcα
  /-- Step 3: `g = A sin κx + B cos κx` with `A cos κ = 0`, `B(κ sin κ − α cos κ) = 0`. -/
  obtain ⟨A, B, hgAB, hA, hB⟩ := ode_solution_eq κ α hκ g g' hg hg' hd hd' hb1 hb2
  refine ⟨κ, hκ, by rw [hκsq]; field_simp, ?_⟩
  /-- Step 4: `cos κ = 0` and `κ sin κ = α cos κ` cannot both hold, so exactly one of `A`, `B`
  is nonzero. -/
  by_cases hA0 : A = 0
  · right
    have hB0 : B ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx, hgx⟩ := hne
      exact hgx (by rw [hgAB x hx, hA0]; ring)
    have hroot : κ * Real.sin κ - α * Real.cos κ = 0 := (mul_eq_zero.1 hB).resolve_left hB0
    have hcos : Real.cos κ ≠ 0 := by
      intro hcos
      rw [hcos, mul_zero, sub_zero] at hroot
      have hsin : Real.sin κ = 0 := (mul_eq_zero.1 hroot).resolve_left hκ.ne'
      have := Real.sin_sq_add_cos_sq κ
      rw [hsin, hcos] at this; norm_num at this
    refine ⟨?_, B, hB0, fun x hx => by rw [hgAB x hx, hA0]; ring⟩
    rw [Real.tan_eq_sin_div_cos]; field_simp; linear_combination hroot
  · left
    have hcos : Real.cos κ = 0 := (mul_eq_zero.1 hA).resolve_left hA0
    have hB0 : B = 0 := by
      have hsin : Real.sin κ ≠ 0 := by
        intro hsin
        have := Real.sin_sq_add_cos_sq κ
        rw [hsin, hcos] at this; norm_num at this
      have : κ * Real.sin κ - α * Real.cos κ ≠ 0 := by
        rw [hcos, mul_zero, sub_zero]; exact mul_ne_zero hκ.ne' hsin
      exact (mul_eq_zero.1 hB).resolve_right this
    exact ⟨hcos, A, hA0, fun x hx => by rw [hgAB x hx, hB0]; ring⟩

/-! ### Positive semidefiniteness (`thm:limit-spectrum` (i)) -/

/-- `P_X` is a finite measure. -/
theorem PX_isFiniteMeasure_aux : IsFiniteMeasure PX := by
  constructor
  rw [PX, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `P_X`-almost every point lies in `[−1, 1]`. -/
theorem PX_ae_mem_Icc_aux : ∀ᵐ x ∂PX, x ∈ Icc (-1 : ℝ) 1 := by
  unfold PX; exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- **Positive semidefiniteness** (`thm:limit-spectrum` (i), `rem:sign-network`): for
`g ∈ L¹(P_X)`,
`∫∫ K^{(∞)}(x, x') g(x) g(x') P_X(dx) P_X(dx') = ∫ (∫ sgn(x − t) g(x) P_X(dx))² ϖ(dt) ≥ 0`. -/
@[blueprint "thm:limit-spectrum-i-psd"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(i), positivity.) For $g\in L^1(P_X)$,
    $\iint K^{(\infty)}(x,x')g(x)g(x')\,P_X(\dd x)P_X(\dd x')
    =\int\Bigl(\int\operatorname{sgn}(x-t)g(x)\,P_X(\dd x)\Bigr)^2\varpi(\dd t)\ge0$
    (Remark~\ref{rem:sign-network} and Fubini). -/)]
theorem integral_kernelInf_mul_nonneg (α : ℝ) (hα : 0 < α) (g : ℝ → ℝ) (hg : Integrable g PX) :
    0 ≤ ∫ x, ∫ x', kernelInf α x x' * (g x * g x') ∂PX ∂PX := by
  haveI := PX_isFiniteMeasure_aux
  haveI := isProbabilityMeasure_uniformThreshold α hα
  set ϖ := uniformThreshold α with hϖ
  /-- Step 1: `sgn(x − t) sgn(x' − t) g(x) g(x')` is integrable on `P_X ⊗ P_X ⊗ ϖ`. -/
  have hgg : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (PX.prod PX) := hg.mul_prod hg
  have hF : Integrable (Function.uncurry (signIntegrand g)) ((PX.prod PX).prod ϖ) := by
    have h1 : Integrable (fun q : (ℝ × ℝ) × ℝ => g q.1.1 * g q.1.2) ((PX.prod PX).prod ϖ) :=
      hgg.comp_fst ϖ
    change Integrable (fun q : (ℝ × ℝ) × ℝ =>
      (signFeature q.2 q.1.1 * signFeature q.2 q.1.2) * (g q.1.1 * g q.1.2)) _
    refine h1.bdd_mul (c := 1) ?_ (Eventually.of_forall fun q => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
      · exact signFeature.measurable.comp (measurable_snd.prodMk measurable_fst.fst)
      · exact signFeature.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (signFeature.abs_apply_le_one _ _) (abs_nonneg _)
        (signFeature.abs_apply_le_one _ _)
  /-- Step 2: `K^{(∞)}(x, x') g(x) g(x') = ∫ sgn(x − t) sgn(x' − t) g(x) g(x') ϖ(dt)` for
  `P_X ⊗ P_X`-a.e. `(x, x')` (`rem:sign-network`). -/
  have hae : ∀ᵐ p ∂(PX.prod PX),
      kernelInf α p.1 p.2 * (g p.1 * g p.2) = ∫ t, signIntegrand g p t ∂ϖ := by
    have hmem : ∀ᵐ p ∂(PX.prod PX), p ∈ (Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
        (PX_ae_mem_Icc_aux.mono fun x hx => PX_ae_mem_Icc_aux.mono fun y hy => ⟨hx, hy⟩)
    filter_upwards [hmem] with p hp
    have hx : |p.1| ≤ 1 := abs_le.2 hp.1
    have hx' : |p.2| ≤ 1 := abs_le.2 hp.2
    rw [← kernelFun_signFeature α hα hx hx', Feature.kernelFun, ← MeasureTheory.integral_mul_const]
    rfl
  have hK : Integrable (fun p : ℝ × ℝ => kernelInf α p.1 p.2 * (g p.1 * g p.2)) (PX.prod PX) :=
    hF.integral_prod_left.congr (hae.mono fun p hp => hp.symm)
  /-- Step 3: Fubini, and the inner integral factorizes into a square. -/
  calc ∫ x, ∫ x', kernelInf α x x' * (g x * g x') ∂PX ∂PX
      = ∫ p, kernelInf α p.1 p.2 * (g p.1 * g p.2) ∂(PX.prod PX) := (integral_prod _ hK).symm
    _ = ∫ p, ∫ t, signIntegrand g p t ∂ϖ ∂(PX.prod PX) := integral_congr_ae hae
    _ = ∫ t, ∫ p, signIntegrand g p t ∂(PX.prod PX) ∂ϖ := integral_integral_swap hF
    _ = ∫ t, (∫ x, signFeature t x * g x ∂PX) ^ 2 ∂ϖ := by
        congr 1; ext t
        rw [sq, ← integral_prod_mul]
        congr 1; ext p; unfold signIntegrand; ring
    _ ≥ 0 := integral_nonneg fun t => sq_nonneg _

/-! ### The trace identity (`thm:limit-spectrum` (v)) -/

/-- **Consistency** (`thm:limit-spectrum` (v)): `∑ μ_k = Tr K^{(∞)} = 1`. -/
@[blueprint "thm:limit-spectrum-v"
  (statement := /-- (Theorem~\ref{thm:limit-spectrum}(v).)
    $\sum_k\mu_k=\operatorname{Tr}K^{(\infty)}=1$: the odd part is
    $\sum_j\frac1{(j+1/2)^2\pi^2}=\frac12$, the even part
    $\sum_j(\varkappa^e_j)^{-2}=\frac1\alpha+\frac12$ by the Hadamard factorization of
    $\varkappa\sin\varkappa-\alpha\cos\varkappa$. -/)]
theorem hasSum_mu {α : ℝ} (hα : 0 < α) : HasSum (mu α) 1 := by
  sorry -- TODO(thm:limit-spectrum-v): the Hadamard factorization of the even entire function
        -- `κ sin κ − α cos κ` (`∑_j (κ^e_j)^{−2} = 1/α + 1/2`) is not in Mathlib

/-! ### Min-max values and Weyl's inequality (`thm:finite-L-window` (a)) -/

section MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- `|⟪Ag, g⟫| ≤ ‖A‖` for a unit vector `g`. -/
theorem abs_inner_apply_self_le (A : E →L[ℝ] E) {g : E} (hg : ‖g‖ = 1) : |⟪A g, g⟫| ≤ ‖A‖ := by
  calc |⟪A g, g⟫| ≤ ‖A g‖ * ‖g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖g‖ * ‖g‖ := by gcongr; exact A.le_opNorm g
    _ = ‖A‖ := by rw [hg]; ring

/-- The quadratic form is bounded below on the unit sphere. -/
theorem bddBelow_inner_unitSphere (A : E →L[ℝ] E) (V : Submodule ℝ E) :
    BddBelow (range fun g : {g : E // g ∈ V ∧ ‖g‖ = 1} => ⟪A g, g⟫) :=
  ⟨-‖A‖, by rintro _ ⟨g, rfl⟩; exact neg_le_of_abs_le (abs_inner_apply_self_le A g.2.2)⟩

/-- A nonzero subspace contains a unit vector. -/
theorem nonempty_unitSphere (V : Submodule ℝ E) (hV : V ≠ ⊥) :
    Nonempty {g : E // g ∈ V ∧ ‖g‖ = 1} := by
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨⟨‖x‖⁻¹ • x, V.smul_mem _ hxV, ?_⟩⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]

/-- A subspace of dimension `k + 1` is nonzero. -/
theorem ne_bot_of_finrank_eq_succ (V : Submodule ℝ E) {k : ℕ} (hV : Module.finrank ℝ V = k + 1) :
    V ≠ ⊥ := by
  rintro rfl; rw [finrank_bot] at hV; omega

/-- `m_V(A) ≤ ⟪Ag, g⟫` for unit `g ∈ V`. -/
theorem rayleighInf_le_inner (A : E →L[ℝ] E) (V : Submodule ℝ E) {g : E} (hgV : g ∈ V)
    (hg : ‖g‖ = 1) : rayleighInf A V ≤ ⟪A g, g⟫ :=
  ciInf_le (bddBelow_inner_unitSphere A V) ⟨g, hgV, hg⟩

/-- A lower bound of the quadratic form on the unit sphere of `V ≠ 0` bounds `m_V(A)`. -/
theorem le_rayleighInf (A : E →L[ℝ] E) (V : Submodule ℝ E) (hV : V ≠ ⊥) {c : ℝ}
    (h : ∀ g ∈ V, ‖g‖ = 1 → c ≤ ⟪A g, g⟫) : c ≤ rayleighInf A V :=
  haveI := nonempty_unitSphere V hV
  le_ciInf fun g => h g g.2.1 g.2.2

/-- `m_V(A) ≤ ‖A‖` for `V ≠ 0`. -/
theorem rayleighInf_le_norm (A : E →L[ℝ] E) (V : Submodule ℝ E) (hV : V ≠ ⊥) :
    rayleighInf A V ≤ ‖A‖ := by
  obtain ⟨g⟩ := nonempty_unitSphere V hV
  exact (rayleighInf_le_inner A V g.2.1 g.2.2).trans
    (le_of_abs_le (abs_inner_apply_self_le A g.2.2))

/-- `m_V(A) ≤ m_V(B) + ‖A − B‖`, since `⟪Ag, g⟫ ≤ ⟪Bg, g⟫ + ‖A − B‖` for unit `g`. -/
theorem rayleighInf_le_add (A B : E →L[ℝ] E) (V : Submodule ℝ E) (hV : V ≠ ⊥) :
    rayleighInf A V ≤ rayleighInf B V + ‖A - B‖ := by
  rw [← sub_le_iff_le_add]
  refine le_rayleighInf B V hV fun g hgV hg => ?_
  have h1 := rayleighInf_le_inner A V hgV hg
  have h2 : ⟪A g, g⟫ - ⟪B g, g⟫ ≤ ‖A - B‖ := by
    rw [← inner_sub_left, show A g - B g = (A - B) g from rfl]
    exact le_of_abs_le (abs_inner_apply_self_le (A - B) hg)
  linarith

/-- The min-max values are bounded above by `‖A‖`. -/
theorem bddAbove_rayleighInf (A : E →L[ℝ] E) (k : ℕ) :
    BddAbove (range fun V : {V : Submodule ℝ E // Module.finrank ℝ V = k + 1} =>
      rayleighInf A V) :=
  ⟨‖A‖, by rintro _ ⟨V, rfl⟩; exact rayleighInf_le_norm A V.1 (ne_bot_of_finrank_eq_succ V.1 V.2)⟩

/-- `μ_k(A) ≤ μ_k(B) + ‖A − B‖`. -/
theorem minmaxEigen_le_add (A B : E →L[ℝ] E) (k : ℕ) :
    minmaxEigen A k ≤ minmaxEigen B k + ‖A - B‖ := by
  unfold minmaxEigen
  rcases isEmpty_or_nonempty {V : Submodule ℝ E // Module.finrank ℝ V = k + 1} with hE | hN
  · simp only [iSup, range_eq_empty, Real.sSup_empty, zero_add]; exact norm_nonneg _
  · refine ciSup_le fun V => ?_
    calc rayleighInf A V ≤ rayleighInf B V + ‖A - B‖ :=
          rayleighInf_le_add A B V.1 (ne_bot_of_finrank_eq_succ V.1 V.2)
      _ ≤ (⨆ W : {V : Submodule ℝ E // Module.finrank ℝ V = k + 1}, rayleighInf B W)
          + ‖A - B‖ := by
          gcongr; exact le_ciSup (bddAbove_rayleighInf B k) V

/-- **Weyl's inequality for the min-max values** (`thm:finite-L-window` (a)):
`|μ_k(A) − μ_k(B)| ≤ ‖A − B‖`. -/
@[blueprint "lem:ht-weyl"
  (statement := /-- For bounded operators $A,B$ on a real Hilbert space and all $k\ge0$,
    $|\mu_k(A)-\mu_k(B)|\le\|A-B\|$ for the min--max values: the min--max principle and
    $\langle Ag,g\rangle\le\langle Bg,g\rangle+\|A-B\|$ (proof of
    Theorem~\ref{thm:finite-L-window}(a)). -/)]
theorem abs_minmaxEigen_sub_le (A B : E →L[ℝ] E) (k : ℕ) :
    |minmaxEigen A k - minmaxEigen B k| ≤ ‖A - B‖ := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [minmaxEigen_le_add A B k]
  · have := minmaxEigen_le_add B A k
    rw [norm_sub_rev] at this
    linarith

end MinMax

/-! ### `thm:finite-L-window` (a), (b) -/

/-- The min-max values of the kernel operator of the limit kernel are the eigenvalues `μ_k`
(the spectral theorem for compact self-adjoint operators, with `thm:limit-spectrum`). -/
@[blueprint "thm:limit-spectrum-minmax"
  (statement := /-- The min--max values of $K^{(\infty)}$ on $L^2(P_X)$ are
    $\mu_k(K^{(\infty)})=\frac{c_\alpha}{\varkappa_{(k)}^2}$, the eigenvalues of
    Theorem~\ref{thm:limit-spectrum} in decreasing order (min--max principle for compact
    self-adjoint operators). -/)]
theorem minmaxEigen_kernelOp_eq_mu (α : ℝ) (hα : 0 < α) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure (uniformThreshold α)] (k : ℕ) :
    minmaxEigen (kernelOp signFeature PX (uniformThreshold α)) k = mu α k := by
  sorry -- TODO(thm:finite-L-window-a): the min-max characterization of the eigenvalues of a
        -- compact self-adjoint operator (spectral theorem) is not available in Mathlib

/-- **Weyl-type perturbation** (`thm:finite-L-window` (a)): if `‖K^{(L)} − K^{(∞)}‖ ≤ ε_L`, then
`|μ_k(K^{(L)}) − μ_k(K^{(∞)})| ≤ ε_L` for all `k`, for the min-max values of `K^{(L)}`. -/
@[blueprint "thm:finite-L-window-a"
  (statement := /-- (Theorem~\ref{thm:finite-L-window}(a).) If $\|K^{(L)}-K^{(\infty)}\|\le\eps_L$
    on $L^2(P_X)$, then $|\mu_k(K^{(L)})-\mu_k(K^{(\infty)})|\le\eps_L$ for all $k\ge0$. -/)]
theorem finite_L_window_a (α : ℝ) (hα : 0 < α) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure (uniformThreshold α)] (KL : Lp ℝ 2 PX →L[ℝ] Lp ℝ 2 PX) (ε : ℝ)
    (hε : ‖KL - kernelOp signFeature PX (uniformThreshold α)‖ ≤ ε) (k : ℕ) :
    |minmaxEigen KL k - mu α k| ≤ ε := by
  rw [← minmaxEigen_kernelOp_eq_mu α hα k]
  exact (abs_minmaxEigen_sub_le _ _ k).trans hε

/-- For `1 ≤ k ≤ k_max`, `ε ≤ 2c_α/(π²(k+1)²)`. -/
theorem le_of_le_kmax {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hkmax : k ≤ kmax α ε) : ε ≤ 2 * cAlpha α / (π ^ 2 * (k + 1) ^ 2) := by
  have hc : 0 < cAlpha α := by unfold cAlpha; positivity
  have hπ := Real.pi_pos
  set s := Real.sqrt (2 * cAlpha α / (π ^ 2 * ε)) with hs
  have h1 : k + 1 ≤ ⌊s⌋₊ := by rw [kmax, ← hs] at hkmax; omega
  have h2 : ((k : ℝ) + 1) ≤ s :=
    calc ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have h3 : ((k : ℝ) + 1) ^ 2 ≤ 2 * cAlpha α / (π ^ 2 * ε) :=
    calc ((k : ℝ) + 1) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)] at h3 ⊢
  calc ε * (π ^ 2 * ((k : ℝ) + 1) ^ 2) = ((k : ℝ) + 1) ^ 2 * (π ^ 2 * ε) := by ring
    _ ≤ 2 * cAlpha α := h3

/-- **The window** (`thm:finite-L-window` (b), `eq:window`): if `|μ_k(K^{(L)}) − μ_k| ≤ ε` for
all `k` (part (a)) and `1 ≤ k` with `ε ≤ 2c_α/(π²(k+1)²)` (e.g. `k ≤ k_max`), then
`2c_α/(π²(k+1)²) ≤ μ_k(K^{(L)}) ≤ 6c_α/(π²k²)`. -/
@[blueprint "thm:finite-L-window-b"
  (statement := /-- (Theorem~\ref{thm:finite-L-window}(b).) Let $\mu_k(K^{(L)})$ satisfy
    $|\mu_k(K^{(L)})-\mu_k(K^{(\infty)})|\le\eps_L$ for all $k$ (part (a)). Then for
    $1\le k\le k_{\max}(L)=\lfloor\sqrt{2c_\alpha/(\pi^2\eps_L)}\rfloor-1$, equivalently
    $\eps_L\le\frac{2c_\alpha}{\pi^2(k+1)^2}$,
    $\frac{2c_\alpha}{\pi^2(k+1)^2}\le\mu_k(K^{(L)})\le\frac{6c_\alpha}{\pi^2k^2}$
    \eqref{eq:window}. -/)]
theorem finite_L_window_b {α : ℝ} (hα : 0 < α) (μL : ℕ → ℝ) (ε : ℝ)
    (h : ∀ k, |μL k - mu α k| ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hkε : ε ≤ 2 * cAlpha α / (π ^ 2 * (k + 1) ^ 2)) :
    2 * cAlpha α / (π ^ 2 * (k + 1) ^ 2) ≤ μL k ∧ μL k ≤ 6 * cAlpha α / (π ^ 2 * k ^ 2) := by
  have hc : 0 < cAlpha α := by unfold cAlpha; positivity
  have hπ := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hlo, hhi⟩ := two_sided hα hk
  obtain ⟨habs1, habs2⟩ := abs_sub_le_iff.1 (h k)
  have h2 : 2 * cAlpha α / (π ^ 2 * ((k : ℝ) + 1) ^ 2) ≤ 2 * cAlpha α / (π ^ 2 * (k : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr; linarith
  constructor
  · have : 4 * cAlpha α / (π ^ 2 * ((k : ℝ) + 1) ^ 2) =
        2 * (2 * cAlpha α / (π ^ 2 * ((k : ℝ) + 1) ^ 2)) := by ring
    linarith
  · have : 6 * cAlpha α / (π ^ 2 * (k : ℝ) ^ 2) =
        4 * cAlpha α / (π ^ 2 * (k : ℝ) ^ 2) + 2 * cAlpha α / (π ^ 2 * (k : ℝ) ^ 2) := by ring
    linarith

/-- `thm:finite-L-window` (b) in the form with `k ≤ k_max(L)`. -/
theorem finite_L_window_b' {α : ℝ} (hα : 0 < α) (μL : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ k, |μL k - mu α k| ≤ ε) {k : ℕ} (hk : 1 ≤ k) (hkmax : k ≤ kmax α ε) :
    2 * cAlpha α / (π ^ 2 * (k + 1) ^ 2) ≤ μL k ∧ μL k ≤ 6 * cAlpha α / (π ^ 2 * k ^ 2) :=
  finite_L_window_b hα μL ε h hk (le_of_le_kmax hα hε hk hkmax)

end LeanTends2Ridgelet
