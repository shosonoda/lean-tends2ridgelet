import Mathlib
import Architect
import OperatorRidgelet.ToMathlib.GaussianRealIntegral

/-!
# Moments of the real Gaussian distribution

Elementary moment computations for `gaussianReal μ v` (Mathlib's real Gaussian measure with
mean `μ` and variance `v : ℝ≥0`):

* `integral_exp_mul_sq_gaussianReal`: `∫ e^{s x²} 𝒩(0, v)(dx) = (1 - 2 s v)^{-1/2}` for
  `2 s v < 1`, with the integrability statement `integrable_exp_mul_sq_gaussianReal`;
* `integral_abs_gaussianReal_zero`: `∫ |x| 𝒩(0, v)(dx) = √(2 v / π)`, and the bound
  `integral_abs_gaussianReal_le`: `∫ |x| 𝒩(μ, v)(dx) ≤ |μ| + √(2 v / π)`;
* `integral_sq_gaussianReal`: `∫ x² 𝒩(μ, v)(dx) = μ² + v`.

This material belongs upstream (Mathlib, `Mathlib/Probability/Distributions/Gaussian`).
-/

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### The exponential-square moment -/

/-- The Gaussian integrand identity behind the exponential-square moment:
`(√(2πv))⁻¹ e^{-x²/(2v)} e^{s x²} = (√(2πv))⁻¹ e^{-((1 - 2 s v)/(2v)) x²}`. -/
theorem gaussianPDFReal_zero_mul_exp_mul_sq {s : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (s * x ^ 2) =
      (√(2 * π * v))⁻¹ * Real.exp (-((1 - 2 * s * v) / (2 * v)) * x ^ 2) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne (NNReal.coe_nonneg v) (by exact_mod_cast hv.symm)
  simp only [gaussianPDFReal, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- `e^{s x²}` is integrable with respect to `𝒩(0, v)` when `2 s v < 1`. -/
@[blueprint "lem:gaussian-exp-sq-moment-integrable"
  (statement := /-- For $v \ge 0$ and $2 s v < 1$, $x \mapsto e^{s x^2}$ is integrable with
  respect to $\mathcal{N}(0, v)$. -/)]
theorem integrable_exp_mul_sq_gaussianReal {s : ℝ} {v : ℝ≥0} (hs : 2 * s * v < 1) :
    Integrable (fun x => Real.exp (s * x ^ 2)) (gaussianReal 0 v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · /-- Case `v = 0`: `𝒩(0, 0)` is the Dirac mass at `0`. -/
    rw [gaussianReal_zero_var]
    exact integrable_dirac enorm_lt_top
  /-- Case `v ≠ 0`: unfold the density and complete the square in the exponent. -/
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne (NNReal.coe_nonneg v) (by exact_mod_cast hv.symm)
  have hb : 0 < (1 - 2 * s * v) / (2 * v) := div_pos (by linarith) (by positivity)
  have hfun : ∀ x : ℝ, Real.exp (s * x ^ 2) * gaussianPDFReal 0 v x =
      (√(2 * π * v))⁻¹ * Real.exp (-((1 - 2 * s * v) / (2 * v)) * x ^ 2) := by
    intro x
    rw [mul_comm, gaussianPDFReal_zero_mul_exp_mul_sq hv]
  simp_rw [hfun]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- The exponential-square moment of the centered Gaussian:
`∫ e^{s x²} 𝒩(0, v)(dx) = (√(1 - 2 s v))⁻¹` for `2 s v < 1`. -/
@[blueprint "lem:gaussian-exp-sq-moment"
  (statement := /-- For $v \ge 0$ and $2 s v < 1$,
  $\int e^{s x^2} \, \mathcal{N}(0, v)(dx) = (1 - 2 s v)^{-1/2}$. -/)]
theorem integral_exp_mul_sq_gaussianReal {s : ℝ} {v : ℝ≥0} (hs : 2 * s * v < 1) :
    ∫ x, Real.exp (s * x ^ 2) ∂gaussianReal 0 v = (√(1 - 2 * s * v))⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv
  · /-- Case `v = 0`: both sides are `1`. -/
    simp
  /-- Case `v ≠ 0`: unfold the density, complete the square, and use `integral_gaussian`. -/
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, gaussianPDFReal_zero_mul_exp_mul_sq hv]
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne (NNReal.coe_nonneg v) (by exact_mod_cast hv.symm)
  have hpos : 0 < 1 - 2 * s * v := by linarith
  rw [integral_const_mul, integral_gaussian]
  have h1 : π / ((1 - 2 * s * (v : ℝ)) / (2 * v)) = 2 * π * v / (1 - 2 * s * v) := by
    field_simp
  rw [h1, Real.sqrt_div (by positivity)]
  have hs2 : 0 < √(2 * π * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- The exponential-square moment in `rpow` form:
`∫ e^{s x²} 𝒩(0, v)(dx) = (1 - 2 s v) ^ (-1/2)` for `2 s v < 1`. -/
theorem integral_exp_mul_sq_gaussianReal_rpow {s : ℝ} {v : ℝ≥0} (hs : 2 * s * v < 1) :
    ∫ x, Real.exp (s * x ^ 2) ∂gaussianReal 0 v = (1 - 2 * s * v) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_exp_mul_sq_gaussianReal hs, Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]

/-! ### The absolute moment -/

/-- The absolute moment of the centered Gaussian: `∫ |x| 𝒩(0, v)(dx) = √(2 v / π)`. -/
@[blueprint "lem:gaussian-abs-moment-zero"
  (statement := /-- For $v \ge 0$, $\int |x| \, \mathcal{N}(0, v)(dx) = \sqrt{2 v / \pi}$. -/)]
theorem integral_abs_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal 0 v = √(2 * v / π) := by
  /-- Step 1: `|x| = max x 0 + max (-x) 0`, both parts integrable. -/
  have habs : ∀ x : ℝ, |x| = max x 0 + max (-x) 0 := by
    intro x
    rcases le_total 0 x with h | h
    · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hint : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have h1 : Integrable (fun x : ℝ => max x 0) (gaussianReal 0 v) := hint.pos_part
  have h2 : Integrable (fun x : ℝ => max (-x) 0) (gaussianReal 0 v) := hint.neg.pos_part
  simp_rw [habs]
  rw [integral_add h1 h2]
  /-- Step 2: by symmetry `x ↦ -x` of `𝒩(0, v)`, both parts have the same integral
  `√(v / (2π))` (`integral_max_zero_gaussianReal`). -/
  have hneg : ∫ x, max (-x) 0 ∂gaussianReal 0 v = ∫ x, max x 0 ∂gaussianReal 0 v := by
    rw [← integral_map (f := fun x : ℝ => max x 0) (measurable_neg).aemeasurable
      (by fun_prop), gaussianReal_map_neg, neg_zero]
  rw [hneg, integral_max_zero_gaussianReal, ← two_mul]
  /-- Step 3: `2 √(v / (2π)) = √(2 v / π)`. -/
  have h4 : 2 * (v : ℝ) / π = 2 ^ 2 * (v / (2 * π)) := by
    field_simp
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- The absolute moment of the Gaussian: `∫ |x| 𝒩(μ, v)(dx) ≤ |μ| + √(2 v / π)`. -/
@[blueprint "lem:gaussian-abs-moment"
  (statement := /-- For $\mu \in \mathbb{R}$ and $v \ge 0$,
  $\int |x| \, \mathcal{N}(\mu, v)(dx) \le |\mu| + \sqrt{2 v / \pi}$. -/)]
theorem integral_abs_gaussianReal_le (μ : ℝ) (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal μ v ≤ |μ| + √(2 * v / π) := by
  have hint : Integrable (fun x : ℝ => x) (gaussianReal μ v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  /-- Step 1: the centered absolute moment `∫ |x - μ| 𝒩(μ, v)(dx) = ∫ |y| 𝒩(0, v)(dy)`. -/
  have hcenter : ∫ x, |x - μ| ∂gaussianReal μ v = √(2 * v / π) := by
    rw [← integral_abs_gaussianReal_zero v, ← sub_self μ, ← gaussianReal_map_sub_const μ,
      integral_map (measurable_sub_const μ).aemeasurable (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => |x - μ|) (gaussianReal μ v) :=
    (hint.sub (integrable_const μ)).abs
  have h2 : Integrable (fun x : ℝ => |μ| + |x - μ|) (gaussianReal μ v) :=
    (integrable_const _).add h1
  /-- Step 2: `|x| ≤ |μ| + |x - μ|` and integrate. -/
  calc ∫ x, |x| ∂gaussianReal μ v ≤ ∫ x, |μ| + |x - μ| ∂gaussianReal μ v := by
        refine integral_mono hint.abs h2 fun x => ?_
        simp only
        calc |x| = |μ + (x - μ)| := by ring_nf
          _ ≤ |μ| + |x - μ| := abs_add_le _ _
    _ = |μ| + √(2 * v / π) := by
        rw [integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul,
          hcenter]

/-! ### The second moment -/

/-- The second moment of the Gaussian: `∫ x² 𝒩(μ, v)(dx) = μ² + v`. -/
@[blueprint "lem:gaussian-sq-moment"
  (statement := /-- For $\mu \in \mathbb{R}$ and $v \ge 0$,
  $\int x^2 \, \mathcal{N}(\mu, v)(dx) = \mu^2 + v$. -/)]
theorem integral_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal μ v = μ ^ 2 + v := by
  /-- `Var = ∫ x² - (∫ x)²` with `Var = v` and `∫ x = μ`. -/
  have hmem : MemLp id 2 (gaussianReal μ v) := by
    have := memLp_id_gaussianReal (μ := μ) (v := v) 2
    simpa using this
  have hvar := variance_eq_sub hmem
  rw [variance_id_gaussianReal] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  linarith

end ProbabilityTheory
