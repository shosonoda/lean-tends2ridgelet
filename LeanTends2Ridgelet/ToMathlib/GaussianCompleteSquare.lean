import Mathlib
import Architect

/-!
# Completing the square: an exponential-quadratic density is a scaled Gaussian

For `λ > 0`, `β > 0` and `s ∈ ℝ`, completing the square in the exponent gives

`exp(-(a s + λ a² / 2) / β) = √(2πβ/λ) e^{s²/(2λβ)} · 𝒩(-s/λ, β/λ)(a)`,

as densities on `ℝ`. This is the identity behind Gibbs-type decompositions of quadratic
energies: the measure `exp(-(a s + λ a²/2)/β) da` is, up to the explicit normalizing constant
`√(2πβ/λ) e^{s²/(2λβ)}`, the Gaussian `𝒩(-s/λ, β/λ)`.

* `exp_neg_linear_add_quadratic_div_eq`: the pointwise identity;
* `integrable_exp_neg_linear_add_quadratic_div`, `integral_exp_neg_linear_add_quadratic_div`:
  the scalar identity `∫ exp(-(a s + λ a²/2)/β) da = √(2πβ/λ) e^{s²/(2λβ)}`;
* `withDensity_exp_neg_linear_add_quadratic_div`: the identity of measures;
* `gaussianReal_withDensity_exp_neg_mul`: the same under a Gaussian marginal,
  `e^{-a c/β} 𝒩(0, β/λ)(da) = e^{c²/(2λβ)} 𝒩(-c/λ, β/λ)(da)`;
* `gaussianReal_withDensity_exp_shift`: the density of a shifted Gaussian,
  `𝒩(m, v) = exp((a(m − m') − (m² − m'²)/2)/v) 𝒩(m', v)(da)`.

This material belongs upstream (Mathlib, `Mathlib/Probability/Distributions/Gaussian`).
-/

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- Completing the square in the exponent: `-(a s + λ a²/2)/β = s²/(2λβ) - (λ/(2β)) (a + s/λ)²`
(as an identity of exponentials). -/
theorem exp_neg_linear_add_quadratic_div_eq {lam β : ℝ} (hlam : lam ≠ 0) (hβ : β ≠ 0)
    (s a : ℝ) :
    Real.exp (-(a * s + lam / 2 * a ^ 2) / β) =
      Real.exp (-(lam / (2 * β)) * (a + s / lam) ^ 2) * Real.exp (s ^ 2 / (2 * lam * β)) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- `a ↦ exp(-(a s + λ a²/2)/β)` is integrable on `ℝ` for `λ > 0`, `β > 0`. -/
theorem integrable_exp_neg_linear_add_quadratic_div {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (s : ℝ) :
    Integrable (fun a : ℝ => Real.exp (-(a * s + lam / 2 * a ^ 2) / β)) := by
  have hb : 0 < lam / (2 * β) := by positivity
  simp_rw [exp_neg_linear_add_quadratic_div_eq hlam.ne' hβ.ne' s]
  exact ((integrable_exp_neg_mul_sq hb).comp_add_right (s / lam)).mul_const _

/-- The scalar completion-of-the-square identity:
`∫ exp(-(a s + λ a²/2)/β) da = √(2πβ/λ) e^{s²/(2λβ)}` for `λ > 0`, `β > 0`. -/
@[blueprint "lem:gaussian-complete-square-integral"
  (statement := /-- For $\lambda > 0$, $\beta > 0$ and $s \in \mathbb{R}$,
  $\int_{\mathbb{R}} e^{-(a s + \lambda a^2/2)/\beta} \, da
    = \sqrt{2\pi\beta/\lambda} \, e^{s^2/(2\lambda\beta)}$. -/)]
theorem integral_exp_neg_linear_add_quadratic_div {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (s : ℝ) :
    ∫ a : ℝ, Real.exp (-(a * s + lam / 2 * a ^ 2) / β) =
      √(2 * π * β / lam) * Real.exp (s ^ 2 / (2 * lam * β)) := by
  /-- Step 1: complete the square and pull out the constant. -/
  simp_rw [exp_neg_linear_add_quadratic_div_eq hlam.ne' hβ.ne' s]
  rw [integral_mul_const]
  congr 1
  /-- Step 2: translation invariance of Lebesgue measure and `integral_gaussian`. -/
  have htr := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => Real.exp (-(lam / (2 * β)) * y ^ 2)) (s / lam)
  rw [htr, integral_gaussian]
  congr 1
  field_simp

/-- **Completing the square**, as an identity of measures on `ℝ`: for `λ > 0`, `β > 0`,
`exp(-(a s + λ a²/2)/β) da = √(2πβ/λ) e^{s²/(2λβ)} 𝒩(-s/λ, β/λ)(da)`. -/
@[blueprint "lem:gaussian-complete-square"
  (statement := /-- For $\lambda > 0$, $\beta > 0$ and $s \in \mathbb{R}$, as measures on
  $\mathbb{R}$,
  $e^{-(a s + \lambda a^2/2)/\beta} \, da
    = \sqrt{2\pi\beta/\lambda} \, e^{s^2/(2\lambda\beta)} \,
      \mathcal{N}(-s/\lambda, \beta/\lambda)(da)$. -/)]
theorem withDensity_exp_neg_linear_add_quadratic_div {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (s : ℝ) :
    volume.withDensity (fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * s + lam / 2 * a ^ 2) / β)))
      = ENNReal.ofReal (√(2 * π * β / lam) * Real.exp (s ^ 2 / (2 * lam * β))) •
        gaussianReal (-s / lam) (β / lam).toNNReal := by
  /-- Step 1: the variance `β/λ` is positive, so `𝒩(-s/λ, β/λ)` has the Gaussian density. -/
  have hw : (β / lam).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hwc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  rw [gaussianReal_of_var_ne_zero _ hw, ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  ext a
  /-- Step 2: compare the densities pointwise. -/
  simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gaussianPDFReal, hwc]
  have h1 : 2 * π * (β / lam) = 2 * π * β / lam := by ring
  have hs : 0 < √(2 * π * β / lam) := Real.sqrt_pos.mpr (by positivity)
  rw [h1, mul_mul_mul_comm, mul_inv_cancel₀ hs.ne', one_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-! ### Completing the square under a Gaussian marginal -/

/-- Completing the square under `𝒩(0, β/λ)`: for `c ∈ ℝ`,
`e^{−a c/β} 𝒩(0, β/λ)(da) = e^{c²/(2λβ)} 𝒩(−c/λ, β/λ)(da)` as measures on `ℝ`. -/
@[blueprint "lem:gaussian-tilt-complete-square"
  (statement := /-- For $\lambda,\beta>0$ and $c\in\R$, as measures on $\R$,
    $e^{-ac/\beta}\,\calN(0,\beta/\lambda)(\dd a)
    =e^{c^2/(2\lambda\beta)}\,\calN(-c/\lambda,\beta/\lambda)(\dd a)$. -/)]
theorem gaussianReal_withDensity_exp_neg_mul {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (c : ℝ) :
    (gaussianReal 0 (β / lam).toNNReal).withDensity
        (fun a => ENNReal.ofReal (Real.exp (-(a * c) / β))) =
      ENNReal.ofReal (Real.exp (c ^ 2 / (2 * lam * β))) •
        gaussianReal (-c / lam) (β / lam).toNNReal := by
  have hv : (β / lam).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  have hD : Measurable fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * c) / β)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ hv, ← withDensity_mul _ (measurable_gaussianPDF _ _) hD]
  /-- Step 1: the product of the densities is `(√(2πβ/λ))⁻¹ e^{−(a c + λ a²/2)/β}`. -/
  have hs2 : 0 < √(2 * π * β / lam) := Real.sqrt_pos.mpr (by positivity)
  have hfun : gaussianPDF 0 (β / lam).toNNReal *
      (fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * c) / β))) =
      ENNReal.ofReal (√(2 * π * β / lam))⁻¹ •
        fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * c + lam / 2 * a ^ 2) / β)) := by
    funext a
    simp only [Pi.mul_apply, Pi.smul_apply, gaussianPDF, gaussianPDFReal, hvc, smul_eq_mul,
      sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : 2 * π * (β / lam) = 2 * π * β / lam := by ring
    rw [h1, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  /-- Step 2: `lem:gaussian-complete-square` and the cancellation of the constants. -/
  rw [hfun, withDensity_smul _ (by fun_prop),
    withDensity_exp_neg_linear_add_quadratic_div hlam hβ c, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← mul_assoc, inv_mul_cancel₀ hs2.ne', one_mul]

/-! ### The density of a shifted Gaussian -/

/-- The density of `𝒩(m, v)` with respect to `𝒩(m', v)`:
`𝒩(m, v) = exp((a(m − m') − (m² − m'²)/2)/v) 𝒩(m', v)(da)`. -/
@[blueprint "lem:gaussian-shift-density"
  (statement := /-- For $v>0$ and $m,m'\in\R$, as measures on $\R$,
    $\calN(m,v)(\dd a)=\exp\Bigl(\frac{a(m-m')-(m^2-m'{}^2)/2}{v}\Bigr)\calN(m',v)(\dd a)$. -/)]
theorem gaussianReal_withDensity_exp_shift {v : ℝ≥0} (hv : v ≠ 0) (m m' : ℝ) :
    (gaussianReal m' v).withDensity
        (fun a => ENNReal.ofReal (Real.exp ((a * (m - m') - (m ^ 2 - m' ^ 2) / 2) / v))) =
      gaussianReal m v := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne (NNReal.coe_nonneg v) (by exact_mod_cast hv.symm)
  have hD : Measurable fun a : ℝ =>
      ENNReal.ofReal (Real.exp ((a * (m - m') - (m ^ 2 - m' ^ 2) / 2) / v)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hD]
  congr 1
  funext a
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

end ProbabilityTheory
