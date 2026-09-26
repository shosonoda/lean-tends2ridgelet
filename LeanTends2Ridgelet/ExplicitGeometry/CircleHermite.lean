import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Circle
import LeanTends2Ridgelet.ToMathlib.HermiteExpansion
import LeanTends2Ridgelet.ToMathlib.Tanh

/-!
# Hermite tools for the explicit geometry on the circle

The Gaussian tools behind the Hermite expansion of the kernel on the circle
(`lem:hermite-kernel`, `thm:sphere` (i)–(ii), `lem:erf-hermite`, `prop:eigen-decay` in
`ExplicitGeometry/Circle`):

* the pair of normalized pre-activations `((⟪w, x⟫ − b)/s, (⟪w, x'⟫ − b)/s)` under the hidden
  law `ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` is the correlated standard Gaussian pair
  `corrGaussian ρ` with `ρ = (σ_w² ⟪x, x'⟫ + σ_b²)/s²` for unit vectors `x, x'`
  (`hiddenLaw_map_preactivationPair`, by characteristic functions);
* Gaussian integration by parts against the Hermite polynomials for bounded `C¹` functions with
  bounded derivative, `∫ f He_{n+1} dγ = ∫ f' He_n dγ`
  (`integral_mul_hermiteR_succ_eq_integral_deriv`), and its iteration
  `∫ f He_{n+m} dγ = ∫ f^{(m)} He_n dγ`;
* the Gaussian integral `∫ e^{−b y²} He_n(y) dγ` (`integral_hermiteR_mul_exp_neg_mul_sq`),
  which gives the Hermite coefficients of `erf`;
* the Fourier coefficients of the powers of the cosine,
  `∫ cos^n φ cos(ℓφ) τ(dφ) = 2^{−n} C(n, (n − |ℓ|)/2)` for `n ≥ |ℓ|`, `n ≡ ℓ (mod 2)`, and `0`
  otherwise (`integral_cosMode_pow_mul_cosMode`).
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory Real Complex Filter Topology
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

attribute [fun_prop] continuous_cosMode continuous_sinMode

/-! ### The normalized pre-activation pair is a correlated Gaussian pair -/

section Preactivation

/-- The pair of normalized pre-activations `((⟪w, x⟫ − b)/s, (⟪w, x'⟫ − b)/s)`. -/
def preactivationPair (x x' : ℂ) (s : ℝ) (z : ℂ × ℝ) : ℝ × ℝ :=
  ((⟪z.1, x⟫ - z.2) / s, (⟪z.1, x'⟫ - z.2) / s)

theorem measurable_preactivationPair (x x' : ℂ) (s : ℝ) :
    Measurable (preactivationPair x x' s) := by
  unfold preactivationPair
  fun_prop

/-- A continuous linear functional on `ℝ × ℝ` is `(u, v) ↦ α u + β v`. -/
theorem strongDual_prod_apply (L : StrongDual ℝ (ℝ × ℝ)) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have h : ((u, v) : ℝ × ℝ) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The characteristic function of the weight law `𝒩(0, σ_w² I₂)`. -/
theorem charFun_weightLaw (σw : ℝ) (v : ℂ) :
    charFun (weightLaw σw) v = Complex.exp (-((σw ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [weightLaw, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs]
  congr 1
  have h : (|σw| * ‖v‖) ^ 2 = σw ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
  rw [← Complex.ofReal_pow, h]

/-- **The pre-activation pair is a correlated Gaussian pair.** For unit vectors `x, x'` and
`s = √(σ_w² + σ_b²) > 0`, the law of `((⟪w, x⟫ − b)/s, (⟪w, x'⟫ − b)/s)` under
`ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` is the standard Gaussian pair with correlation
`ρ = (σ_w² ⟪x, x'⟫ + σ_b²)/s²` (both sides are centered Gaussian vectors with the same
covariance; compared through their characteristic functions). -/
@[blueprint "lem:preactivation-corr-gaussian"
  (statement := /-- For $\|x\|=\|x'\|=1$ and $s^2=\sigma_w^2+\sigma_b^2>0$, the pair
    $U=(w\cdot x-b)/s$, $U'=(w\cdot x'-b)/s$ is, under
    $\nu_0=\calN(0,\sigma_w^2I_2)\otimes\calN(0,\sigma_b^2)$, a standard Gaussian pair with
    correlation $\rho=(\sigma_w^2\,x\cdot x'+\sigma_b^2)/s^2$. (Both are centered Gaussian
    vectors with unit variances and covariance $\rho$; compare the characteristic
    functions.) -/)]
theorem hiddenLaw_map_preactivationPair (σw σb : ℝ) (hs : 0 < σw ^ 2 + σb ^ 2) {x x' : ℂ}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) :
    (hiddenLaw σw σb).map (preactivationPair x x' (totalScale σw σb)) =
      corrGaussian ((σw ^ 2 * ⟪x, x'⟫ + σb ^ 2) / (σw ^ 2 + σb ^ 2)) := by
  set s := totalScale σw σb with hs_def
  set ρ := (σw ^ 2 * ⟪x, x'⟫ + σb ^ 2) / (σw ^ 2 + σb ^ 2) with hρ_def
  have hs2 : s ^ 2 = σw ^ 2 + σb ^ 2 := Real.sq_sqrt hs.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hs
  /-- `|ρ| ≤ 1` by Cauchy–Schwarz. -/
  have hxx' : |⟪x, x'⟫| ≤ 1 := by
    have := abs_real_inner_le_norm x x'
    rwa [hx, hx', mul_one] at this
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by
    have h1 : |ρ| ≤ 1 := by
      rw [hρ_def, abs_div, abs_of_pos hs, div_le_one hs]
      calc |σw ^ 2 * ⟪x, x'⟫ + σb ^ 2| ≤ |σw ^ 2 * ⟪x, x'⟫| + |σb ^ 2| := abs_add_le _ _
        _ = σw ^ 2 * |⟪x, x'⟫| + σb ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg σw),
            abs_of_nonneg (sq_nonneg σb)]
        _ ≤ σw ^ 2 * 1 + σb ^ 2 := by gcongr
        _ = σw ^ 2 + σb ^ 2 := by ring
    have := (sq_le_one_iff_abs_le_one ρ).2 h1
    linarith
  haveI : IsProbabilityMeasure ((hiddenLaw σw σb).map (preactivationPair x x' s)) :=
    Measure.isProbabilityMeasure_map (measurable_preactivationPair x x' s).aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  set α := L (1, 0) with hα
  set β := L (0, 1) with hβ
  /-- The left-hand side: `exp(−(σ_w² ‖(αx + βx')/s‖² + σ_b² ((α + β)/s)²)/2)`. -/
  have hL : charFunDual ((hiddenLaw σw σb).map (preactivationPair x x' s)) L =
      Complex.exp (-((σw ^ 2 * ‖(α / s) • x + (β / s) • x'‖ ^ 2 +
        σb ^ 2 * (-((α + β) / s)) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunDual_apply, integral_map (measurable_preactivationPair x x' s).aemeasurable
      (by fun_prop)]
    have he : ∀ z : ℂ × ℝ, Complex.exp ((L (preactivationPair x x' s z) : ℂ) * I) =
        Complex.exp ((⟪z.1, (α / s) • x + (β / s) • x'⟫ : ℂ) * I) *
          Complex.exp (((-((α + β) / s) : ℝ) : ℂ) * (z.2 : ℂ) * I) := by
      intro z
      rw [← Complex.exp_add]
      congr 1
      have : L (preactivationPair x x' s z) =
          ⟪z.1, (α / s) • x + (β / s) • x'⟫ + -((α + β) / s) * z.2 := by
        rw [preactivationPair, strongDual_prod_apply, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
        field_simp
        ring
      rw [this]
      push_cast
      ring
    simp_rw [he]
    rw [hiddenLaw, integral_prod_mul
      (fun w : ℂ => Complex.exp ((⟪w, (α / s) • x + (β / s) • x'⟫ : ℂ) * I))
      (fun b : ℝ => Complex.exp (((-((α + β) / s) : ℝ) : ℂ) * (b : ℂ) * I)), ← charFun_apply,
      charFun_weightLaw,
      ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    rw [show ((biasVariance σb : NNReal) : ℝ) = σb ^ 2 from rfl]
    push_cast
    ring
  /-- The right-hand side: `exp(−((α + βρ)² + β²(1 − ρ²))/2)`. -/
  have hR : charFunDual (corrGaussian ρ) L =
      Complex.exp (-(((α + β * ρ) ^ 2 + (β * √(1 - ρ ^ 2)) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunDual_apply, corrGaussian, integral_map (measurable_corrGaussianMap ρ).aemeasurable
      (by fun_prop)]
    have he : ∀ p : ℝ × ℝ, Complex.exp ((L (corrGaussianMap ρ p) : ℂ) * I) =
        Complex.exp (((α + β * ρ : ℝ) : ℂ) * (p.1 : ℂ) * I) *
          Complex.exp (((β * √(1 - ρ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ) * I) := by
      intro p
      rw [← Complex.exp_add]
      congr 1
      have : L (corrGaussianMap ρ p) = (α + β * ρ) * p.1 + (β * √(1 - ρ ^ 2)) * p.2 := by
        rw [corrGaussianMap, strongDual_prod_apply]
        ring
      rw [this]
      push_cast
      ring
    simp_rw [he]
    rw [integral_prod_mul (fun u : ℝ => Complex.exp (((α + β * ρ : ℝ) : ℂ) * (u : ℂ) * I))
      (fun v : ℝ => Complex.exp (((β * √(1 - ρ ^ 2) : ℝ) : ℂ) * (v : ℂ) * I)),
      ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  /-- The covariances agree: `σ_w² ‖αx + βx'‖²/s² + σ_b² (α + β)²/s² = α² + 2αβρ + β²`. -/
  have key : σw ^ 2 * ‖(α / s) • x + (β / s) • x'‖ ^ 2 + σb ^ 2 * (-((α + β) / s)) ^ 2 =
      (α + β * ρ) ^ 2 + (β * √(1 - ρ ^ 2)) ^ 2 := by
    have hnorm : ‖(α / s) • x + (β / s) • x'‖ ^ 2 =
      (α / s) ^ 2 + 2 * ((α / s) * (β / s) * ⟪x, x'⟫) + (β / s) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hx, hx', mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hnorm, mul_pow, Real.sq_sqrt hρ2]
    have hρ' : ρ * (σw ^ 2 + σb ^ 2) = σw ^ 2 * ⟪x, x'⟫ + σb ^ 2 := by
      rw [hρ_def, div_mul_cancel₀ _ hs.ne']
    rw [← hs2] at hρ'
    clear_value ρ s
    have hs0 : s ≠ 0 := hspos.ne'
    have h1 : σw ^ 2 * ((α / s) ^ 2 + 2 * (α / s * (β / s) * ⟪x, x'⟫) + (β / s) ^ 2) +
        σb ^ 2 * (-((α + β) / s)) ^ 2 =
        (σw ^ 2 * (α ^ 2 + 2 * α * β * ⟪x, x'⟫ + β ^ 2) + σb ^ 2 * (α + β) ^ 2) / s ^ 2 := by
      field_simp
    rw [h1, div_eq_iff (pow_ne_zero 2 hs0)]
    linear_combination (-(α ^ 2 + β ^ 2)) * hs2 + (-2 * α * β) * hρ'
  rw [hL, hR, key]

end Preactivation

/-! ### The Hermite expansion of the kernel on the circle -/

section KernelExpansion

/-- `|(σ_w² t + σ_b²)/(σ_w² + σ_b²)| ≤ 1` for `|t| ≤ 1`. -/
theorem abs_corr_le_one (σw σb : ℝ) (hs : 0 < σw ^ 2 + σb ^ 2) {t : ℝ} (ht : |t| ≤ 1) :
    |(σw ^ 2 * t + σb ^ 2) / (σw ^ 2 + σb ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  calc |σw ^ 2 * t + σb ^ 2| ≤ |σw ^ 2 * t| + |σb ^ 2| := abs_add_le _ _
    _ = σw ^ 2 * |t| + σb ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg σw), abs_of_nonneg (sq_nonneg σb)]
    _ ≤ σw ^ 2 * 1 + σb ^ 2 := by gcongr
    _ = σw ^ 2 + σb ^ 2 := by ring

/-- The paper's Hermite coefficients `a_k(s) = 𝔼[σ(sG) h_k(G)]` are the coefficients
`gaussianHermiteCoeff` of `σ(s·)` on the normalized Hermite basis. -/
theorem hermiteCoeff_eq_gaussianHermiteCoeff (σ : ℝ → ℝ) (s : ℝ) (k : ℕ) :
    hermiteCoeff σ s k = gaussianHermiteCoeff (fun g => σ (s * g)) k := by
  unfold hermiteCoeff gaussianHermiteCoeff normalizedHermite
  rw [← integral_div]
  congr 1
  funext g
  ring

/-- A bounded measurable activation, rescaled, is in `L²(γ)`. -/
theorem memLp_two_activation_scaled {σ : ℝ → ℝ} (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1)
    (s : ℝ) : MemLp (fun g => σ (s * g)) 2 (gaussianReal 0 1) :=
  MemLp.of_bound (hσ.comp (measurable_const_mul s)).aestronglyMeasurable 1
    (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hσ1 _)

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- **`lem:hermite-kernel` on the circle.** For `s² = σ_w² + σ_b² > 0`,
`k_{ν₀}(x(θ), x(θ')) = ∑_k a_k(s)² ρ^k = κ_s(ρ)` with `ρ = (σ_w² ⟪x(θ), x(θ')⟫ + σ_b²)/s²`. -/
@[blueprint "lem:hermite-kernel-circle"
  (statement := /-- For $s^2=\sigma_w^2+\sigma_b^2>0$ and $\theta,\theta'\in S^1$,
    $k_{\nu_0}(x(\theta),x(\theta'))=\sum_{k\ge0}a_k(s)^2\rho^k=\kappa_s(\rho)$ with
    $\rho=(\sigma_w^2\,x(\theta)\cdot x(\theta')+\sigma_b^2)/s^2$: the pre-activations
    $U=(w\cdot x(\theta)-b)/s$, $U'=(w\cdot x(\theta')-b)/s$ form a standard Gaussian pair with
    correlation $\rho$ (Lemma~\ref{lem:preactivation-corr-gaussian}) and
    $\E[\phi(U)\phi(U')]=\sum_ka_k(\phi)^2\rho^k$ for $\phi=\sigma(s\cdot)\in L^2(\gamma)$
    (Lemma~\ref{lem:hermite-kernel-general}). -/)]
theorem kernelFun_circleFeature_eq_dualActivation (hs : 0 < σw ^ 2 + σb ^ 2)
    (θ θ' : AddCircle (2 * π)) :
    kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) θ θ' =
      dualActivation σ (totalScale σw σb)
        ((σw ^ 2 * ⟪circlePoint θ, circlePoint θ'⟫ + σb ^ 2) / (σw ^ 2 + σb ^ 2)) := by
  have hspos : 0 < totalScale σw σb := Real.sqrt_pos.mpr hs
  have hf := memLp_two_activation_scaled hσ hσ1 (totalScale σw σb)
  have hρ : |(σw ^ 2 * ⟪circlePoint θ, circlePoint θ'⟫ + σb ^ 2) / (σw ^ 2 + σb ^ 2)| ≤ 1 := by
    refine abs_corr_le_one σw σb hs ?_
    have := abs_real_inner_le_norm (circlePoint θ) (circlePoint θ')
    rwa [norm_circlePoint, norm_circlePoint, mul_one] at this
  unfold kernelFun dualActivation
  simp_rw [hermiteCoeff_eq_gaussianHermiteCoeff]
  rw [← integral_corrGaussian_self_eq_tsum hρ hf,
    ← hiddenLaw_map_preactivationPair σw σb hs (norm_circlePoint θ) (norm_circlePoint θ'),
    integral_map (f := fun p : ℝ × ℝ => σ (totalScale σw σb * p.1) * σ (totalScale σw σb * p.2))
      (measurable_preactivationPair _ _ _).aemeasurable
      (((hσ.comp (measurable_const_mul _)).comp measurable_fst).mul
        ((hσ.comp (measurable_const_mul _)).comp measurable_snd)).aestronglyMeasurable]
  congr 1
  funext z
  simp only [circleFeature_apply, preactivationPair, mul_div_cancel₀ _ hspos.ne']

end KernelExpansion

/-! ### Gaussian integration by parts against the Hermite polynomials -/

section GaussianIBP

open Polynomial

/-- The standard Gaussian density `φ(y) = (2π)^{-1/2} e^{-y²/2}` satisfies `φ' = −y φ`. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (y : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-y * gaussianPDFReal 0 1 y) y := by
  have h : gaussianPDFReal 0 1 = fun x => (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
      Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := gaussianPDFReal_def 0 1
  rw [h]
  have hd : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
      (-(2 * (y - 0) ^ 1 * 1) / (2 * ((1 : NNReal) : ℝ))) y :=
    (((hasDerivAt_id y).sub_const 0).pow 2).neg.div_const _
  have := (hd.exp).const_mul (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹
  refine this.congr_deriv ?_
  simp only [NNReal.coe_one, mul_one, sub_zero, pow_one]
  ring

/-- Integrability against the Gaussian measure is integrability of the product with the density
against Lebesgue measure. -/
theorem integrable_gaussianReal_iff_mul_pdf (g : ℝ → ℝ) :
    Integrable g (gaussianReal 0 1) ↔
      Integrable (fun y => g y * gaussianPDFReal 0 1 y) volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]

/-- `∫ g dγ = ∫ g(y) φ(y) dy`. -/
theorem integral_gaussianReal_eq_integral_mul_pdf (g : ℝ → ℝ) :
    ∫ y, g y ∂gaussianReal 0 1 = ∫ y, g y * gaussianPDFReal 0 1 y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm]

/-- **Gaussian integration by parts against the Hermite polynomials**, for a `C¹` function
`f` with `f` and `f'` bounded: `∫ f He_{n+1} dγ = ∫ f' He_n dγ`. -/
@[blueprint "lem:gaussian-ibp-hermite"
  (statement := /-- For $f\in C^1(\R)$ with $f$ and $f'$ bounded and every $n\ge0$,
    $\int f\,He_{n+1}\,\dd\gamma=\int f'\,He_n\,\dd\gamma$: since
    $He_{n+1}=XHe_n-He_n'$ and $(He_n\gamma)'=(He_n'-XHe_n)\gamma$, this is the integration by
    parts $\int f\,(XHe_n-He_n')\gamma=\int f'He_n\gamma$ (the boundary terms vanish by the
    Gaussian decay). -/)]
theorem integral_mul_hermiteR_succ_eq_integral_deriv {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) {M M' : ℝ} (hfb : ∀ y, |f y| ≤ M)
    (hf'b : ∀ y, |f' y| ≤ M') (n : ℕ) :
    ∫ y, f y * (hermiteR (n + 1)).eval y ∂gaussianReal 0 1 =
      ∫ y, f' y * (hermiteR n).eval y ∂gaussianReal 0 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf'm : Measurable f' := by
    have : f' = deriv f := funext fun y => (hf y).deriv.symm
    rw [this]
    exact measurable_deriv f
  have hfm : Measurable f := hfc.measurable
  /-- Integrability of `f P φ` and `f' P φ` for polynomials `P`. -/
  have hint : ∀ (g : ℝ → ℝ) (Mg : ℝ), Measurable g → (∀ y, |g y| ≤ Mg) → ∀ P : ℝ[X],
      Integrable (fun y => g y * (P.eval y * gaussianPDFReal 0 1 y)) volume := by
    intro g Mg hg hgb P
    have hP := (integrable_gaussianReal_iff_mul_pdf (fun y => P.eval y)).1
      (integrable_gaussianReal_eval P)
    exact hP.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hgb y)
  set u : ℝ → ℝ := fun y => f y * (hermiteR n).eval y with hu_def
  set u' : ℝ → ℝ := fun y => f' y * (hermiteR n).eval y +
    f y * (derivative (hermiteR n)).eval y with hu'_def
  set v : ℝ → ℝ := gaussianPDFReal 0 1 with hv_def
  set v' : ℝ → ℝ := fun y => -y * gaussianPDFReal 0 1 y with hv'_def
  have hu : ∀ y, HasDerivAt u (u' y) y := fun y =>
    (hf y).mul ((hermiteR n).hasDerivAt y)
  have hv : ∀ y, HasDerivAt v (v' y) y := fun y => hasDerivAt_gaussianPDFReal_zero_one y
  /-- The integration by parts on the line: `∫ u v' = −∫ u' v`. -/
  have hibp : ∫ y, u y * v' y = -∫ y, u' y * v y := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => hu y) (fun y _ => hv y)
      ?_ ?_ ?_
    · have := hint f M hfm hfb (-(X * hermiteR n))
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only [hu_def, hv'_def, Pi.mul_apply, eval_neg, eval_mul, eval_X]
      ring
    · have h1 := hint f' M' hf'm hf'b (hermiteR n)
      have h2 := hint f M hfm hfb (derivative (hermiteR n))
      refine (h1.add h2).congr (ae_of_all _ fun y => ?_)
      simp only [hu'_def, hv_def, Pi.mul_apply, Pi.add_apply]
      ring
    · have := hint f M hfm hfb (hermiteR n)
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only [hu_def, hv_def, Pi.mul_apply]
      ring
  /-- Translate back to Gaussian integrals: `∫ f X He_n dγ = ∫ f' He_n dγ + ∫ f He_n' dγ`. -/
  have hX : ∫ y, f y * (X * hermiteR n).eval y ∂gaussianReal 0 1 =
      (∫ y, f' y * (hermiteR n).eval y ∂gaussianReal 0 1) +
        ∫ y, f y * (derivative (hermiteR n)).eval y ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_mul_pdf, integral_gaussianReal_eq_integral_mul_pdf,
      integral_gaussianReal_eq_integral_mul_pdf, ← integral_add
        ((hint f' M' hf'm hf'b (hermiteR n)).congr (ae_of_all _ fun y => by ring))
        ((hint f M hfm hfb (derivative (hermiteR n))).congr (ae_of_all _ fun y => by ring))]
    have e1 : (fun y => f y * (X * hermiteR n).eval y * gaussianPDFReal 0 1 y) =
        fun y => -(u y * v' y) := by
      funext y; simp only [hu_def, hv'_def, eval_mul, eval_X]; ring
    have e2 : (fun y => f' y * (hermiteR n).eval y * gaussianPDFReal 0 1 y +
        f y * (derivative (hermiteR n)).eval y * gaussianPDFReal 0 1 y) =
        fun y => u' y * v y := by
      funext y; simp only [hu'_def, hv_def]; ring
    rw [e1, e2, integral_neg, hibp, neg_neg]
  have hsplit : ∫ y, f y * (hermiteR (n + 1)).eval y ∂gaussianReal 0 1 =
      (∫ y, f y * (X * hermiteR n).eval y ∂gaussianReal 0 1) -
        ∫ y, f y * (derivative (hermiteR n)).eval y ∂gaussianReal 0 1 := by
    rw [← integral_sub]
    · congr 1
      funext y
      rw [hermiteR_succ]
      simp only [eval_sub]
      ring
    · exact ((integrable_gaussianReal_iff_mul_pdf _).2
        ((hint f M hfm hfb (X * hermiteR n)).congr (ae_of_all _ fun y => by ring)))
    · exact ((integrable_gaussianReal_iff_mul_pdf _).2
        ((hint f M hfm hfb (derivative (hermiteR n))).congr (ae_of_all _ fun y => by ring)))
  rw [hsplit, hX]
  ring

/-- **Iterated Gaussian integration by parts.** For a smooth `f` with all derivatives bounded,
`∫ f He_{n+m} dγ = ∫ f^{(m)} He_n dγ`. -/
theorem integral_mul_hermiteR_add_eq_integral_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ i, ∃ M, ∀ y, |iteratedDeriv i f y| ≤ M) (n m : ℕ) :
    ∫ y, f y * (hermiteR (n + m)).eval y ∂gaussianReal 0 1 =
      ∫ y, iteratedDeriv m f y * (hermiteR n).eval y ∂gaussianReal 0 1 := by
  induction m generalizing n with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [show n + (m + 1) = (n + 1) + m by ring, ih (n + 1)]
    obtain ⟨M, hM⟩ := hb m
    obtain ⟨M', hM'⟩ := hb (m + 1)
    have hdiff : Differentiable ℝ (iteratedDeriv m f) :=
      hf.differentiable_iteratedDeriv m (by exact_mod_cast ENat.coe_lt_top m)
    have hd : ∀ y, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f y) y := fun y => by
      rw [iteratedDeriv_succ]
      exact (hdiff y).hasDerivAt
    exact integral_mul_hermiteR_succ_eq_integral_deriv hd hM hM' n

/-- The Hermite coefficients of a smooth function with bounded derivatives:
`a_{n+m}(f) = a_n(f^{(m)}) √(n!/(n+m)!)`. -/
theorem gaussianHermiteCoeff_add_eq_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ i, ∃ M, ∀ y, |iteratedDeriv i f y| ≤ M) (n m : ℕ) :
    gaussianHermiteCoeff f (n + m) =
      gaussianHermiteCoeff (iteratedDeriv m f) n *
        (√(n.factorial : ℝ) / √((n + m).factorial : ℝ)) := by
  unfold gaussianHermiteCoeff
  rw [integral_mul_hermiteR_add_eq_integral_iteratedDeriv hf hb n m]
  have h : (0 : ℝ) < √(n.factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- `a_{n+m}(f)² ≤ a_n(f^{(m)})² / (n + 1)^m`. -/
theorem gaussianHermiteCoeff_add_sq_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ i, ∃ M, ∀ y, |iteratedDeriv i f y| ≤ M) (n m : ℕ) :
    gaussianHermiteCoeff f (n + m) ^ 2 ≤
      gaussianHermiteCoeff (iteratedDeriv m f) n ^ 2 / ((n : ℝ) + 1) ^ m := by
  rw [gaussianHermiteCoeff_add_eq_iteratedDeriv hf hb n m, mul_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hpos : (0 : ℝ) < ((n + m).factorial : ℝ) := by positivity
  have hfrac : ((n.factorial : ℝ) / ((n + m).factorial : ℝ)) ≤ 1 / ((n : ℝ) + 1) ^ m := by
    rw [div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial
  calc gaussianHermiteCoeff (iteratedDeriv m f) n ^ 2 *
        ((n.factorial : ℝ) / ((n + m).factorial : ℝ))
      ≤ gaussianHermiteCoeff (iteratedDeriv m f) n ^ 2 * (1 / ((n : ℝ) + 1) ^ m) :=
        mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
    _ = gaussianHermiteCoeff (iteratedDeriv m f) n ^ 2 / ((n : ℝ) + 1) ^ m := by ring

end GaussianIBP

/-! ### The Gaussian integral of `e^{−b y²} He_n(y)` -/

section HermiteExp

open Polynomial

/-- The density identity `φ₁(y) e^{−b y²} = √v φ_v(y)` with `v = (1 + 2b)⁻¹`. -/
theorem gaussianPDFReal_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 ≤ b) {v : NNReal}
    (hv : (v : ℝ) = (1 + 2 * b)⁻¹) (y : ℝ) :
    gaussianPDFReal 0 1 y * Real.exp (-b * y ^ 2) = √(1 + 2 * b)⁻¹ * gaussianPDFReal 0 v y := by
  have h1 : (0 : ℝ) < 1 + 2 * b := by positivity
  have h2 : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have h3 : (0 : ℝ) < √(1 + 2 * b) := Real.sqrt_pos.mpr h1
  simp only [gaussianPDFReal, hv, NNReal.coe_one, sub_zero, mul_one]
  have hexp : Real.exp (-y ^ 2 / 2) * Real.exp (-b * y ^ 2) =
      Real.exp (-y ^ 2 / (2 * (1 + 2 * b)⁻¹)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [Real.sqrt_mul (by positivity) ((1 + 2 * b)⁻¹), Real.sqrt_inv, mul_assoc, hexp]
  field_simp

/-- `∫ g(y) e^{−b y²} dγ = √v ∫ g(√v y) dγ` with `v = (1 + 2b)⁻¹`, for measurable `g`. -/
theorem integral_mul_exp_neg_mul_sq_gaussianReal {b : ℝ} (hb : 0 ≤ b) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ y, g y * Real.exp (-b * y ^ 2) ∂gaussianReal 0 1 =
      √(1 + 2 * b)⁻¹ * ∫ y, g (√(1 + 2 * b)⁻¹ * y) ∂gaussianReal 0 1 := by
  set v : NNReal := ⟨(1 + 2 * b)⁻¹, by positivity⟩ with hv
  have hvc : (v : ℝ) = (1 + 2 * b)⁻¹ := rfl
  have hv0 : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hvc]
    exact inv_ne_zero (by positivity)
  /-- Step 1: `∫ g e^{−b y²} dγ = √v ∫ g d𝒩(0, v)`. -/
  have h1 : ∫ y, g y * Real.exp (-b * y ^ 2) ∂gaussianReal 0 1 =
      √(1 + 2 * b)⁻¹ * ∫ y, g y ∂gaussianReal 0 v := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul hv0, ← integral_const_mul]
    congr 1
    funext y
    simp only [smul_eq_mul]
    rw [show gaussianPDFReal 0 1 y * (g y * Real.exp (-b * y ^ 2)) =
      g y * (gaussianPDFReal 0 1 y * Real.exp (-b * y ^ 2)) by ring,
      gaussianPDFReal_mul_exp_neg_mul_sq hb hvc y]
    ring
  /-- Step 2: `𝒩(0, v)` is the image of `γ` under `y ↦ √v y`. -/
  have h2 : gaussianReal 0 v = (gaussianReal 0 1).map (fun y => √(1 + 2 * b)⁻¹ * y) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mk, mul_one, hvc]
    rw [Real.sq_sqrt (by positivity)]
  rw [h1, h2, integral_map (φ := fun y : ℝ => √(1 + 2 * b)⁻¹ * y) (μ := gaussianReal 0 1)
    (by fun_prop) hg.aestronglyMeasurable]

/-- `∫ He_n(c y) dγ(y) = (√(1 − c²))^n He_n(0)` for `|c| ≤ 1`. -/
theorem integral_hermiteR_const_mul {c : ℝ} (hc : c ^ 2 ≤ 1) (n : ℕ) :
    ∫ y, (hermiteR n).eval (c * y) ∂gaussianReal 0 1 = √(1 - c ^ 2) ^ n * (hermiteR n).eval 0 := by
  have h := integral_gaussianReal_hermiteR_affine n (ρ := √(1 - c ^ 2)) (c := c)
    (by rw [Real.sq_sqrt (by linarith)]; ring) 0
  simpa only [mul_zero, zero_add] using h

/-- **The Gaussian integral of `e^{−b y²} He_n(y)`**: with `v = (1 + 2b)⁻¹`,
`∫ He_n(y) e^{−b y²} dγ = √v (√(1 − v))^n He_n(0)`. -/
@[blueprint "lem:hermite-exp-neg-sq"
  (statement := /-- For $b\ge0$ and $v=(1+2b)^{-1}$,
    $\int He_n(y)e^{-by^2}\,\gamma(\dd y)=\sqrt v\,(1-v)^{n/2}He_n(0)$: the density
    $\gamma(y)e^{-by^2}$ is $\sqrt v$ times the density of $\calN(0,v)$, and
    $\E[He_n(\sqrt vG)]=(1-v)^{n/2}He_n(0)$ by the Gaussian smoothing identity. -/)]
theorem integral_hermiteR_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∫ y, (hermiteR n).eval y * Real.exp (-b * y ^ 2) ∂gaussianReal 0 1 =
      √(1 + 2 * b)⁻¹ * (√(1 - (1 + 2 * b)⁻¹) ^ n * (hermiteR n).eval 0) := by
  rw [integral_mul_exp_neg_mul_sq_gaussianReal hb (by fun_prop)]
  congr 1
  have h1 : (0 : ℝ) < 1 + 2 * b := by positivity
  have hc : (√(1 + 2 * b)⁻¹) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  rw [integral_hermiteR_const_mul hc, Real.sq_sqrt (by positivity)]

/-- `He_{2j}(0) = (−1)^j (2j − 1)‼`. -/
theorem hermiteR_eval_zero_even (j : ℕ) :
    (hermiteR (2 * j)).eval 0 = (-1) ^ j * ((2 * j - 1).doubleFactorial : ℝ) := by
  rw [← coeff_zero_eq_eval_zero, hermiteR, coeff_map]
  have h := coeff_hermite_explicit j 0
  rw [add_zero] at h
  rw [h]
  simp

/-- `He_{2j+1}(0) = 0`. -/
theorem hermiteR_eval_zero_odd (j : ℕ) : (hermiteR (2 * j + 1)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, hermiteR, coeff_map, coeff_hermite_of_odd_add (by simp)]
  simp

/-- `(2j)! = 2^j j! (2j − 1)‼`. -/
theorem factorial_two_mul_eq (j : ℕ) :
    (2 * j).factorial = 2 ^ j * j.factorial * (2 * j - 1).doubleFactorial := by
  cases j with
  | zero => simp
  | succ k =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [e] at h
    rw [h, Nat.doubleFactorial_two_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

end HermiteExp

/-! ### Fourier coefficients of the powers of the cosine -/

section CosPow

theorem norm_fourier_eq_one (k : ℤ) (φ : AddCircle (2 * π)) : ‖fourier k φ‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem integrable_fourier_circle (k : ℤ) :
    Integrable (fun φ => fourier k φ) circleMeasure :=
  Integrable.of_bound (fourier k).continuous.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun φ => (norm_fourier_eq_one k φ).le)

/-- `∫ e^{ikφ} τ(dφ) = δ_{k0}`. -/
theorem integral_fourier_circle (k : ℤ) :
    ∫ φ, fourier k φ ∂circleMeasure = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 2 * π) k) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [circleMeasure, h, Pi.single_apply]
  simp only [eq_comm]

theorem integrable_cosMode (k : ℤ) : Integrable (cosMode k) circleMeasure :=
  (memLp_cosMode k).integrable one_le_two

/-- `∫ cos(kφ) τ(dφ) = δ_{k0}`. -/
theorem integral_cosMode (k : ℤ) : ∫ φ, cosMode k φ ∂circleMeasure = if k = 0 then 1 else 0 := by
  unfold cosMode
  have h := integral_re (𝕜 := ℂ) (integrable_fourier_circle k)
  simp only [RCLike.re_to_complex] at h
  rw [h, integral_fourier_circle]
  split_ifs <;> simp

/-- The product-to-sum formula in the index:
`cos(mφ) cos(ℓφ) = (cos((m + ℓ)φ) + cos((m − ℓ)φ))/2`. -/
theorem cosMode_mul_cosMode (m ℓ : ℤ) (φ : AddCircle (2 * π)) :
    cosMode m φ * cosMode ℓ φ = (cosMode (m + ℓ) φ + cosMode (m - ℓ) φ) / 2 := by
  simp only [cosMode, fourier_add, sub_eq_add_neg, fourier_neg, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- `∫ cos(mφ) cos(ℓφ) τ(dφ) = (δ_{m+ℓ,0} + δ_{m−ℓ,0})/2`. -/
theorem integral_cosMode_mul_cosMode (m ℓ : ℤ) :
    ∫ φ, cosMode m φ * cosMode ℓ φ ∂circleMeasure =
      ((if m + ℓ = 0 then 1 else 0) + (if m - ℓ = 0 then 1 else 0)) / 2 := by
  simp_rw [cosMode_mul_cosMode]
  rw [integral_div, integral_add (integrable_cosMode _) (integrable_cosMode _), integral_cosMode,
    integral_cosMode]

theorem fourier_one_pow (n : ℕ) (φ : AddCircle (2 * π)) :
    fourier 1 φ ^ n = fourier (n : ℤ) φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← fourier_add]
    norm_cast

/-- The binomial expansion `cos^n φ = 2^{−n} ∑_{i ≤ n} C(n, i) cos((2i − n)φ)`. -/
theorem cosMode_one_pow (n : ℕ) (φ : AddCircle (2 * π)) :
    cosMode 1 φ ^ n = (2 : ℝ)⁻¹ ^ n *
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * cosMode ((2 * i : ℤ) - n) φ := by
  set f := fourier 1 φ with hf
  have hre : ((cosMode 1 φ : ℝ) : ℂ) = (f + conj f) / 2 := by
    rw [cosMode, Complex.add_conj]
    push_cast
    ring
  have key : ((cosMode 1 φ ^ n : ℝ) : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) : ℂ) * fourier ((2 * i : ℤ) - n) φ := by
    rw [Complex.ofReal_pow, hre, div_pow, add_pow, Finset.sum_div]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← map_pow (starRingEnd ℂ) f (n - i), hf, fourier_one_pow, fourier_one_pow, ← fourier_neg,
      ← fourier_add]
    have e : (i : ℤ) + -((n - i : ℕ) : ℤ) = 2 * i - n := by
      rw [Nat.cast_sub hi']
      ring
    rw [e, div_eq_mul_inv, ← inv_pow]
    ring
  have := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at this
  simp only [Complex.re_ofReal_mul] at this
  exact this

/-- `∑_{i ≤ n} C(n, i) [2i = t] = C(n, t/2)` when `0 ≤ t ≤ 2n` is even, and `0` otherwise. -/
theorem sum_choose_mul_ite_two_mul_eq (n : ℕ) (t : ℤ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (if (2 * i : ℤ) = t then 1 else 0) =
      if 0 ≤ t ∧ t ≤ 2 * n ∧ t % 2 = 0 then (n.choose (t.toNat / 2) : ℝ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (t.toNat / 2)]
    · rw [if_pos (by omega), mul_one]
    · intro i _ hi
      rw [if_neg (by omega), mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.mpr (by omega)) h'
  · refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [if_neg (by omega), mul_zero]

/-- **The Fourier coefficients of the powers of the cosine**:
`∫ cos^n φ cos(ℓφ) τ(dφ) = 2^{−n} C(n, (n − |ℓ|)/2)` for `|ℓ| ≤ n`, `n ≡ ℓ (mod 2)`, and `0`
otherwise. -/
@[blueprint "lem:cos-pow-fourier"
  (statement := /-- $\frac1{2\pi}\int_0^{2\pi}\cos^n\phi\cos(\ell\phi)\dd\phi
    =2^{-n}\binom n{(n-|\ell|)/2}$ for $|\ell|\le n$, $n\equiv\ell\pmod 2$, and $0$ otherwise
    (binomial expansion of $\cos^n\phi=2^{-n}(e^{i\phi}+e^{-i\phi})^n$ and orthogonality). -/)]
theorem integral_cosMode_one_pow_mul_cosMode (n : ℕ) (ℓ : ℤ) :
    ∫ φ, cosMode 1 φ ^ n * cosMode ℓ φ ∂circleMeasure =
      if ℓ.natAbs ≤ n ∧ (n - ℓ.natAbs) % 2 = 0 then
        (2 : ℝ)⁻¹ ^ n * (n.choose ((n - ℓ.natAbs) / 2) : ℝ) else 0 := by
  simp_rw [cosMode_one_pow, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    ((integrable_cosMode _).const_mul _).mul_bdd (continuous_cosMode ℓ).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact abs_cosMode_le_one ℓ φ)]
  simp_rw [mul_assoc, integral_const_mul, integral_cosMode_mul_cosMode]
  have e1 : ∀ i : ℕ, ((2 * i : ℤ) - n + ℓ = 0) ↔ ((2 * i : ℤ) = n - ℓ) := fun i => by omega
  have e2 : ∀ i : ℕ, ((2 * i : ℤ) - n - ℓ = 0) ↔ ((2 * i : ℤ) = n + ℓ) := fun i => by omega
  simp_rw [e1, e2]
  simp_rw [show ∀ c a b : ℝ, c * ((a + b) / 2) = (c * a + c * b) / 2 from fun c a b => by ring]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_choose_mul_ite_two_mul_eq,
    sum_choose_mul_ite_two_mul_eq]
  by_cases hℓ : ℓ.natAbs ≤ n ∧ (n - ℓ.natAbs) % 2 = 0
  · rw [if_pos hℓ, if_pos (by omega), if_pos (by omega)]
    rcases le_or_gt 0 ℓ with h0 | h0
    · have h1 : (n - ℓ).toNat / 2 = (n - ℓ.natAbs) / 2 := by omega
      have h2 : (n + ℓ).toNat / 2 = n - (n - ℓ.natAbs) / 2 := by omega
      rw [h1, h2, Nat.choose_symm (by omega)]
      ring
    · have h1 : (n + ℓ).toNat / 2 = (n - ℓ.natAbs) / 2 := by omega
      have h2 : (n - ℓ).toNat / 2 = n - (n - ℓ.natAbs) / 2 := by omega
      rw [h1, h2, Nat.choose_symm (by omega)]
      ring
  · rw [if_neg hℓ, if_neg (by omega), if_neg (by omega)]
    simp

end CosPow

/-! ### The Mercer eigenvalues as series in the Hermite coefficients -/

section MercerSeries

/-- The Fourier coefficient `∫ cos^n φ cos(ℓφ) τ(dφ)` of `lem:cos-pow-fourier`, as a function. -/
def cosPowFourier (n : ℕ) (ℓ : ℤ) : ℝ :=
  if ℓ.natAbs ≤ n ∧ (n - ℓ.natAbs) % 2 = 0 then
    (2 : ℝ)⁻¹ ^ n * (n.choose ((n - ℓ.natAbs) / 2) : ℝ) else 0

theorem integral_cosMode_one_pow_mul_cosMode' (n : ℕ) (ℓ : ℤ) :
    ∫ φ, cosMode 1 φ ^ n * cosMode ℓ φ ∂circleMeasure = cosPowFourier n ℓ :=
  integral_cosMode_one_pow_mul_cosMode n ℓ

theorem cosPowFourier_nonneg (n : ℕ) (ℓ : ℤ) : 0 ≤ cosPowFourier n ℓ := by
  unfold cosPowFourier
  split_ifs <;> positivity

theorem cosPowFourier_eq_zero_of_lt {n : ℕ} {ℓ : ℤ} (h : n < ℓ.natAbs) :
    cosPowFourier n ℓ = 0 := by
  unfold cosPowFourier
  rw [if_neg (by omega)]

theorem cosPowFourier_natAbs (ℓ : ℤ) : cosPowFourier ℓ.natAbs ℓ = (2 : ℝ)⁻¹ ^ ℓ.natAbs := by
  unfold cosPowFourier
  rw [if_pos (by simp), Nat.sub_self, Nat.zero_div, Nat.choose_zero_right]
  simp

/-- Parseval: `∑_k a_k(s)² < ∞`. -/
theorem summable_hermiteCoeff_sq {σ : ℝ → ℝ} (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1)
    (s : ℝ) : Summable fun k => hermiteCoeff σ s k ^ 2 := by
  simp_rw [hermiteCoeff_eq_gaussianHermiteCoeff]
  exact (hasSum_gaussianHermiteCoeff_sq' (memLp_two_activation_scaled hσ hσ1 s)).summable

/-- `∑_k a_k(s)² = ∫ σ(sg)² dγ ≤ 1`. -/
theorem tsum_hermiteCoeff_sq_le_one {σ : ℝ → ℝ} (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1)
    (s : ℝ) : ∑' k, hermiteCoeff σ s k ^ 2 ≤ 1 := by
  simp_rw [hermiteCoeff_eq_gaussianHermiteCoeff]
  rw [(hasSum_gaussianHermiteCoeff_sq' (memLp_two_activation_scaled hσ hσ1 s)).tsum_eq]
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _) (integrable_const 1)
    (ae_of_all _ fun g => ?_)).trans (by simp)
  have := hσ1 (s * g)
  rw [sq_le_one_iff_abs_le_one]
  exact this

theorem summable_hermiteCoeff_sq_mul_pow {σ : ℝ → ℝ} (hσ : Measurable σ)
    (hσ1 : ∀ t, |σ t| ≤ 1) (s : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Summable fun k => hermiteCoeff σ s k ^ 2 * ρ ^ k :=
  Summable.of_norm_bounded (summable_hermiteCoeff_sq hσ hσ1 s) fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hρ)

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- The correlation `ρ(φ) = (σ_w² cos φ + σ_b²)/(σ_w² + σ_b²)` of the pre-activations at `x(φ)`
and `x(0)`. -/
def zonalCorr (φ : AddCircle (2 * π)) : ℝ :=
  (σw ^ 2 * cosMode 1 φ + σb ^ 2) / (σw ^ 2 + σb ^ 2)

theorem abs_zonalCorr_le_one (hs : 0 < σw ^ 2 + σb ^ 2) (φ : AddCircle (2 * π)) :
    |zonalCorr σw σb φ| ≤ 1 :=
  abs_corr_le_one σw σb hs (abs_cosMode_le_one 1 φ)

theorem continuous_zonalCorr : Continuous (zonalCorr σw σb) :=
  ((continuous_const.mul (continuous_cosMode 1)).add continuous_const).div_const _

theorem zonalCorr_eq (φ : AddCircle (2 * π)) :
    zonalCorr σw σb φ = σw ^ 2 / (σw ^ 2 + σb ^ 2) * cosMode 1 φ + σb ^ 2 / (σw ^ 2 + σb ^ 2) := by
  unfold zonalCorr
  ring

/-- `⟪x(φ), x(0)⟫ = cos φ`. -/
theorem inner_circlePoint_one (φ : AddCircle (2 * π)) : ⟪circlePoint φ, 1⟫ = cosMode 1 φ := by
  rw [Complex.inner, one_mul, Complex.conj_re, cosMode, fourier_one, circlePoint]

/-- `κ(φ) = ∑_k a_k(s)² ρ(φ)^k`. -/
theorem zonalKernel_eq_tsum (hs : 0 < σw ^ 2 + σb ^ 2) (φ : AddCircle (2 * π)) :
    zonalKernel σ hσ hσ1 σw σb φ =
      ∑' k, hermiteCoeff σ (totalScale σw σb) k ^ 2 * zonalCorr σw σb φ ^ k := by
  unfold zonalKernel
  rw [kernelFun_circleFeature_eq_dualActivation σ hσ hσ1 σw σb hs φ 0, circlePoint_zero,
    inner_circlePoint_one]
  rfl

/-- The coefficients `c_{k,ℓ} = ∫ ρ(φ)^k cos(ℓφ) τ(dφ)`. -/
def zonalCorrCoeff (k : ℕ) (ℓ : ℤ) : ℝ :=
  ∫ φ, zonalCorr σw σb φ ^ k * cosMode ℓ φ ∂circleMeasure

/-- **`μ_ℓ = ∑_k a_k(s)² c_{k,ℓ}`** (dominated convergence: the terms are bounded by
`a_k(s)²`, which is summable by Parseval). -/
@[blueprint "lem:mercer-eigenvalue-series"
  (statement := /-- For $s^2=\sigma_w^2+\sigma_b^2>0$,
    $\mu_\ell=\sum_{k\ge0}a_k(s)^2c_{k,\ell}$ with
    $c_{k,\ell}:=\int\rho(\phi)^k\cos(\ell\phi)\,\tau(\dd\phi)$,
    $\rho(\phi)=(\sigma_w^2\cos\phi+\sigma_b^2)/s^2$ (dominated convergence in
    $\mu_\ell=\int\kappa(\phi)\cos(\ell\phi)\,\tau(\dd\phi)$ with
    $\kappa(\phi)=\sum_ka_k(s)^2\rho(\phi)^k$, the terms being bounded by the summable
    $a_k(s)^2$). -/)]
theorem hasSum_mercerEigenvalue (hs : 0 < σw ^ 2 + σb ^ 2) (ℓ : ℤ) :
    HasSum (fun k => hermiteCoeff σ (totalScale σw σb) k ^ 2 * zonalCorrCoeff σw σb k ℓ)
      (mercerEigenvalue σ hσ hσ1 σw σb ℓ) := by
  unfold mercerEigenvalue zonalCorrCoeff
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun k _ => hermiteCoeff σ (totalScale σw σb) k ^ 2) (fun k => ?_)
    (fun k => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => summable_hermiteCoeff_sq hσ hσ1 _)
    (integrable_const _) (ae_of_all _ fun φ => ?_)
  · exact (continuous_const.mul (((continuous_zonalCorr σw σb).pow k).mul
      (continuous_cosMode ℓ))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [abs_mul, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_zonalCorr_le_one σw σb hs φ))
      (abs_nonneg _) (abs_cosMode_le_one ℓ φ)
  · rw [zonalKernel_eq_tsum σ hσ hσ1 σw σb hs φ]
    have := (summable_hermiteCoeff_sq_mul_pow hσ hσ1 (totalScale σw σb)
      (abs_zonalCorr_le_one σw σb hs φ)).hasSum.mul_right (cosMode ℓ φ)
    simpa only [mul_assoc] using this

theorem mercerEigenvalue_eq_tsum_zonalCorrCoeff (hs : 0 < σw ^ 2 + σb ^ 2) (ℓ : ℤ) :
    mercerEigenvalue σ hσ hσ1 σw σb ℓ =
      ∑' k, hermiteCoeff σ (totalScale σw σb) k ^ 2 * zonalCorrCoeff σw σb k ℓ :=
  (hasSum_mercerEigenvalue σ hσ hσ1 σw σb hs ℓ).tsum_eq.symm

theorem integrable_of_continuous_circle {g : AddCircle (2 * π) → ℝ} (hg : Continuous g) :
    Integrable g circleMeasure :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- The binomial expansion of `c_{k,ℓ}`:
`c_{k,ℓ} = ∑_{j ≤ k} C(k, j) (σ_w²/s²)^j (σ_b²/s²)^{k−j} ∫ cos^j φ cos(ℓφ) τ(dφ)`. -/
theorem zonalCorrCoeff_eq_sum (k : ℕ) (ℓ : ℤ) :
    zonalCorrCoeff σw σb k ℓ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
      (σw ^ 2 / (σw ^ 2 + σb ^ 2)) ^ j * (σb ^ 2 / (σw ^ 2 + σb ^ 2)) ^ (k - j) *
        cosPowFourier j ℓ := by
  unfold zonalCorrCoeff
  simp_rw [zonalCorr_eq, add_pow, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => integrable_of_continuous_circle (by fun_prop)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ φ, (σw ^ 2 / (σw ^ 2 + σb ^ 2) * cosMode 1 φ) ^ j *
      (σb ^ 2 / (σw ^ 2 + σb ^ 2)) ^ (k - j) * (k.choose j : ℝ) * cosMode ℓ φ =
      (k.choose j : ℝ) * (σw ^ 2 / (σw ^ 2 + σb ^ 2)) ^ j * (σb ^ 2 / (σw ^ 2 + σb ^ 2)) ^ (k - j) *
        (cosMode 1 φ ^ j * cosMode ℓ φ) := fun φ => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_cosMode_one_pow_mul_cosMode']

theorem zonalCorrCoeff_nonneg (k : ℕ) (ℓ : ℤ) : 0 ≤ zonalCorrCoeff σw σb k ℓ := by
  rw [zonalCorrCoeff_eq_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have := cosPowFourier_nonneg j ℓ
  positivity

theorem zonalCorrCoeff_le_one (hs : 0 < σw ^ 2 + σb ^ 2) (k : ℕ) (ℓ : ℤ) :
    zonalCorrCoeff σw σb k ℓ ≤ 1 := by
  unfold zonalCorrCoeff
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const 1) (ae_of_all _ fun φ => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_zonalCorr_le_one σw σb hs φ))
    (abs_nonneg _) (abs_cosMode_le_one ℓ φ)

/-- `c_{k,ℓ} = 0` for `k < |ℓ|`. -/
theorem zonalCorrCoeff_eq_zero_of_lt {k : ℕ} {ℓ : ℤ} (hk : k < ℓ.natAbs) :
    zonalCorrCoeff σw σb k ℓ = 0 := by
  rw [zonalCorrCoeff_eq_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [cosPowFourier_eq_zero_of_lt (by omega), mul_zero]

/-- `c_{k,ℓ} > 0` for `k ≥ |ℓ|` when `σ_w, σ_b > 0`. -/
theorem zonalCorrCoeff_pos (hσw : 0 < σw) (hσb : 0 < σb) {k : ℕ} {ℓ : ℤ}
    (hk : ℓ.natAbs ≤ k) : 0 < zonalCorrCoeff σw σb k ℓ := by
  rw [zonalCorrCoeff_eq_sum]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (k.choose j : ℝ) *
    (σw ^ 2 / (σw ^ 2 + σb ^ 2)) ^ j * (σb ^ 2 / (σw ^ 2 + σb ^ 2)) ^ (k - j) *
      cosPowFourier j ℓ) (fun j _ => by have := cosPowFourier_nonneg j ℓ; positivity)
    (Finset.mem_range.mpr (by omega) : ℓ.natAbs ∈ Finset.range (k + 1)))
  simp only [cosPowFourier_natAbs]
  have hC : (0 : ℝ) < k.choose ℓ.natAbs := by exact_mod_cast Nat.choose_pos hk
  positivity

include hσ hσ1 in
theorem summable_hermiteCoeff_sq_mul_zonalCorrCoeff (hs : 0 < σw ^ 2 + σb ^ 2) (ℓ : ℤ) :
    Summable fun k => hermiteCoeff σ (totalScale σw σb) k ^ 2 * zonalCorrCoeff σw σb k ℓ :=
  (hasSum_mercerEigenvalue σ hσ hσ1 σw σb hs ℓ).summable

/-- **The tail bound** `μ_ℓ ≤ ∑_{k ≥ |ℓ|} a_k(s)²`. -/
theorem mercerEigenvalue_le_tsum_tail (hs : 0 < σw ^ 2 + σb ^ 2) (ℓ : ℤ) :
    mercerEigenvalue σ hσ hσ1 σw σb ℓ ≤
      ∑' k, if ℓ.natAbs ≤ k then hermiteCoeff σ (totalScale σw σb) k ^ 2 else 0 := by
  rw [mercerEigenvalue_eq_tsum_zonalCorrCoeff σ hσ hσ1 σw σb hs ℓ]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_hermiteCoeff_sq_mul_zonalCorrCoeff σ hσ hσ1 σw σb hs ℓ) ?_
  · split_ifs with hk
    · exact mul_le_of_le_one_right (sq_nonneg _) (zonalCorrCoeff_le_one σw σb hs k ℓ)
    · rw [zonalCorrCoeff_eq_zero_of_lt σw σb (by omega), mul_zero]
  · refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_hermiteCoeff_sq hσ hσ1 (totalScale σw σb))
    · split_ifs <;> positivity
    · split_ifs <;> simp [sq_nonneg]

/-- The coefficient `c_n = ∑_{k ≥ n} a_k(s)² C(k, n) (σ_w²/s²)^n (σ_b²/s²)^{k−n}` of `t^n` in
`κ̃(t) = ∑_n c_n t^n`. -/
def zonalPowerCoeff (n : ℕ) : ℝ :=
  ∑' k : ℕ, hermiteCoeff σ (totalScale σw σb) k ^ 2 * (k.choose n : ℝ) *
    (σw ^ 2 / (σw ^ 2 + σb ^ 2)) ^ n * (σb ^ 2 / (σw ^ 2 + σb ^ 2)) ^ (k - n)

/-- **`μ_ℓ = ∑_n c_n ∫ cos^n φ cos(ℓφ) τ(dφ)`**: the double series
`∑_k a_k² ∑_{j ≤ k} C(k, j) (σ_w²/s²)^j (σ_b²/s²)^{k−j} ∫ cos^j cos(ℓ·)` of nonnegative terms
is rearranged (Tonelli). -/
theorem mercerEigenvalue_eq_tsum_zonalPowerCoeff (hs : 0 < σw ^ 2 + σb ^ 2) (ℓ : ℤ) :
    mercerEigenvalue σ hσ hσ1 σw σb ℓ =
      ∑' n, zonalPowerCoeff σ σw σb n * cosPowFourier n ℓ := by
  set A := σw ^ 2 / (σw ^ 2 + σb ^ 2) with hA
  set B := σb ^ 2 / (σw ^ 2 + σb ^ 2) with hB
  set a := fun k => hermiteCoeff σ (totalScale σw σb) k ^ 2 with ha
  set F : ℕ → ℕ → ℝ := fun k j => a k * (k.choose j : ℝ) * A ^ j * B ^ (k - j) *
    cosPowFourier j ℓ with hF
  have hF0 : ∀ k j, 0 ≤ F k j := fun k j => by
    have := cosPowFourier_nonneg j ℓ
    have : 0 ≤ A := by positivity
    have : 0 ≤ B := by positivity
    have : 0 ≤ a k := sq_nonneg _
    simp only [hF]
    positivity
  have hFrow : ∀ k, ∀ j ∉ Finset.range (k + 1), F k j = 0 := fun k j hj => by
    simp only [hF, Nat.choose_eq_zero_of_lt (by simpa using hj : k < j), Nat.cast_zero, mul_zero,
      zero_mul]
  /-- The inner sum is `a_k² c_{k,ℓ}`. -/
  have hinner : ∀ k, ∑' j, F k j = a k * zonalCorrCoeff σw σb k ℓ := fun k => by
    rw [tsum_eq_sum (hFrow k), zonalCorrCoeff_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF]
    ring
  have hsum : Summable (Function.uncurry F) := by
    have : Summable (fun p : ℕ × ℕ => F p.1 p.2) := by
      rw [summable_prod_of_nonneg (fun p => hF0 p.1 p.2)]
      refine ⟨fun k => summable_of_ne_finset_zero (hFrow k), ?_⟩
      exact (summable_hermiteCoeff_sq_mul_zonalCorrCoeff σ hσ hσ1 σw σb hs ℓ).congr
        fun k => (hinner k).symm
    exact this
  rw [mercerEigenvalue_eq_tsum_zonalCorrCoeff σ hσ hσ1 σw σb hs ℓ]
  calc ∑' k, hermiteCoeff σ (totalScale σw σb) k ^ 2 * zonalCorrCoeff σw σb k ℓ
      = ∑' k, ∑' j, F k j := tsum_congr fun k => (hinner k).symm
    _ = ∑' j, ∑' k, F k j :=
        (hsum.tsum_comm' (fun k => summable_of_ne_finset_zero (hFrow k))
          (fun j => hsum.prod_symm.prod_factor j)).symm
    _ = ∑' n, zonalPowerCoeff σ σw σb n * cosPowFourier n ℓ :=
        tsum_congr fun j => by rw [zonalPowerCoeff, ← tsum_mul_right]

end MercerSeries

/-! ### Non-polynomial activations have infinitely many nonzero Hermite coefficients -/

section NonPolynomial

open Polynomial

/-- If all Hermite coefficients of `f ∈ L²(γ)` beyond `N` vanish, then `f` is `γ`-a.e. equal to
the polynomial `∑_{k < N} a_k(f) He_k/√k!`. -/
theorem ae_eq_polynomial_of_forall_gaussianHermiteCoeff_eq_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (N : ℕ)
    (h : ∀ k, N ≤ k → gaussianHermiteCoeff f k = 0) :
    ∃ p : ℝ[X], f =ᵐ[gaussianReal 0 1] fun y => p.eval y := by
  set p : ℝ[X] := ∑ k ∈ Finset.range N,
    C (gaussianHermiteCoeff f k / √(k.factorial : ℝ)) * hermiteR k with hp
  refine ⟨p, ?_⟩
  have hg : MemLp (fun y => f y - p.eval y) 2 (gaussianReal 0 1) :=
    hf.sub (memLp_two_gaussianReal_eval p)
  have hint : ∀ n, ∫ y, (f y - p.eval y) * (hermiteR n).eval y ∂gaussianReal 0 1 = 0 := by
    intro n
    have h1 : ∫ y, f y * (hermiteR n).eval y ∂gaussianReal 0 1 =
        gaussianHermiteCoeff f n * √(n.factorial : ℝ) := by
      rw [gaussianHermiteCoeff, div_mul_cancel₀ _ (by positivity)]
    have h2 : ∫ y, p.eval y * (hermiteR n).eval y ∂gaussianReal 0 1 =
        if n < N then gaussianHermiteCoeff f n * √(n.factorial : ℝ) else 0 := by
      simp only [hp, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      simp_rw [mul_assoc]
      rw [integral_finsetSum _ fun k _ => ((integrable_gaussianReal_eval
        (hermiteR k * hermiteR n)).congr (ae_of_all _ fun y => by simp [eval_mul])).const_mul _]
      simp_rw [integral_const_mul, integral_gaussianReal_hermiteR_mul_hermiteR]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hn
      · have hs : (0 : ℝ) < √(n.factorial : ℝ) := by positivity
        field_simp
        rw [Real.sq_sqrt (by positivity)]
      · rfl
    simp_rw [sub_mul]
    have i1 : Integrable (fun y => f y * (hermiteR n).eval y) (gaussianReal 0 1) :=
      hf.integrable_mul (memLp_two_gaussianReal_eval _)
    have i2 : Integrable (fun y => p.eval y * (hermiteR n).eval y) (gaussianReal 0 1) :=
      (memLp_two_gaussianReal_eval p).integrable_mul (memLp_two_gaussianReal_eval _)
    rw [integral_sub i1 i2, h1, h2]
    split_ifs with hn
    · ring
    · rw [h n (by omega), zero_mul, sub_zero]
  have := ae_eq_zero_of_forall_integral_hermiteR_eq_zero hg hint
  filter_upwards [this] with y hy
  simp only [Pi.zero_apply] at hy
  linarith

/-- A function of `L²(γ)` that is not `γ`-a.e. a polynomial has nonzero Hermite coefficients of
arbitrarily large index. -/
@[blueprint "lem:nonpolynomial-hermite"
  (statement := /-- If $f\in L^2(\gamma)$ is not $\gamma$-a.e.\ equal to a polynomial, then
    $a_k(f)\ne0$ for infinitely many $k$: a finite Hermite expansion is a polynomial, by the
    completeness of the Hermite polynomials. -/)]
theorem exists_gaussianHermiteCoeff_ne_zero {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (hpoly : ¬ ∃ p : ℝ[X], f =ᵐ[gaussianReal 0 1] fun y => p.eval y) (N : ℕ) :
    ∃ k, N ≤ k ∧ gaussianHermiteCoeff f k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hpoly (ae_eq_polynomial_of_forall_gaussianHermiteCoeff_eq_zero hf N hcon)

/-- Scaling: if `σ(s·)` is `γ`-a.e. a polynomial, then `σ` is Lebesgue-a.e. a polynomial. -/
theorem ae_eq_polynomial_of_ae_eq_comp_mul {σ : ℝ → ℝ} (hσ : Measurable σ) {s : ℝ} (hs : s ≠ 0)
    {p : ℝ[X]} (h : (fun g => σ (s * g)) =ᵐ[gaussianReal 0 1] fun g => p.eval g) :
    σ =ᵐ[volume] fun t => (p.comp (C s⁻¹ * X)).eval t := by
  /-- Step 1: from `γ`-a.e. to Lebesgue-a.e. (the Gaussian density is positive). -/
  have h1 : ∀ᵐ g ∂volume, σ (s * g) = p.eval g := by
    have h' : ∀ᵐ g ∂(gaussianReal 0 1), σ (s * g) = p.eval g := h
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      ae_withDensity_iff (measurable_gaussianPDF _ _)] at h'
    filter_upwards [h'] with g hg
    exact hg (gaussianPDF_pos _ one_ne_zero g).ne'
  /-- Step 2: transport along the scaling `g ↦ s g`, which preserves Lebesgue null sets. -/
  have h2 : ∀ᵐ t ∂(volume.map (fun g : ℝ => s * g)), σ t = p.eval (s⁻¹ * t) := by
    rw [ae_map_iff (p := fun t => σ t = p.eval (s⁻¹ * t)) (measurable_const_mul s).aemeasurable
      (measurableSet_eq_fun hσ ((p.continuous).measurable.comp (measurable_const_mul _)))]
    filter_upwards [h1] with g hg
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul, hg]
  rw [Real.map_volume_mul_left hs] at h2
  have h3 : ∀ᵐ t ∂volume, σ t = p.eval (s⁻¹ * t) := by
    rw [ae_iff] at h2 ⊢
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h2
    exact h2.resolve_left (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hs))).ne'
  filter_upwards [h3] with t ht
  rw [ht]
  simp [eval_comp]

end NonPolynomial

/-! ### The error function -/

section ErfBasics

theorem continuous_erf : Continuous erf := by
  unfold erf
  refine continuous_const.mul ?_
  exact intervalIntegral.continuous_primitive
    (fun a b => (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable a b) 0

theorem measurable_erf : Measurable erf := continuous_erf.measurable

/-- `erf` is odd. -/
theorem erf_neg (u : ℝ) : erf (-u) = -erf u := by
  unfold erf
  have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -u)
    (fun t => Real.exp (-t ^ 2))
  simp only [neg_neg, neg_zero, neg_sq] at h2
  rw [h2, intervalIntegral.integral_symm]
  ring

/-- `0 ≤ erf u ≤ 1` for `u ≥ 0`: `∫₀^u e^{−t²} ≤ ∫₀^∞ e^{−t²} = √π/2`. -/
theorem erf_le_one_of_nonneg {u : ℝ} (hu : 0 ≤ u) : erf u ≤ 1 := by
  unfold erf
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hint : ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2) ≤ √π / 2 := by
    have hg := integral_gaussian_Ioi 1
    simp only [neg_mul, one_mul, div_one] at hg
    rw [← hg, intervalIntegral.integral_of_le hu]
    refine setIntegral_mono_set ((integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun t _ => by simp) measurableSet_Ioi) (ae_of_all _ fun t => (Real.exp_pos _).le)
      (ae_of_all _ fun t ht => ht.1)
  calc 2 / √π * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2) ≤ 2 / √π * (√π / 2) := by gcongr
    _ = 1 := by field_simp

theorem erf_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ erf u := by
  unfold erf
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hu fun t _ => (Real.exp_pos _).le

/-- `|erf u| ≤ 1`. -/
theorem abs_erf_le_one (u : ℝ) : |erf u| ≤ 1 := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg (erf_nonneg_of_nonneg hu)]
    exact erf_le_one_of_nonneg hu
  · have h := erf_neg u
    have hu' : 0 ≤ -u := by linarith
    rw [abs_le]
    constructor
    · have := erf_le_one_of_nonneg hu'
      rw [h] at this
      linarith
    · have := erf_nonneg_of_nonneg hu'
      rw [h] at this
      linarith


/-- `erf' (u) = (2/√π) e^{−u²}`. -/
theorem hasDerivAt_erf (u : ℝ) : HasDerivAt erf (2 / √π * Real.exp (-u ^ 2)) u := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
  have := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt).const_mul (2 / √π)
  exact this

end ErfBasics

/-! ### The Hermite coefficients of `erf` -/

section ErfHermite

open Polynomial

theorem hasDerivAt_erf_comp_mul (s u : ℝ) :
    HasDerivAt (fun y => erf (s * y)) (2 / √π * Real.exp (-(s * u) ^ 2) * s) u := by
  have := (hasDerivAt_erf (s * u)).comp u ((hasDerivAt_id u).const_mul s)
  simpa only [Function.comp_def, id, mul_one] using this

/-- `∫ erf(sy) dγ = 0` (oddness). -/
theorem integral_erf_comp_mul_gaussianReal (s : ℝ) :
    ∫ y, erf (s * y) ∂gaussianReal 0 1 = 0 := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun y : ℝ => -y) (f := fun y => erf (s * y))
    measurable_neg.aemeasurable
    (continuous_erf.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at h
  have h2 : ∫ y, erf (s * -y) ∂gaussianReal 0 1 = -∫ y, erf (s * y) ∂gaussianReal 0 1 := by
    rw [← integral_neg]
    congr 1
    funext y
    rw [mul_neg, erf_neg]
  linarith

/-- `∫ erf(sy) He_{n+1}(y) dγ = (2s/√π) ∫ e^{−s²y²} He_n(y) dγ` (Gaussian integration by
parts). -/
theorem integral_erf_mul_hermiteR_succ (s : ℝ) (n : ℕ) :
    ∫ y, erf (s * y) * (hermiteR (n + 1)).eval y ∂gaussianReal 0 1 =
      2 / √π * s * ∫ y, (hermiteR n).eval y * Real.exp (-(s ^ 2) * y ^ 2) ∂gaussianReal 0 1 := by
  rw [integral_mul_hermiteR_succ_eq_integral_deriv (fun y => hasDerivAt_erf_comp_mul s y)
    (M := 1) (fun y => abs_erf_le_one _) (M' := 2 / √π * |s|) (fun y => ?_) n,
    ← integral_const_mul]
  · congr 1
    funext y
    have : Real.exp (-(s * y) ^ 2) = Real.exp (-(s ^ 2) * y ^ 2) := by
      congr 1
      ring
    rw [this]
    ring
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / √π),
      abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(s * y) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (s * y)])
    calc 2 / √π * Real.exp (-(s * y) ^ 2) * |s| ≤ 2 / √π * 1 * |s| := by gcongr
      _ = 2 / √π * |s| := by ring

/-- **`lem:erf-hermite` (1), even coefficients**: `a_{2j}(s) = 0`. -/
theorem hermiteCoeff_erf_even (s : ℝ) (j : ℕ) : hermiteCoeff erf s (2 * j) = 0 := by
  rw [hermiteCoeff_eq_gaussianHermiteCoeff, gaussianHermiteCoeff]
  cases j with
  | zero =>
    simp only [mul_zero, hermiteR_zero, eval_one, mul_one]
    rw [integral_erf_comp_mul_gaussianReal, zero_div]
  | succ j =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, integral_erf_mul_hermiteR_succ,
      integral_hermiteR_mul_exp_neg_mul_sq (sq_nonneg s), hermiteR_eval_zero_odd]
    simp

/-- **`lem:erf-hermite` (1), odd coefficients**:
`a_{2j+1}(s) = (2/√π) (−1)^j (2j)! / (j! √((2j+1)!)) · s^{2j+1}/(1 + 2s²)^{j+1/2}`. -/
theorem hermiteCoeff_erf_odd (s : ℝ) (j : ℕ) :
    hermiteCoeff erf s (2 * j + 1) =
      2 / √π * ((-1) ^ j * ((2 * j).factorial : ℝ) /
        ((j.factorial : ℝ) * √(((2 * j + 1).factorial : ℕ) : ℝ))) *
        (s ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2)) := by
  rw [hermiteCoeff_eq_gaussianHermiteCoeff, gaussianHermiteCoeff, integral_erf_mul_hermiteR_succ,
    integral_hermiteR_mul_exp_neg_mul_sq (sq_nonneg s), hermiteR_eval_zero_even]
  have hT : (0 : ℝ) < 1 + 2 * s ^ 2 := by positivity
  have hR : (0 : ℝ) < √(1 + 2 * s ^ 2) := Real.sqrt_pos.mpr hT
  have hQ : (0 : ℝ) < √(((2 * j + 1).factorial : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hpi : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have h1 : (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2) = (1 + 2 * s ^ 2) ^ j * √(1 + 2 * s ^ 2) := by
    rw [Real.rpow_add hT, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h2 : √(1 + 2 * s ^ 2)⁻¹ = (√(1 + 2 * s ^ 2))⁻¹ := Real.sqrt_inv _
  have h3 : √(1 - (1 + 2 * s ^ 2)⁻¹) ^ (2 * j) = (2 * s ^ 2 / (1 + 2 * s ^ 2)) ^ j := by
    rw [pow_mul, Real.sq_sqrt]
    · congr 1
      field_simp
      ring
    · rw [sub_nonneg]
      have := sq_nonneg s
      exact inv_le_one_of_one_le₀ (by linarith)
  have h4 : ((2 * j).factorial : ℝ) =
      2 ^ j * (j.factorial : ℝ) * ((2 * j - 1).doubleFactorial : ℝ) := by
    exact_mod_cast factorial_two_mul_eq j
  have h5 : (1 + 2 * s ^ 2) = √(1 + 2 * s ^ 2) ^ 2 := (Real.sq_sqrt hT.le).symm
  rw [h1, h2, h3, h4, div_pow, mul_pow, h5]
  field_simp
  ring

/-- The geometric bound `a_k(s)² ≤ (2/π) q^k`, `q = 2s²/(1 + 2s²)`, for `σ = erf`. -/
theorem hermiteCoeff_erf_sq_le (s : ℝ) (k : ℕ) :
    hermiteCoeff erf s k ^ 2 ≤ 2 / π * (2 * s ^ 2 / (1 + 2 * s ^ 2)) ^ k := by
  have hT : (0 : ℝ) < 1 + 2 * s ^ 2 := by positivity
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [hermiteCoeff_erf_even, zero_pow two_ne_zero]
    positivity
  · rw [hermiteCoeff_erf_odd]
    /-- The combinatorial bound `((2j)!)² ≤ 4^j (j!)² (2j+1)!`. -/
    have hcomb : (((2 * j).factorial : ℝ)) ^ 2 ≤
        4 ^ j * ((j.factorial : ℝ)) ^ 2 * (((2 * j + 1).factorial : ℕ) : ℝ) := by
      have h1 : (2 * j).factorial = (2 * j).choose j * j.factorial * j.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
        rw [show 2 * j - j = j by omega] at this
        exact this.symm
      have h2 : (2 * j).choose j ≤ 4 ^ j := by
        rw [← Nat.centralBinom_eq_two_mul_choose]
        exact Nat.centralBinom_le_four_pow j
      have h3 : (2 * j).factorial ≤ (2 * j + 1).factorial := Nat.factorial_le (by omega)
      have : (2 * j).factorial ^ 2 ≤ 4 ^ j * j.factorial ^ 2 * (2 * j + 1).factorial := by
        calc (2 * j).factorial ^ 2 = ((2 * j).choose j * j.factorial * j.factorial) *
              (2 * j).factorial := by rw [sq, ← h1]
          _ ≤ (4 ^ j * j.factorial * j.factorial) * (2 * j + 1).factorial := by gcongr
          _ = 4 ^ j * j.factorial ^ 2 * (2 * j + 1).factorial := by ring
      exact_mod_cast this
    have hQ : (0 : ℝ) < (((2 * j + 1).factorial : ℕ) : ℝ) := by positivity
    have hj : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    have hpow : ((1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2)) ^ 2 = (1 + 2 * s ^ 2) ^ (2 * j + 1) := by
      rw [show ((1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2)) ^ 2 =
        (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2) * (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2) from sq _,
        ← Real.rpow_add hT, ← Real.rpow_natCast (1 + 2 * s ^ 2) (2 * j + 1)]
      congr 1
      push_cast
      ring
    have hfrac : (((2 * j).factorial : ℝ)) ^ 2 / (((j.factorial : ℝ)) ^ 2 *
        (((2 * j + 1).factorial : ℕ) : ℝ)) ≤ 4 ^ j := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have key : (2 / √π * ((-1) ^ j * ((2 * j).factorial : ℝ) /
        ((j.factorial : ℝ) * √(((2 * j + 1).factorial : ℕ) : ℝ))) *
        (s ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2))) ^ 2 =
        4 / π * ((((2 * j).factorial : ℝ)) ^ 2 / (((j.factorial : ℝ)) ^ 2 *
          (((2 * j + 1).factorial : ℕ) : ℝ))) *
          ((s ^ 2) ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ (2 * j + 1)) := by
      have : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      simp only [mul_pow, div_pow]
      rw [hpow, Real.sq_sqrt hQ.le, Real.sq_sqrt Real.pi_pos.le, this]
      ring
    rw [key]
    have hnn : 0 ≤ (s ^ 2) ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ (2 * j + 1) := by positivity
    calc 4 / π * ((((2 * j).factorial : ℝ)) ^ 2 / (((j.factorial : ℝ)) ^ 2 *
          (((2 * j + 1).factorial : ℕ) : ℝ))) *
          ((s ^ 2) ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ (2 * j + 1))
        ≤ 4 / π * 4 ^ j * ((s ^ 2) ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ (2 * j + 1)) := by gcongr
      _ = 2 / π * (2 * s ^ 2 / (1 + 2 * s ^ 2)) ^ (2 * j + 1) := by
        rw [div_pow, mul_pow]
        have : (4 : ℝ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
        rw [this, pow_succ]
        ring

end ErfHermite

/-! ### Tail bounds -/

section Tails

/-- The geometric tail `∑_{k ≥ L} q^k = q^L/(1 − q)`. -/
theorem tsum_ite_pow_eq (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (L : ℕ) :
    ∑' k, (if L ≤ k then q ^ k else 0) = q ^ L / (1 - q) := by
  have hg : HasSum (fun n => q ^ (n + L)) (q ^ L / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact ((hasSum_geometric_of_lt_one h0 h1).mul_left (q ^ L)).congr_fun fun n => by
      rw [pow_add, mul_comm]
  have hzero : ∑ i ∈ Finset.range L, (if L ≤ i then q ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (by simpa using hi)
  have : HasSum (fun k => if L ≤ k then q ^ k else 0) (q ^ L / (1 - q)) := by
    rw [← hasSum_nat_add_iff' L, hzero, sub_zero]
    exact hg.congr_fun fun n => by rw [if_pos (Nat.le_add_left L n)]
  exact this.tsum_eq

/-- **Geometric decay of the erf eigenvalues**: `μ_ℓ ≤ (2/(π(1 − q))) q^{|ℓ|}` with
`q = 2s²/(1 + 2s²)`, `s² = σ_w² + σ_b²`. -/
theorem mercerEigenvalue_erf_le_pow (σw σb : ℝ) (hs : 0 < σw ^ 2 + σb ^ 2) (ℓ : ℤ) :
    mercerEigenvalue erf measurable_erf abs_erf_le_one σw σb ℓ ≤
      2 / π / (1 - 2 * (σw ^ 2 + σb ^ 2) / (1 + 2 * (σw ^ 2 + σb ^ 2))) *
        (2 * (σw ^ 2 + σb ^ 2) / (1 + 2 * (σw ^ 2 + σb ^ 2))) ^ ℓ.natAbs := by
  set q := 2 * (σw ^ 2 + σb ^ 2) / (1 + 2 * (σw ^ 2 + σb ^ 2)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    linarith
  have hs2 : totalScale σw σb ^ 2 = σw ^ 2 + σb ^ 2 := Real.sq_sqrt hs.le
  refine (mercerEigenvalue_le_tsum_tail erf measurable_erf abs_erf_le_one σw σb hs ℓ).trans ?_
  have hle : ∀ k, (if ℓ.natAbs ≤ k then hermiteCoeff erf (totalScale σw σb) k ^ 2 else 0) ≤
      2 / π * (if ℓ.natAbs ≤ k then q ^ k else 0) := fun k => by
    split_ifs
    · have := hermiteCoeff_erf_sq_le (totalScale σw σb) k
      rwa [hs2] at this
    · simp
  calc ∑' k, (if ℓ.natAbs ≤ k then hermiteCoeff erf (totalScale σw σb) k ^ 2 else 0)
      ≤ ∑' k, 2 / π * (if ℓ.natAbs ≤ k then q ^ k else 0) := by
        refine Summable.tsum_le_tsum hle ?_ ?_
        · refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
            (summable_hermiteCoeff_sq measurable_erf abs_erf_le_one (totalScale σw σb))
          · split_ifs <;> positivity
          · split_ifs <;> simp [sq_nonneg]
        · refine ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 / π)).of_nonneg_of_le
            (fun k => ?_) (fun k => ?_)
          · split_ifs <;> positivity
          · split_ifs
            · exact le_rfl
            · rw [mul_zero]
              positivity
    _ = 2 / π / (1 - q) * q ^ ℓ.natAbs := by
        rw [tsum_mul_left, tsum_ite_pow_eq q hq0 hq1]
        ring

/-- **Tail bound for smooth activations**: for `f = σ(s·)` smooth with bounded derivatives and
`m ≤ |ℓ|`, `μ_ℓ ≤ ‖f^{(m)}‖²_{L²(γ)} / (|ℓ| − m + 1)^m`. -/
theorem mercerEigenvalue_le_of_smooth (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1)
    (σw σb : ℝ) (hs : 0 < σw ^ 2 + σb ^ 2)
    (hf : ContDiff ℝ ∞ fun g => σ (totalScale σw σb * g))
    (hb : ∀ i, ∃ M, ∀ y, |iteratedDeriv i (fun g => σ (totalScale σw σb * g)) y| ≤ M)
    (m : ℕ) (ℓ : ℤ) (hm : m ≤ ℓ.natAbs) :
    mercerEigenvalue σ hσ hσ1 σw σb ℓ ≤
      (∑' n, gaussianHermiteCoeff (iteratedDeriv m fun g => σ (totalScale σw σb * g)) n ^ 2) /
        ((ℓ.natAbs : ℝ) - m + 1) ^ m := by
  set f : ℝ → ℝ := fun g => σ (totalScale σw σb * g) with hf_def
  set g := iteratedDeriv m f with hg_def
  set L := ℓ.natAbs with hL
  have hLm : (0 : ℝ) < (L : ℝ) - m + 1 := by
    have : (m : ℝ) ≤ L := by exact_mod_cast hm
    linarith
  /-- `g = f^{(m)}` is bounded and continuous, hence in `L²(γ)`, and Parseval applies. -/
  obtain ⟨M, hM⟩ := hb m
  have hgc : Continuous g := (hf.differentiable_iteratedDeriv m
    (by exact_mod_cast ENat.coe_lt_top m)).continuous
  have hgL2 : MemLp g 2 (gaussianReal 0 1) :=
    MemLp.of_bound hgc.aestronglyMeasurable M (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hM y)
  have hgsum : Summable fun n => gaussianHermiteCoeff g n ^ 2 :=
    (hasSum_gaussianHermiteCoeff_sq' hgL2).summable
  refine (mercerEigenvalue_le_tsum_tail σ hσ hσ1 σw σb hs ℓ).trans ?_
  simp_rw [hermiteCoeff_eq_gaussianHermiteCoeff]
  set F : ℕ → ℝ := fun k => if L ≤ k then gaussianHermiteCoeff f k ^ 2 else 0 with hF
  change ∑' k, F k ≤ (∑' n, gaussianHermiteCoeff g n ^ 2) / ((L : ℝ) - m + 1) ^ m
  have hFsum : Summable F := by
    refine Summable.of_nonneg_of_le (f := fun n => gaussianHermiteCoeff f n ^ 2) (fun k => ?_)
      (fun k => ?_) (hasSum_gaussianHermiteCoeff_sq'
        (memLp_two_activation_scaled hσ hσ1 (totalScale σw σb))).summable
    · simp only [hF]; split_ifs <;> positivity
    · simp only [hF]; split_ifs <;> simp [sq_nonneg]
  /-- Shift the summation index by `m` (the first `m` terms vanish since `m ≤ L`). -/
  have hzero : ∑ i ∈ Finset.range m, F i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [hF]
      rw [if_neg]
      have := Finset.mem_range.mp hi
      omega
  have hshift : ∑' k, F k = ∑' n, F (n + m) := by
    have := (hasSum_nat_add_iff' m).mpr hFsum.hasSum
    rw [hzero, sub_zero] at this
    exact this.tsum_eq.symm
  /-- Termwise: `F(n + m) ≤ a_n(g)² / (L − m + 1)^m`. -/
  have hterm : ∀ n, F (n + m) ≤ gaussianHermiteCoeff g n ^ 2 / ((L : ℝ) - m + 1) ^ m := by
    intro n
    simp only [hF]
    split_ifs with hn
    · refine (gaussianHermiteCoeff_add_sq_le hf hb n m).trans ?_
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      refine pow_le_pow_left₀ hLm.le ?_ m
      have : (L : ℝ) ≤ n + m := by exact_mod_cast hn
      linarith
    · positivity
  rw [hshift]
  calc ∑' n, F (n + m) ≤ ∑' n, gaussianHermiteCoeff g n ^ 2 / ((L : ℝ) - m + 1) ^ m := by
        refine Summable.tsum_le_tsum hterm ?_ (hgsum.div_const _)
        exact (summable_nat_add_iff m).mpr hFsum
    _ = (∑' n, gaussianHermiteCoeff g n ^ 2) / ((L : ℝ) - m + 1) ^ m := tsum_div_const

end Tails






end

end LeanTends2Ridgelet
