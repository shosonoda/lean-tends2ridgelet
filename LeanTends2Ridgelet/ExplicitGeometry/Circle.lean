import Mathlib
import Architect
import OperatorRidgelet.ToMathlib.LpOfReal
import LeanTends2Ridgelet.Setting.Circle
import LeanTends2Ridgelet.Basic.Operators
import LeanTends2Ridgelet.RegularizationLimit.Representer
import LeanTends2Ridgelet.ToOperatorRidgelet.SpectralPower
import LeanTends2Ridgelet.RegularizationLimit.Convergence
import LeanTends2Ridgelet.Setting.Rates
import LeanTends2Ridgelet.Setting.SourcePower
import LeanTends2Ridgelet.ToMathlib.Tanh
import LeanTends2Ridgelet.ExplicitGeometry.CircleHermite

/-!
# Explicit geometry on the circle: Mercer expansion and representability

Section 11 (`subsec:sphere`) of the paper for `m = 2`: inputs uniform on the circle and the
Gaussian hidden law `ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` of `Setting/Circle`.

* The kernel operator is the integral operator with kernel `k_ν`
  (`coeFn_kernelOp_eq_integral_kernelFun`, Fubini), for every feature map.
* Rotation invariance of the hidden law (`hiddenLaw_map_rotate`, from Mathlib's
  `stdGaussian_map` for the linear isometry `w ↦ e^{iθ} w` of `ℂ = ℝ²`) makes the kernel zonal:
  `k_{ν₀}(x(θ), x(θ')) = κ(θ − θ')` with `κ` even (`kernelFun_eq_zonalKernel`,
  `zonalKernel_neg`, `thm:sphere-i-zonal`).
* `thm:sphere-i`: the Fourier modes are eigenfunctions of `K_{ν₀}`, `K cos(ℓ·) = μ_ℓ cos(ℓ·)`,
  `K sin(ℓ·) = μ_ℓ sin(ℓ·)` with `μ_ℓ = ∫ κ(φ) cos(ℓφ) τ(dφ)` (the convolution theorem on the
  circle, proved by the translation invariance of `τ` and the addition formula), and
  `0 ≤ μ_ℓ ≤ 1`.
* The real trigonometric system `trigMode` is an orthonormal basis of `L²(τ)` (`trigBasis`),
  deduced from Mathlib's complex Fourier basis through the complexification
  `L²(τ; ℝ) → L²(τ; ℂ)`.
* `lem:singular-system`: for a Hilbert basis `(e_i)` of eigenvectors of `K_ν = S_ν S_ν*` with
  eigenvalues `μ_i`, the singular system `v_i = μ_i^{-1/2} S_ν* e_i` gives
  `f ∈ ran S_ν ⟺ ∑ μ_i^{-1} ⟪f, e_i⟫² < ∞` (and `⟪f, e_i⟫ = 0` where `μ_i = 0`), with
  `u₀† = ∑ μ_i^{-1} ⟪f, e_i⟫ S_ν* e_i` and `‖u₀†‖² = ∑ μ_i^{-1} ⟪f, e_i⟫²`; likewise
  `f ∈ ran K_ν ⟺ ∑ μ_i^{-2} ⟪f, e_i⟫² < ∞`, which gives the source conditions of order `1/2`
  and `1` (`exists_sourceCondition_half_iff`, `exists_sourceCondition_one_iff`).
* `thm:sphere-iii`, `thm:sphere-iv`: the instances on the circle, the explicit representability
  condition, the explicit canonical ridgelet transform and the source conditions;
  `thm:sphere-v`: combined with `thm:m4-strong`; `thm:sphere-ii-odd`: for `σ_b = 0` and an odd
  activation, `μ_ℓ = 0` for even `ℓ`.
* The error function `erf` is continuous, odd and bounded by one (`abs_erf_le_one`), hence an
  admissible activation; the consequences of the eigenvalue decay for representable targets
  (`prop:eigen-decay-erf-analytic`, `prop:eigen-decay-tanh-smooth`) follow from
  `thm:sphere-iii` (`summable_weight_of_representable`).

The Hermite expansion of the kernel (`lem:hermite-kernel`, from the Mehler-type identity of
`ToMathlib/HermiteExpansion` and the Gaussian tools of `ExplicitGeometry/CircleHermite`) gives
the series `μ_ℓ = ∑_n c_n 2^{−n} C(n, (n − |ℓ|)/2)` (`thm:sphere-i-series`), the positivity
`μ_ℓ > 0` for a non-polynomial activation with bias (`thm:sphere-ii`), the Hermite coefficients
of `erf` (`lem:erf-hermite-coeff`) and the decay of the eigenvalues (`prop:eigen-decay`: geometric
for erf, superpolynomial for tanh). The source condition of
general order (`thm:sphere-iv-pow`) is read off the singular system as well: `T₀^a` acts on the
eigenvector `S* e_ℓ` of `T₀` as `μ_ℓ^a` whatever eigenbasis of `T₀` defines it
(`HilbertBasis.spectralPower_apply_eigenvector`), so `⟪S T₀^a g₀, e_ℓ⟫ = μ_ℓ^{a+1/2} ⟪g₀, v_ℓ⟫`
(`exists_sourceConditionPow_iff`). The arcsine closed form of the erf kernel
(`lem:erf-hermite-kernel`, which needs the Taylor series of `arcsin`) is stated with `sorry`.
-/
namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory Real Complex Filter Topology
open scoped RealInnerProductSpace ComplexConjugate ENNReal

noncomputable section

/-! ### The kernel operator as an integral operator -/

section KernelFun

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (ν : Measure Z)

/-- The kernel function is symmetric. -/
theorem kernelFun_comm (x x' : X) : kernelFun Φ ν x x' = kernelFun Φ ν x' x := by
  unfold kernelFun
  simp_rw [mul_comm]

/-- The integrand of the kernel function is integrable (bounded by one). -/
theorem integrable_feature_mul_feature [IsFiniteMeasure ν] (x x' : X) :
    Integrable (fun z => Φ z x * Φ z x') ν :=
  Integrable.of_bound ((Φ.measurable_swap x).mul (Φ.measurable_swap x')).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (Φ.abs_apply_le_one z x) (abs_nonneg _) (Φ.abs_apply_le_one z x'))

/-- `|k_ν(x, x')| ≤ 1` for a probability measure `ν`. -/
theorem abs_kernelFun_le_one [IsProbabilityMeasure ν] (x x' : X) : |kernelFun Φ ν x x'| ≤ 1 := by
  unfold kernelFun
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const 1) (ae_of_all _ fun z => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (Φ.abs_apply_le_one z x) (abs_nonneg _) (Φ.abs_apply_le_one z x')

/-- `k_ν(x, ·)` is measurable. -/
theorem measurable_kernelFun_right [SFinite ν] (x : X) :
    Measurable fun x' => kernelFun Φ ν x x' := by
  have h : (fun x' => kernelFun Φ ν x x') =
      fun x' => ∫ z, (fun p : X × Z => Φ p.2 x * Φ p.2 p.1) (x', z) ∂ν := rfl
  rw [h]
  have hm : Measurable fun p : X × Z => Φ p.2 x * Φ p.2 p.1 :=
    ((Φ.measurable_swap x).comp measurable_snd).mul (Φ.measurable.comp measurable_swap)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable (P : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- **The kernel operator is the integral operator with kernel `k_ν`**:
`(K_ν r)(x) = ∫ k_ν(x, x') r(x') P(dx')` for `P`-a.e. `x` (Fubini in
`lem:operators-kernel-formula`). -/
@[blueprint "lem:kernel-operator-integral"
  (statement := /-- For $r\in L^2(P_X)$, $P_X$-a.e.\ in $x$,
    $(K_\nu r)(x)=\int_{\calX}k_\nu(x,x')r(x')\,P_X(\dd x')$ with
    $k_\nu(x,x')=\int\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$ (Fubini in
    Lemma~\ref{lem:operators-kernel-formula}; the integrand is bounded by $|r(x')|$). -/)]
theorem coeFn_kernelOp_eq_integral_kernelFun (r : Lp ℝ 2 P) :
    (kernelOp Φ P ν r : X → ℝ) =ᵐ[P] fun x => ∫ x', kernelFun Φ ν x x' * r x' ∂P := by
  refine (coeFn_kernelOp Φ P ν r).trans (Filter.EventuallyEq.of_eq ?_)
  funext x
  simp only [analysis, kernelFun]
  have hr : Integrable (r : X → ℝ) P := (Lp.memLp r).integrable one_le_two
  /-- The integrand `(z, x') ↦ φ_z(x) φ_z(x') r(x')` is integrable on `ν ⊗ P`. -/
  have hint : Integrable (Function.uncurry fun z x' => Φ z x * (Φ z x' * r x')) (ν.prod P) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun z x' => Φ z x * (Φ z x' * r x'))
        (ν.prod P) := by
      have h1 : Measurable fun p : Z × X => Φ p.1 x := (Φ.measurable_swap x).comp measurable_fst
      have h2 : Measurable fun p : Z × X => Φ p.1 p.2 := Φ.measurable
      have h3 : AEStronglyMeasurable (fun p : Z × X => (r : X → ℝ) p.2) (ν.prod P) :=
        (Lp.memLp r).aestronglyMeasurable.comp_snd
      exact (h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul h3))
    refine (hr.norm.comp_snd ν).mono' hmeas (ae_of_all _ fun p => ?_)
    obtain ⟨z, x'⟩ := p
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    calc |Φ z x| * (|Φ z x'| * |(r : X → ℝ) x'|) ≤ 1 * (1 * |(r : X → ℝ) x'|) := by
          gcongr
          · exact Φ.abs_apply_le_one _ _
          · exact Φ.abs_apply_le_one _ _
      _ = |(r : X → ℝ) x'| := by ring
  calc ∫ z, Φ z x * ∫ x', Φ z x' * r x' ∂P ∂ν
      = ∫ z, ∫ x', Φ z x * (Φ z x' * r x') ∂P ∂ν := by
        simp_rw [integral_const_mul]
    _ = ∫ x', ∫ z, Φ z x * (Φ z x' * r x') ∂ν ∂P := integral_integral_swap hint
    _ = ∫ x', (∫ z, Φ z x * Φ z x' ∂ν) * r x' ∂P := by
        simp_rw [← mul_assoc, integral_mul_const]

end KernelFun

/-! ### Rotation invariance of the hidden law and zonality of the kernel -/

section Zonal

/-- Multiplication by a unit complex number (a rotation of the plane `ℂ = ℝ²`) preserves the
isotropic Gaussian `𝒩(0, σ_w² I₂)` (Mathlib's `stdGaussian_map` for the linear isometry
`rotation c`). -/
theorem weightLaw_map_mul (σw : ℝ) (c : Circle) :
    (weightLaw σw).map (fun w => (c : ℂ) * w) = weightLaw σw := by
  unfold weightLaw
  rw [Measure.map_map (measurable_const_mul _) (measurable_const_smul σw)]
  have h : (fun w : ℂ => (c : ℂ) * w) ∘ (fun w => σw • w) =
      (fun w => σw • w) ∘ ⇑(rotation c) := by
    funext w
    simp only [Function.comp, rotation_apply, Complex.real_smul]
    ring
  rw [h, ← Measure.map_map (measurable_const_smul σw) (rotation c).continuous.measurable,
    stdGaussian_map]

/-- **Rotation invariance of the hidden law**: `ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` is invariant
under `(w, b) ↦ (c w, b)` for every unit complex number `c`. -/
@[blueprint "lem:hidden-law-rotation"
  (statement := /-- The hidden law $\nu_0=\calN(0,\sigma_w^2I_2)\otimes\calN(0,\sigma_b^2)$ is
    invariant under the rotations $(w,b)\mapsto(Rw,b)$ of the weight, $R\in SO(2)$. -/)]
theorem hiddenLaw_map_rotate (σw σb : ℝ) (c : Circle) :
    (hiddenLaw σw σb).map (fun z : ℂ × ℝ => ((c : ℂ) * z.1, z.2)) = hiddenLaw σw σb := by
  unfold hiddenLaw
  have h : (fun z : ℂ × ℝ => ((c : ℂ) * z.1, z.2)) = Prod.map (fun w => (c : ℂ) * w) id := rfl
  rw [h, ← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id, weightLaw_map_mul,
    Measure.map_id]

theorem measurable_rotate (c : Circle) :
    Measurable fun z : ℂ × ℝ => ((c : ℂ) * z.1, z.2) :=
  (measurable_fst.const_mul _).prodMk measurable_snd

/-- Integrals against the hidden law are invariant under rotations of the weight. -/
theorem integral_hiddenLaw_rotate (σw σb : ℝ) (c : Circle) {F : ℂ × ℝ → ℝ} (hF : Measurable F) :
    ∫ z, F z ∂hiddenLaw σw σb = ∫ z, F ((c : ℂ) * z.1, z.2) ∂hiddenLaw σw σb := by
  conv_lhs => rw [← hiddenLaw_map_rotate σw σb c]
  exact integral_map (measurable_rotate c).aemeasurable hF.aestronglyMeasurable

/-- `⟪e^{iθ'} w, x(θ)⟫ = ⟪w, x(θ − θ')⟫`: rotating the weight is rotating the input
backwards. -/
theorem inner_mul_circlePoint (θ θ' : AddCircle (2 * π)) (w : ℂ) :
    ⟪(AddCircle.toCircle θ' : ℂ) * w, circlePoint θ⟫ = ⟪w, circlePoint (θ - θ')⟫ := by
  rw [Complex.inner, Complex.inner, circlePoint, circlePoint, sub_eq_add_neg,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj,
    map_mul]
  congr 1
  ring

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- The feature transforms under rotations of the weight:
`φ_{(e^{iθ'} w, b)}(θ) = φ_{(w, b)}(θ − θ')`. -/
theorem circleFeature_rotate (θ θ' : AddCircle (2 * π)) (w : ℂ) (b : ℝ) :
    circleFeature σ hσ hσ1 ((AddCircle.toCircle θ' : ℂ) * w, b) θ =
      circleFeature σ hσ hσ1 (w, b) (θ - θ') := by
  simp only [circleFeature_apply, inner_mul_circlePoint]

/-- **`thm:sphere` (i), the zonal form of the kernel**: `k_{ν₀}(x(θ), x(θ')) = κ(θ − θ')`, by
the rotation invariance of `ν₀`. -/
@[blueprint "thm:sphere-i-zonal"
  (statement := /-- $k_{\nu_0}(x(\theta),x(\theta'))=\kappa(\theta-\theta')$ with the zonal
    function $\kappa$ of Definition~\ref{def:zonal-kernel}: rotating the weight $w$ by the angle
    $\theta'$ leaves $\nu_0$ invariant and moves $x(\theta),x(\theta')$ to
    $x(\theta-\theta'),x(0)$. -/)]
theorem kernelFun_eq_zonalKernel (θ θ' : AddCircle (2 * π)) :
    kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) θ θ' =
      zonalKernel σ hσ hσ1 σw σb (θ - θ') := by
  unfold zonalKernel kernelFun
  rw [integral_hiddenLaw_rotate σw σb (AddCircle.toCircle θ')
    (F := fun z => circleFeature σ hσ hσ1 z θ * circleFeature σ hσ hσ1 z θ')
    (((circleFeature σ hσ hσ1).measurable_swap θ).mul
      ((circleFeature σ hσ hσ1).measurable_swap θ'))]
  congr 1
  funext z
  rw [circleFeature_rotate, circleFeature_rotate, sub_self]

/-- The zonal function is even: `κ(−φ) = κ(φ)` (symmetry of the kernel). -/
theorem zonalKernel_neg (φ : AddCircle (2 * π)) :
    zonalKernel σ hσ hσ1 σw σb (-φ) = zonalKernel σ hσ hσ1 σw σb φ := by
  have h1 := kernelFun_eq_zonalKernel σ hσ hσ1 σw σb 0 φ
  have h2 := kernelFun_eq_zonalKernel σ hσ hσ1 σw σb φ 0
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  rw [← h1, ← h2, kernelFun_comm]

theorem zonalKernel_eq_kernelFun_zero (φ : AddCircle (2 * π)) :
    zonalKernel σ hσ hσ1 σw σb φ = kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) 0 φ :=
  kernelFun_comm _ _ _ _

theorem measurable_zonalKernel : Measurable (zonalKernel σ hσ hσ1 σw σb) := by
  have h : zonalKernel σ hσ hσ1 σw σb =
      fun φ => kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) 0 φ :=
    funext (zonalKernel_eq_kernelFun_zero σ hσ hσ1 σw σb)
  rw [h]
  exact measurable_kernelFun_right _ _ 0

theorem abs_zonalKernel_le_one (φ : AddCircle (2 * π)) : |zonalKernel σ hσ hσ1 σw σb φ| ≤ 1 :=
  abs_kernelFun_le_one _ _ _ _

end Zonal

/-! ### The Fourier modes are eigenfunctions: `thm:sphere` (i) -/

section Eigen

theorem fourier_apply_add (n : ℤ) (x y : AddCircle (2 * π)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_apply_neg (n : ℤ) (x : AddCircle (2 * π)) :
    fourier n (-x) = conj (fourier n x) := by
  rw [fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, fourier_apply]

theorem fourier_apply_sub (n : ℤ) (x y : AddCircle (2 * π)) :
    fourier n (x - y) = fourier n x * conj (fourier n y) := by
  rw [sub_eq_add_neg, fourier_apply_add, fourier_apply_neg]

/-- The addition formula `cos(ℓ(θ − φ)) = cos(ℓθ) cos(ℓφ) + sin(ℓθ) sin(ℓφ)`. -/
theorem cosMode_sub (ℓ : ℤ) (x y : AddCircle (2 * π)) :
    cosMode ℓ (x - y) = cosMode ℓ x * cosMode ℓ y + sinMode ℓ x * sinMode ℓ y := by
  simp only [cosMode, sinMode, fourier_apply_sub, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The addition formula `sin(ℓ(θ − φ)) = sin(ℓθ) cos(ℓφ) − cos(ℓθ) sin(ℓφ)`. -/
theorem sinMode_sub (ℓ : ℤ) (x y : AddCircle (2 * π)) :
    sinMode ℓ (x - y) = sinMode ℓ x * cosMode ℓ y - cosMode ℓ x * sinMode ℓ y := by
  simp only [cosMode, sinMode, fourier_apply_sub, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem cosMode_neg (ℓ : ℤ) (x : AddCircle (2 * π)) : cosMode ℓ (-x) = cosMode ℓ x := by
  simp [cosMode]

theorem sinMode_neg (ℓ : ℤ) (x : AddCircle (2 * π)) : sinMode ℓ (-x) = -sinMode ℓ x := by
  simp [sinMode]

theorem cosMode_neg_index (ℓ : ℤ) (x : AddCircle (2 * π)) : cosMode (-ℓ) x = cosMode ℓ x := by
  simp [cosMode]

theorem sinMode_neg_index (ℓ : ℤ) (x : AddCircle (2 * π)) : sinMode (-ℓ) x = -sinMode ℓ x := by
  simp [sinMode]

theorem cosMode_zero (x : AddCircle (2 * π)) : cosMode 0 x = 1 := by simp [cosMode]

theorem sinMode_zero (x : AddCircle (2 * π)) : sinMode 0 x = 0 := by simp [sinMode]

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- The product of the zonal function with a bounded measurable function is integrable. -/
theorem integrable_zonalKernel_mul {g : AddCircle (2 * π) → ℝ} (hg : Measurable g)
    (hgb : ∀ θ, |g θ| ≤ 1) :
    Integrable (fun φ => zonalKernel σ hσ hσ1 σw σb φ * g φ) circleMeasure :=
  Integrable.of_bound ((measurable_zonalKernel σ hσ hσ1 σw σb).mul hg).aestronglyMeasurable 1
    (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (abs_zonalKernel_le_one σ hσ hσ1 σw σb φ) (abs_nonneg _) (hgb φ))

/-- The sine coefficients of the even function `κ` vanish. -/
theorem integral_zonalKernel_mul_sinMode (ℓ : ℤ) :
    ∫ φ, zonalKernel σ hσ hσ1 σw σb φ * sinMode ℓ φ ∂circleMeasure = 0 := by
  have h := integral_neg_eq_self (fun φ => zonalKernel σ hσ hσ1 σw σb φ * sinMode ℓ φ)
    circleMeasure
  simp only [zonalKernel_neg, sinMode_neg, mul_neg] at h
  rw [integral_neg] at h
  linarith

/-- The convolution of the zonal function with `cos(ℓ·)`: `∫ κ(θ − φ) cos(ℓφ) τ(dφ) = μ_ℓ cos(ℓθ)`
(translation invariance of `τ` and the addition formula). -/
theorem integral_zonalKernel_sub_mul_cosMode (θ : AddCircle (2 * π)) (ℓ : ℤ) :
    ∫ φ, zonalKernel σ hσ hσ1 σw σb (θ - φ) * cosMode ℓ φ ∂circleMeasure =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ * cosMode ℓ θ := by
  have h := integral_sub_left_eq_self
    (fun φ => zonalKernel σ hσ hσ1 σw σb φ * cosMode ℓ (θ - φ)) circleMeasure θ
  simp only [sub_sub_cancel] at h
  rw [h]
  have e : ∀ φ, zonalKernel σ hσ hσ1 σw σb φ * cosMode ℓ (θ - φ) =
      cosMode ℓ θ * (zonalKernel σ hσ hσ1 σw σb φ * cosMode ℓ φ) +
        sinMode ℓ θ * (zonalKernel σ hσ hσ1 σw σb φ * sinMode ℓ φ) := fun φ => by
    rw [cosMode_sub]; ring
  simp_rw [e]
  rw [integral_add ((integrable_zonalKernel_mul σ hσ hσ1 σw σb (continuous_cosMode ℓ).measurable
      (abs_cosMode_le_one ℓ)).const_mul _)
    ((integrable_zonalKernel_mul σ hσ hσ1 σw σb (continuous_sinMode ℓ).measurable
      (abs_sinMode_le_one ℓ)).const_mul _),
    integral_const_mul, integral_const_mul, integral_zonalKernel_mul_sinMode, mul_zero, add_zero,
    mercerEigenvalue, mul_comm]

/-- The convolution of the zonal function with `sin(ℓ·)`:
`∫ κ(θ − φ) sin(ℓφ) τ(dφ) = μ_ℓ sin(ℓθ)`. -/
theorem integral_zonalKernel_sub_mul_sinMode (θ : AddCircle (2 * π)) (ℓ : ℤ) :
    ∫ φ, zonalKernel σ hσ hσ1 σw σb (θ - φ) * sinMode ℓ φ ∂circleMeasure =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ * sinMode ℓ θ := by
  have h := integral_sub_left_eq_self
    (fun φ => zonalKernel σ hσ hσ1 σw σb φ * sinMode ℓ (θ - φ)) circleMeasure θ
  simp only [sub_sub_cancel] at h
  rw [h]
  have e : ∀ φ, zonalKernel σ hσ hσ1 σw σb φ * sinMode ℓ (θ - φ) =
      sinMode ℓ θ * (zonalKernel σ hσ hσ1 σw σb φ * cosMode ℓ φ) -
        cosMode ℓ θ * (zonalKernel σ hσ hσ1 σw σb φ * sinMode ℓ φ) := fun φ => by
    rw [sinMode_sub]; ring
  simp_rw [e]
  rw [integral_sub ((integrable_zonalKernel_mul σ hσ hσ1 σw σb (continuous_cosMode ℓ).measurable
      (abs_cosMode_le_one ℓ)).const_mul _)
    ((integrable_zonalKernel_mul σ hσ hσ1 σw σb (continuous_sinMode ℓ).measurable
      (abs_sinMode_le_one ℓ)).const_mul _),
    integral_const_mul, integral_const_mul, integral_zonalKernel_mul_sinMode, mul_zero, sub_zero,
    mercerEigenvalue, mul_comm]

/-- **`thm:sphere` (i), the cosine modes are eigenfunctions**: `K_{ν₀} cos(ℓ·) = μ_ℓ cos(ℓ·)`. -/
@[blueprint "thm:sphere-i"
  (statement := /-- $K_{\nu_0}$ is the convolution operator
    $g\mapsto\int\kappa(\theta-\theta')g(\theta')\,\tau(\dd\theta')$ on $L^2(\tau)$, so
    $\cos(\ell\theta)$ and $\sin(\ell\theta)$ are eigenfunctions with eigenvalue
    $\mu_\ell=\frac1{2\pi}\int_0^{2\pi}\tilde\kappa(\cos\phi)\cos(\ell\phi)\dd\phi$, the $\ell$th
    Fourier (cosine, by evenness) coefficient of $\kappa$:
    $K_{\nu_0}=\sum_\ell\mu_\ell P_\ell$. -/)]
theorem kernelOp_cosModeLp (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (cosModeLp ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • cosModeLp ℓ := by
  apply Lp.ext
  have h1 : (fun θ => ∫ θ', kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) θ θ' *
      (cosModeLp ℓ : AddCircle (2 * π) → ℝ) θ' ∂circleMeasure) =
      fun θ => mercerEigenvalue σ hσ hσ1 σw σb ℓ * cosMode ℓ θ := by
    funext θ
    rw [← integral_zonalKernel_sub_mul_cosMode σ hσ hσ1 σw σb θ ℓ]
    refine integral_congr_ae ((coeFn_cosModeLp ℓ).mono fun θ' h => ?_)
    dsimp only
    rw [h, kernelFun_eq_zonalKernel]
  refine (coeFn_kernelOp_eq_integral_kernelFun _ _ _ _).trans ?_
  rw [h1]
  refine ((Lp.coeFn_smul _ _).trans ?_).symm
  filter_upwards [coeFn_cosModeLp ℓ] with θ hθ
  simp [hθ]

/-- **`thm:sphere` (i), the sine modes are eigenfunctions**: `K_{ν₀} sin(ℓ·) = μ_ℓ sin(ℓ·)`. -/
theorem kernelOp_sinModeLp (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (sinModeLp ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • sinModeLp ℓ := by
  apply Lp.ext
  have h1 : (fun θ => ∫ θ', kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) θ θ' *
      (sinModeLp ℓ : AddCircle (2 * π) → ℝ) θ' ∂circleMeasure) =
      fun θ => mercerEigenvalue σ hσ hσ1 σw σb ℓ * sinMode ℓ θ := by
    funext θ
    rw [← integral_zonalKernel_sub_mul_sinMode σ hσ hσ1 σw σb θ ℓ]
    refine integral_congr_ae ((coeFn_sinModeLp ℓ).mono fun θ' h => ?_)
    dsimp only
    rw [h, kernelFun_eq_zonalKernel]
  refine (coeFn_kernelOp_eq_integral_kernelFun _ _ _ _).trans ?_
  rw [h1]
  refine ((Lp.coeFn_smul _ _).trans ?_).symm
  filter_upwards [coeFn_sinModeLp ℓ] with θ hθ
  simp [hθ]

/-- The real trigonometric system consists of eigenvectors: `K_{ν₀} e_ℓ = μ_ℓ e_ℓ`. -/
theorem kernelOp_trigMode (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • trigMode ℓ := by
  unfold trigMode
  split_ifs with h0
  · subst h0; exact kernelOp_cosModeLp σ hσ hσ1 σw σb 0
  · rw [map_smul, kernelOp_cosModeLp, smul_comm]
  · rw [map_smul, kernelOp_sinModeLp, smul_comm]

/-- `μ_{−ℓ} = μ_ℓ`. -/
theorem mercerEigenvalue_neg (ℓ : ℤ) :
    mercerEigenvalue σ hσ hσ1 σw σb (-ℓ) = mercerEigenvalue σ hσ hσ1 σw σb ℓ := by
  unfold mercerEigenvalue
  simp_rw [cosMode_neg_index]

end Eigen

/-! ### The real trigonometric system is an orthonormal basis of `L²(τ)` -/

section TrigBasis

theorem cosModeLp_neg_index (ℓ : ℤ) : cosModeLp (-ℓ) = cosModeLp ℓ := by
  apply Lp.ext
  filter_upwards [coeFn_cosModeLp (-ℓ), coeFn_cosModeLp ℓ] with θ h1 h2
  rw [h1, h2, cosMode_neg_index]

theorem sinModeLp_neg_index (ℓ : ℤ) : sinModeLp (-ℓ) = -sinModeLp ℓ := by
  apply Lp.ext
  filter_upwards [coeFn_sinModeLp (-ℓ), coeFn_sinModeLp ℓ, Lp.coeFn_neg (sinModeLp ℓ)]
    with θ h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2, sinMode_neg_index]

theorem sinModeLp_zero : sinModeLp 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_sinModeLp 0, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := circleMeasure)]
    with θ h1 h2
  rw [h1, h2, sinMode_zero, Pi.zero_apply]

/-- The complexification of `cos(ℓ·)` is `(e_ℓ + e_{−ℓ})/2` in `L²(τ; ℂ)`. -/
theorem ofRealCLM_compLp_cosModeLp (ℓ : ℤ) :
    Complex.ofRealCLM.compLp (cosModeLp ℓ) =
      (1 / 2 : ℂ) • (fourierLp 2 ℓ + fourierLp 2 (-ℓ) : Lp ℂ 2 circleMeasure) := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' (cosModeLp ℓ), coeFn_cosModeLp ℓ,
    Lp.coeFn_smul (1 / 2 : ℂ) (fourierLp 2 ℓ + fourierLp 2 (-ℓ) : Lp ℂ 2 circleMeasure),
    Lp.coeFn_add (fourierLp 2 ℓ : Lp ℂ 2 circleMeasure) (fourierLp 2 (-ℓ)),
    coeFn_fourierLp (T := 2 * π) 2 ℓ, coeFn_fourierLp (T := 2 * π) 2 (-ℓ)]
    with θ h1 h2 h3 h4 h5 h6
  rw [h1, h3, Pi.smul_apply, h4, Pi.add_apply, h5, h6, Complex.ofRealCLM_apply, h2, cosMode,
    fourier_neg, smul_eq_mul, Complex.add_conj]
  push_cast
  ring

/-- The complexification of `sin(ℓ·)` is `(e_ℓ − e_{−ℓ})/(2i)` in `L²(τ; ℂ)`. -/
theorem ofRealCLM_compLp_sinModeLp (ℓ : ℤ) :
    Complex.ofRealCLM.compLp (sinModeLp ℓ) =
      (-(I / 2) : ℂ) • (fourierLp 2 ℓ - fourierLp 2 (-ℓ) : Lp ℂ 2 circleMeasure) := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' (sinModeLp ℓ), coeFn_sinModeLp ℓ,
    Lp.coeFn_smul (-(I / 2) : ℂ) (fourierLp 2 ℓ - fourierLp 2 (-ℓ) : Lp ℂ 2 circleMeasure),
    Lp.coeFn_sub (fourierLp 2 ℓ : Lp ℂ 2 circleMeasure) (fourierLp 2 (-ℓ)),
    coeFn_fourierLp (T := 2 * π) 2 ℓ, coeFn_fourierLp (T := 2 * π) 2 (-ℓ)]
    with θ h1 h2 h3 h4 h5 h6
  rw [h1, h3, Pi.smul_apply, h4, Pi.sub_apply, h5, h6, Complex.ofRealCLM_apply, h2, sinMode,
    fourier_neg, smul_eq_mul, Complex.sub_conj]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The complex Fourier mode is `cos(ℓ·) + i sin(ℓ·)`. -/
theorem fourierLp_eq_compLp (ℓ : ℤ) :
    (fourierLp 2 ℓ : Lp ℂ 2 circleMeasure) =
      Complex.ofRealCLM.compLp (cosModeLp ℓ) + I • Complex.ofRealCLM.compLp (sinModeLp ℓ) := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' (cosModeLp ℓ),
    Complex.ofRealCLM.coeFn_compLp' (sinModeLp ℓ), coeFn_cosModeLp ℓ, coeFn_sinModeLp ℓ,
    coeFn_fourierLp (T := 2 * π) 2 ℓ,
    Lp.coeFn_add (Complex.ofRealCLM.compLp (cosModeLp ℓ))
      (I • Complex.ofRealCLM.compLp (sinModeLp ℓ)),
    Lp.coeFn_smul I (Complex.ofRealCLM.compLp (sinModeLp ℓ))]
    with θ h1 h2 h3 h4 h5 h6 h7
  rw [h5, h6, Pi.add_apply, h7, Pi.smul_apply, h1, h2, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, h3, h4, cosMode, sinMode, smul_eq_mul, mul_comm I,
    Complex.re_add_im]

theorem conj_two : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2

theorem inner_fourierLp (ℓ m : ℤ) :
    inner ℂ (fourierLp 2 ℓ : Lp ℂ 2 circleMeasure) (fourierLp 2 m) = if ℓ = m then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_fourier ℓ m

/-- `⟪cos(ℓ·), cos(m·)⟫ = (δ_{ℓm} + δ_{ℓ,−m})/2`. -/
theorem inner_cosModeLp_cosModeLp (ℓ m : ℤ) :
    ⟪cosModeLp ℓ, cosModeLp m⟫ =
      ((if ℓ = m then 1 else 0) + (if ℓ = -m then 1 else 0)) / 2 := by
  have h := inner_ofRealCLM_compLp (cosModeLp ℓ) (cosModeLp m)
  rw [ofRealCLM_compLp_cosModeLp, ofRealCLM_compLp_cosModeLp, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, inner_fourierLp, inner_fourierLp,
    inner_fourierLp, inner_fourierLp] at h
  have e1 : (-ℓ = m) ↔ (ℓ = -m) := neg_eq_iff_eq_neg
  have e2 : (-ℓ = -m) ↔ (ℓ = m) := neg_inj
  simp only [e1, e2] at h
  apply Complex.ofReal_injective
  rw [← h]
  split_ifs <;> simp [conj_two] <;> norm_num

/-- `⟪sin(ℓ·), sin(m·)⟫ = (δ_{ℓm} − δ_{ℓ,−m})/2`. -/
theorem inner_sinModeLp_sinModeLp (ℓ m : ℤ) :
    ⟪sinModeLp ℓ, sinModeLp m⟫ =
      ((if ℓ = m then 1 else 0) - (if ℓ = -m then 1 else 0)) / 2 := by
  have h := inner_ofRealCLM_compLp (sinModeLp ℓ) (sinModeLp m)
  rw [ofRealCLM_compLp_sinModeLp, ofRealCLM_compLp_sinModeLp, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_fourierLp, inner_fourierLp,
    inner_fourierLp, inner_fourierLp] at h
  have e1 : (-ℓ = m) ↔ (ℓ = -m) := neg_eq_iff_eq_neg
  have e2 : (-ℓ = -m) ↔ (ℓ = m) := neg_inj
  simp only [e1, e2] at h
  apply Complex.ofReal_injective
  rw [← h]
  split_ifs <;> simp [conj_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- `⟪cos(ℓ·), sin(m·)⟫ = 0`. -/
theorem inner_cosModeLp_sinModeLp (ℓ m : ℤ) : ⟪cosModeLp ℓ, sinModeLp m⟫ = 0 := by
  have h := inner_ofRealCLM_compLp (cosModeLp ℓ) (sinModeLp m)
  rw [ofRealCLM_compLp_cosModeLp, ofRealCLM_compLp_sinModeLp, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, inner_sub_right, inner_fourierLp, inner_fourierLp,
    inner_fourierLp, inner_fourierLp] at h
  have e1 : (-ℓ = m) ↔ (ℓ = -m) := neg_eq_iff_eq_neg
  have e2 : (-ℓ = -m) ↔ (ℓ = m) := neg_inj
  simp only [e1, e2] at h
  apply Complex.ofReal_injective
  rw [← h]
  split_ifs <;> simp

theorem inner_sinModeLp_cosModeLp (ℓ m : ℤ) : ⟪sinModeLp ℓ, cosModeLp m⟫ = 0 := by
  rw [real_inner_comm, inner_cosModeLp_sinModeLp]

/-- **Orthonormality of the real trigonometric system.** -/
@[blueprint "lem:trig-orthonormal"
  (statement := /-- The real trigonometric system $(e_\ell)_{\ell\in\mathbb Z}$ of
    Definition~\ref{def:trig-system} is orthonormal in $L^2(\tau)$. -/)]
theorem orthonormal_trigMode : Orthonormal ℝ trigMode := by
  rw [orthonormal_iff_ite]
  intro ℓ m
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold trigMode
  rcases lt_trichotomy ℓ 0 with hℓ | rfl | hℓ <;> rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp only [hℓ.ne, hm.ne, hℓ.not_gt, hm.not_gt, if_false, inner_smul_left, inner_smul_right,
      inner_sinModeLp_sinModeLp, conj_trivial]
    have : ℓ ≠ -m := by omega
    simp only [this, if_false, sub_zero]
    split_ifs <;> simp [← mul_assoc, h2]
  · simp [hℓ.ne, hℓ.not_gt, inner_smul_left, inner_sinModeLp_cosModeLp]
  · simp only [hℓ.ne, hm.ne', hℓ.not_gt, hm, if_false, if_true, inner_smul_left, inner_smul_right,
      inner_sinModeLp_cosModeLp, conj_trivial, mul_zero]
    have : ℓ ≠ m := by omega
    simp [this]
  · simp [hm.ne, hm.ne', hm.not_gt, inner_smul_right, inner_cosModeLp_sinModeLp]
  · simp only [if_true, inner_cosModeLp_cosModeLp]
    norm_num
  · simp only [hm.ne', hm, if_true, if_false, inner_smul_right, inner_cosModeLp_cosModeLp]
    have h1 : (0 : ℤ) ≠ m := hm.ne
    have h3 : (0 : ℤ) ≠ -m := by omega
    simp [h1, h3]
  · simp only [hℓ.ne', hm.ne, hℓ, hm.not_gt, if_false, if_true, inner_smul_left, inner_smul_right,
      inner_cosModeLp_sinModeLp, conj_trivial, mul_zero]
    have : ℓ ≠ m := by omega
    simp [this]
  · simp only [hℓ.ne', hℓ, if_true, if_false, inner_smul_left, inner_cosModeLp_cosModeLp,
      conj_trivial]
    have h1 : ℓ ≠ 0 := hℓ.ne'
    simp [h1]
  · simp only [hℓ.ne', hm.ne', hℓ, hm, if_false, if_true, inner_smul_left, inner_smul_right,
      inner_cosModeLp_cosModeLp, conj_trivial]
    have : ℓ ≠ -m := by omega
    simp only [this, if_false, add_zero]
    split_ifs <;> simp [← mul_assoc, h2]

/-- A function orthogonal to all the real trigonometric modes vanishes: from the completeness of
Mathlib's complex Fourier basis, through the complexification `L²(τ; ℝ) → L²(τ; ℂ)`. -/
theorem eq_zero_of_forall_inner_trigMode (g : Lp ℝ 2 circleMeasure)
    (hg : ∀ ℓ, ⟪trigMode ℓ, g⟫ = 0) : g = 0 := by
  /-- Step 1: `g ⊥ cos(ℓ·)` and `g ⊥ sin(ℓ·)` for every `ℓ ∈ ℤ`. -/
  have hc : ∀ ℓ, ⟪cosModeLp ℓ, g⟫ = 0 := by
    intro ℓ
    rcases lt_trichotomy ℓ 0 with hℓ | rfl | hℓ
    · have h := hg (-ℓ)
      have h' : (0 : ℤ) < -ℓ := by omega
      simp only [trigMode, h'.ne', h', if_false, if_true, inner_smul_left, cosModeLp_neg_index,
        conj_trivial, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (by positivity)
      · exact h
    · simpa [trigMode] using hg 0
    · have h := hg ℓ
      simp only [trigMode, hℓ.ne', hℓ, if_false, if_true, inner_smul_left, conj_trivial,
        mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (by positivity)
      · exact h
  have hs : ∀ ℓ, ⟪sinModeLp ℓ, g⟫ = 0 := by
    intro ℓ
    rcases lt_trichotomy ℓ 0 with hℓ | rfl | hℓ
    · have h := hg ℓ
      simp only [trigMode, hℓ.ne, hℓ.not_gt, if_false, inner_smul_left, conj_trivial,
        mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (by positivity)
      · exact h
    · simp [sinModeLp_zero]
    · have h := hg (-ℓ)
      have h' : -ℓ < 0 := by omega
      simp only [trigMode, h'.ne, h'.not_gt, if_false, inner_smul_left, sinModeLp_neg_index,
        inner_neg_left, conj_trivial, mul_eq_zero, neg_eq_zero] at h
      rcases h with h | h
      · exact absurd h (by positivity)
      · exact h
  /-- Step 2: all the complex Fourier coefficients of the complexification vanish. -/
  set G := Complex.ofRealCLM.compLp g with hG_def
  have hG : ∀ ℓ, (fourierBasis (T := 2 * π)).repr G ℓ = 0 := by
    intro ℓ
    rw [HilbertBasis.repr_apply_apply, coe_fourierBasis, fourierLp_eq_compLp, inner_add_left,
      inner_smul_left, hG_def, inner_ofRealCLM_compLp, inner_ofRealCLM_compLp, hc, hs]
    simp
  have hG0 : G = 0 := by
    have : (fourierBasis (T := 2 * π)).repr G = 0 :=
      lp.ext (funext fun ℓ => (hG ℓ).trans (by simp))
    exact (fourierBasis (T := 2 * π)).repr.map_eq_zero_iff.mp this
  /-- Step 3: the complexification is isometric. -/
  have hn : ‖g‖ = 0 := by
    rw [← norm_ofRealCLM_compLp g, ← hG_def, hG0, norm_zero]
  exact norm_eq_zero.mp hn

theorem orthogonal_span_trigMode_eq_bot :
    (Submodule.span ℝ (Set.range trigMode))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  refine eq_zero_of_forall_inner_trigMode g fun ℓ => ?_
  exact (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span (Set.mem_range_self ℓ))

/-- **The real trigonometric system is an orthonormal basis of `L²(τ)`.** -/
@[blueprint "lem:trig-basis"
  (statement := /-- The real trigonometric system $(e_\ell)_{\ell\in\mathbb Z}$ is an
    orthonormal basis of $L^2(\tau)$: a function orthogonal to all $\cos(\ell\theta)$,
    $\sin(\ell\theta)$ has vanishing complex Fourier coefficients, hence vanishes. -/)]
def trigBasis : HilbertBasis ℤ ℝ (Lp ℝ 2 circleMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_trigMode orthogonal_span_trigMode_eq_bot

@[simp] theorem coe_trigBasis : ⇑trigBasis = trigMode :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end TrigBasis

/-! ### The singular system of `S_ν` from an eigenbasis of `K_ν`: `lem:singular-system` -/

section SingularSystem

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (ν : Measure Z)
  [IsProbabilityMeasure ν]
variable {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 P)) (μ : ι → ℝ)

theorem rpow_half_sq {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ht]

theorem rpow_half_mul_self {t : ℝ} (ht : 0 ≤ t) : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
  rw [← sq, rpow_half_sq ht]

/-- The singular vectors `v_i = μ_i^{-1/2} S_ν* e_i` (`μ_i ≠ 0`) of the synthesis operator, for a
Hilbert basis `(e_i)` of eigenvectors of `K_ν` with eigenvalues `μ_i`. -/
@[blueprint "def:singular-system"
  (statement := /-- Let $(e_i)_{i\in I}$ be an orthonormal basis of $L^2(P_X)$ with
    $K_\nu e_i=\mu_ie_i$. The \emph{singular vectors} of $S_\nu$ are
    $v_i:=\mu_i^{-1/2}S_\nu^*e_i$ for $\mu_i\ne0$. -/)]
def singularVec (i : {i : ι // μ i ≠ 0}) : Lp ℝ 2 ν :=
  (μ i.1 ^ (1 / 2 : ℝ))⁻¹ • synthesisAdjoint Φ P ν (e i.1)

variable {μ} (hK : ∀ i, kernelOp Φ P ν (e i) = μ i • e i)
include hK

/-- The eigen-equation in the form `(S_ν*)* S_ν* e_i = μ_i e_i`. -/
theorem adjoint_synthesisAdjoint_basis (i : ι) :
    ContinuousLinearMap.adjoint (synthesisAdjoint Φ P ν) (synthesisAdjoint Φ P ν (e i)) =
      μ i • e i := by
  rw [synthesisAdjoint, ContinuousLinearMap.adjoint_adjoint]
  exact hK i

/-- `μ_i = ‖S_ν* e_i‖² ≥ 0`. -/
theorem eigen_nonneg (i : ι) : 0 ≤ μ i := by
  rw [← HilbertBasis.norm_map_sq_eq e (adjoint_synthesisAdjoint_basis Φ P ν e hK) i]
  exact sq_nonneg _

/-- `μ_i = ‖S_ν* e_i‖² ≤ ‖S_ν*‖² ≤ 1`. -/
theorem eigen_le_one (i : ι) : μ i ≤ 1 := by
  rw [← HilbertBasis.norm_map_sq_eq e (adjoint_synthesisAdjoint_basis Φ P ν e hK) i]
  have h : ‖synthesisAdjoint Φ P ν (e i)‖ ≤ 1 :=
    calc ‖synthesisAdjoint Φ P ν (e i)‖ ≤ ‖synthesisAdjoint Φ P ν‖ * ‖e i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := by
          rw [e.orthonormal.1 i]
          exact mul_le_mul_of_nonneg_right (norm_synthesisAdjoint_le Φ P ν) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (synthesisAdjoint Φ P ν (e i))]

/-- `S_ν* e_i = 0` when `μ_i = 0`. -/
theorem synthesisAdjoint_basis_eq_zero {i : ι} (h : μ i = 0) :
    synthesisAdjoint Φ P ν (e i) = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff,
    HilbertBasis.norm_map_sq_eq e (adjoint_synthesisAdjoint_basis Φ P ν e hK), h]

omit hK in
theorem inner_synthesis_basis (u : Lp ℝ 2 ν) (i : ι) :
    ⟪synthesis Φ P ν u, e i⟫ = ⟪u, synthesisAdjoint Φ P ν (e i)⟫ := by
  rw [synthesisAdjoint, ContinuousLinearMap.adjoint_inner_right]

omit hK in
theorem synthesis_synthesisAdjoint_apply (r : Lp ℝ 2 P) :
    synthesis Φ P ν (synthesisAdjoint Φ P ν r) = kernelOp Φ P ν r := rfl

/-- The singular vectors are orthonormal:
`⟪S_ν* e_i, S_ν* e_j⟫ = ⟪e_i, K_ν e_j⟫ = μ_j δ_{ij}`. -/
theorem orthonormal_singularVec : Orthonormal ℝ (singularVec Φ P ν e μ) :=
  HilbertBasis.orthonormal_normalized_map e (adjoint_synthesisAdjoint_basis Φ P ν e hK)
    (eigen_nonneg Φ P ν e hK)

/-- `S_ν v_i = μ_i^{1/2} e_i`. -/
theorem synthesis_singularVec (i : {i : ι // μ i ≠ 0}) :
    synthesis Φ P ν (singularVec Φ P ν e μ i) = μ i.1 ^ (1 / 2 : ℝ) • e i.1 := by
  unfold singularVec
  rw [map_smul, synthesis_synthesisAdjoint_apply, hK, smul_smul]
  congr 1
  have hpos : 0 < μ i.1 := lt_of_le_of_ne (eigen_nonneg Φ P ν e hK i.1) (Ne.symm i.2)
  have hne : μ i.1 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hne, rpow_half_mul_self hpos.le]

/-- **`lem:singular-system`, necessity.** If `f = S_ν u`, then `⟪f, e_i⟫ = 0` where `μ_i = 0`
and `∑ μ_i^{-1} ⟪f, e_i⟫² ≤ ‖u‖² < ∞` (Bessel's inequality for the singular vectors, since
`μ_i^{-1/2} ⟪f, e_i⟫ = ⟪u, v_i⟫`). -/
theorem summable_of_representable {f : Lp ℝ 2 P} (hf : Representable Φ P ν f) :
    (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧ Summable fun i => (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 := by
  classical
  obtain ⟨u, rfl⟩ := (representable_iff Φ P ν f).mp hf
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [inner_synthesis_basis, synthesisAdjoint_basis_eq_zero Φ P ν e hK hi, inner_zero_right]
  · have hv := orthonormal_singularVec Φ P ν e hK
    refine summable_of_sum_le (fun i => mul_nonneg (inv_nonneg.mpr (eigen_nonneg Φ P ν e hK i))
      (sq_nonneg _)) (c := ‖u‖ ^ 2) fun t => ?_
    calc ∑ i ∈ t, (μ i)⁻¹ * ⟪synthesis Φ P ν u, e i⟫ ^ 2
        = ∑ i ∈ t.filter (fun i => μ i ≠ 0),
            ((μ i ^ (1 / 2 : ℝ))⁻¹ * ⟪u, synthesisAdjoint Φ P ν (e i)⟫) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : μ i = 0
          · simp [h]
          · rw [if_pos h, inner_synthesis_basis, mul_pow, inv_pow,
              rpow_half_sq (eigen_nonneg Φ P ν e hK i)]
      _ = ∑ j ∈ t.subtype (fun i => μ i ≠ 0),
            ((μ j.1 ^ (1 / 2 : ℝ))⁻¹ * ⟪u, synthesisAdjoint Φ P ν (e j.1)⟫) ^ 2 :=
          (Finset.sum_subtype_eq_sum_filter _).symm
      _ = ∑ j ∈ t.subtype (fun i => μ i ≠ 0), ⟪singularVec Φ P ν e μ j, u⟫ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by
            simp only [singularVec, real_inner_smul_left]
            congr 2
            exact real_inner_comm _ _
      _ ≤ ‖u‖ ^ 2 := by
          have hb := hv.sum_inner_products_le (s := t.subtype fun i => μ i ≠ 0) u
          simpa only [Real.norm_eq_abs, sq_abs] using hb

/-- **`lem:singular-system`, sufficiency and the explicit representer.** If `⟪f, e_i⟫ = 0` where
`μ_i = 0` and `∑ μ_i^{-1} ⟪f, e_i⟫² < ∞`, then `u = ∑ μ_i^{-1} ⟪f, e_i⟫ S_ν* e_i` converges in
`L²(ν)` (orthogonal terms), `S_ν u = f`, `u ∈ (ker S_ν)ᗮ` and `‖u‖² = ∑ μ_i^{-1} ⟪f, e_i⟫²`. -/
theorem exists_representer_of_summable (f : Lp ℝ 2 P) (h0 : ∀ i, μ i = 0 → ⟪f, e i⟫ = 0)
    (hs : Summable fun i => (μ i)⁻¹ * ⟪f, e i⟫ ^ 2) :
    ∃ u : Lp ℝ 2 ν, synthesis Φ P ν u = f ∧ u ∈ ((synthesis Φ P ν).ker)ᗮ ∧
      HasSum (fun i => ((μ i)⁻¹ * ⟪f, e i⟫) • synthesisAdjoint Φ P ν (e i)) u ∧
      ‖u‖ ^ 2 = ∑' i, (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 := by
  classical
  set g : ι → ℝ := fun i => (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 with hg_def
  have hg0 : ∀ i, 0 ≤ g i := fun i =>
    mul_nonneg (inv_nonneg.mpr (eigen_nonneg Φ P ν e hK i)) (sq_nonneg _)
  have hg_zero : ∀ i, μ i = 0 → g i = 0 := fun i hi => by simp [hg_def, hi]
  set c : {i : ι // μ i ≠ 0} → ℝ := fun i => (μ i.1 ^ (1 / 2 : ℝ))⁻¹ * ⟪f, e i.1⟫ with hc_def
  have hc_sq : ∀ i, c i ^ 2 = g i.1 := fun i => by
    simp only [hc_def, hg_def, mul_pow, inv_pow, rpow_half_sq (eigen_nonneg Φ P ν e hK i.1)]
  /-- Step 1: the coefficients `c_i = μ_i^{-1/2} ⟪f, e_i⟫` are in `ℓ²`. -/
  have hsum_le : ∀ t : Finset {i : ι // μ i ≠ 0}, ∑ i ∈ t, c i ^ 2 ≤ ∑' i, g i := by
    intro t
    calc ∑ i ∈ t, c i ^ 2 = ∑ i ∈ t, g i.1 := Finset.sum_congr rfl fun i _ => hc_sq i
      _ ≤ ∑' i : {i : ι // μ i ≠ 0}, g i.1 :=
          (hs.subtype fun i => μ i ≠ 0).sum_le_tsum t fun i _ => hg0 i.1
      _ ≤ ∑' i, g i := hs.tsum_subtype_le g _ hg0
  have hmem : Memℓp c 2 := by
    refine memℓp_gen' (C := ∑' i, g i) fun t => ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    exact hsum_le t
  set cl : lp (fun _ : {i : ι // μ i ≠ 0} => ℝ) 2 := ⟨c, hmem⟩ with hcl_def
  have hv := orthonormal_singularVec Φ P ν e hK
  /-- Step 2: the sum `u = ∑ c_i v_i` of the orthonormal family. -/
  set u := hv.orthogonalFamily.linearIsometry cl with hu_def
  have hsum : HasSum (fun i => c i • singularVec Φ P ν e μ i) u := by
    have h := hv.orthogonalFamily.hasSum_linearIsometry cl
    simpa only [LinearIsometry.toSpanSingleton_apply] using h
  have hterm : ∀ i : {i : ι // μ i ≠ 0}, c i • singularVec Φ P ν e μ i =
      ((μ i.1)⁻¹ * ⟪f, e i.1⟫) • synthesisAdjoint Φ P ν (e i.1) := by
    intro i
    simp only [singularVec, smul_smul, hc_def]
    congr 1
    have ha : (μ i.1)⁻¹ = (μ i.1 ^ (1 / 2 : ℝ))⁻¹ * (μ i.1 ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← mul_inv, rpow_half_mul_self (eigen_nonneg Φ P ν e hK i.1)]
    rw [ha]
    ring
  set F : ι → Lp ℝ 2 ν := fun i => ((μ i)⁻¹ * ⟪f, e i⟫) • synthesisAdjoint Φ P ν (e i) with hF_def
  have hF_zero : ∀ i, μ i = 0 → F i = 0 := fun i hi => by simp [hF_def, hi]
  have hsum' : HasSum F u := by
    have h : HasSum (F ∘ (Subtype.val : {i : ι | μ i ≠ 0} → ι)) u := by
      refine hsum.congr_fun fun i => ?_
      simp only [Function.comp, hF_def, hterm]
    rw [hasSum_subtype_iff_indicator] at h
    convert h using 1
    funext i
    by_cases hi : μ i = 0
    · simp [Set.indicator, hi, hF_zero i hi]
    · simp [Set.indicator, hi]
  /-- Step 3: `S_ν u = ∑ ⟪f, e_i⟫ e_i = f`, termwise since `S_ν` is bounded. -/
  have hSu : synthesis Φ P ν u = f := by
    have h1 := (synthesis Φ P ν).hasSum hsum'
    have h2 : HasSum (fun i => ⟪e i, f⟫ • e i) f := by
      simpa only [e.repr_apply_apply] using e.hasSum_repr f
    refine h1.unique ?_
    convert h2 using 1
    funext i
    simp only [hF_def, map_smul, synthesis_synthesisAdjoint_apply, hK, smul_smul]
    have h0' : ∀ i, μ i = 0 → ⟪e i, f⟫ = 0 := fun i hi => by
      rw [real_inner_comm]; exact h0 i hi
    by_cases hi : μ i = 0
    · simp [hi, h0 i hi, h0' i hi]
    · congr 1
      rw [real_inner_comm]
      field_simp
  /-- Step 4: `u ∈ closure (ran S_ν*) = (ker S_ν)ᗮ`. -/
  have hmem_u : u ∈ ((synthesis Φ P ν).ker)ᗮ := by
    rw [orthogonal_ker_synthesis, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto hsum' (Eventually.of_forall fun t => ?_)
    rw [SetLike.mem_coe]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨e i, rfl⟩)
  /-- Step 5: `‖u‖² = ‖c‖²_{ℓ²} = ∑ μ_i^{-1} ⟪f, e_i⟫²`. -/
  have hnorm : ‖u‖ ^ 2 = ∑' i, g i := by
    have h1 : ‖u‖ = ‖cl‖ := hv.orthogonalFamily.linearIsometry.norm_map cl
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) cl
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h2
    rw [h1, h2]
    have h3 : ∀ i, (cl : {i : ι // μ i ≠ 0} → ℝ) i = c i := fun i => rfl
    simp_rw [h3, hc_sq]
    have h4 : ∑' i : {i : ι // μ i ≠ 0}, g i = ∑' i, ({i : ι | μ i ≠ 0} : Set ι).indicator g i :=
      tsum_subtype ({i : ι | μ i ≠ 0} : Set ι) g
    rw [h4]
    congr 1
    funext i
    by_cases hi : μ i = 0
    · simp [Set.indicator, hi, hg_zero i hi]
    · simp [Set.indicator, hi]
  exact ⟨u, hSu, hmem_u, hsum', hnorm⟩

/-- **`lem:singular-system`: representability through the eigenbasis.** For a Hilbert basis
`(e_i)` of `L²(P)` of eigenvectors of `K_ν = S_ν S_ν*`, `K_ν e_i = μ_i e_i`,
`f ∈ ran S_ν ⟺ ∑ μ_i^{-1} ⟪f, e_i⟫² < ∞` (and `⟪f, e_i⟫ = 0` where `μ_i = 0`, a vacuous
condition when all `μ_i > 0`). -/
@[blueprint "lem:singular-system"
  (statement := /-- Let $(e_i)_{i\in I}$ be an orthonormal basis of $L^2(P_X)$ with
    $K_\nu e_i=\mu_ie_i$ (so $\mu_i=\|S_\nu^*e_i\|^2\in[0,1]$). Then
    $f\in\ran S_\nu\iff\sum_i\mu_i^{-1}\langle f,e_i\rangle^2<\infty$ and
    $\langle f,e_i\rangle=0$ whenever $\mu_i=0$. In that case
    $u_0^\dagger=S_\nu^\dagger f=\sum_i\mu_i^{-1}\langle f,e_i\rangle S_\nu^*e_i$, the series
    converging in $L^2(\nu)$ with mutually orthogonal terms, and
    $\|u_0^\dagger\|^2_{L^2(\nu)}=\sum_i\mu_i^{-1}\langle f,e_i\rangle^2$.
    (Singular system: $v_i:=\mu_i^{-1/2}S_\nu^*e_i$ is orthonormal with
    $S_\nu v_i=\mu_i^{1/2}e_i$; ``$\Rightarrow$'' is Bessel's inequality for
    $\mu_i^{-1/2}\langle S_\nu u,e_i\rangle=\langle u,v_i\rangle$, ``$\Leftarrow$'' is the
    termwise synthesis of $u=\sum_i\mu_i^{-1/2}\langle f,e_i\rangle v_i$, which lies in
    $\overline{\ran S_\nu^*}=(\ker S_\nu)^\perp$.) -/)]
theorem representable_iff_of_eigenbasis (f : Lp ℝ 2 P) :
    Representable Φ P ν f ↔
      (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧ Summable fun i => (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 := by
  refine ⟨summable_of_representable Φ P ν e hK, fun ⟨h0, hs⟩ => ?_⟩
  obtain ⟨u, hu, -, -, -⟩ := exists_representer_of_summable Φ P ν e hK f h0 hs
  exact (representable_iff Φ P ν f).mpr ⟨u, hu⟩

/-- **`lem:singular-system`, the explicit canonical ridgelet transform.** Under (R),
`u₀† = ∑ μ_i^{-1} ⟪f, e_i⟫ S_ν* e_i` in `L²(ν)`. -/
theorem hasSum_canonicalRidgelet_of_eigenbasis {f : Lp ℝ 2 P} (hf : Representable Φ P ν f) :
    HasSum (fun i => ((μ i)⁻¹ * ⟪f, e i⟫) • synthesisAdjoint Φ P ν (e i))
      (canonicalRidgelet Φ P ν f) := by
  obtain ⟨h0, hs⟩ := summable_of_representable Φ P ν e hK hf
  obtain ⟨u, hu, hmem, hsum, -⟩ := exists_representer_of_summable Φ P ν e hK f h0 hs
  rwa [eq_canonicalRidgelet_of_mem_orthogonal Φ P ν hu hmem] at hsum

/-- **`lem:singular-system`, the norm of the canonical ridgelet transform.** Under (R),
`‖u₀†‖² = ∑ μ_i^{-1} ⟪f, e_i⟫²`. -/
theorem norm_sq_canonicalRidgelet_of_eigenbasis {f : Lp ℝ 2 P} (hf : Representable Φ P ν f) :
    ‖canonicalRidgelet Φ P ν f‖ ^ 2 = ∑' i, (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 := by
  obtain ⟨h0, hs⟩ := summable_of_representable Φ P ν e hK hf
  obtain ⟨u, hu, hmem, -, hnorm⟩ := exists_representer_of_summable Φ P ν e hK f h0 hs
  rwa [eq_canonicalRidgelet_of_mem_orthogonal Φ P ν hu hmem] at hnorm

end SingularSystem

/-! ### `thm:sphere` on the circle -/

section Sphere

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- `K_{ν₀} e_ℓ = μ_ℓ e_ℓ` for the trigonometric basis. -/
theorem kernelOp_trigBasis (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigBasis ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • trigBasis ℓ := by
  simp only [coe_trigBasis]
  exact kernelOp_trigMode σ hσ hσ1 σw σb ℓ

/-- **`thm:sphere` (i), the Mercer eigenvalues are nonnegative**: `μ_ℓ = ‖S_{ν₀}* e_ℓ‖² ≥ 0`. -/
@[blueprint "thm:sphere-i-nonneg"
  (statement := /-- $0\le\mu_\ell\le1$ for every $\ell$: $\mu_\ell=\|S_{\nu_0}^*e_\ell\|^2$ and
    $\|S_{\nu_0}^*\|\le1$. -/)]
theorem mercerEigenvalue_nonneg (ℓ : ℤ) : 0 ≤ mercerEigenvalue σ hσ hσ1 σw σb ℓ :=
  eigen_nonneg _ _ _ trigBasis (kernelOp_trigBasis σ hσ hσ1 σw σb) ℓ

theorem mercerEigenvalue_le_one (ℓ : ℤ) : mercerEigenvalue σ hσ hσ1 σw σb ℓ ≤ 1 :=
  eigen_le_one _ _ _ trigBasis (kernelOp_trigBasis σ hσ hσ1 σw σb) ℓ

/-- `(S* e_ℓ)(w, b) = ∫ σ(w·x(θ) − b) e_ℓ(θ) τ(dθ)`, `ν₀`-a.e.: the second formula of
(eq. u-dagger-explicit). -/
theorem coeFn_synthesisAdjoint_trigMode (ℓ : ℤ) :
    (synthesisAdjoint (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ) :
      ℂ × ℝ → ℝ) =ᵐ[hiddenLaw σw σb]
      fun z => ∫ θ, σ (⟪z.1, circlePoint θ⟫ - z.2) * (trigMode ℓ : AddCircle (2 * π) → ℝ) θ
        ∂circleMeasure :=
  coeFn_synthesisAdjoint _ _ _ _

/-- **`thm:sphere` (iii), representability (general form).** `f ∈ ran S_{ν₀}` if and only if
`∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫² < ∞` and `⟪f, e_ℓ⟫ = 0` whenever `μ_ℓ = 0`; the second condition is
vacuous when all `μ_ℓ > 0` (`thm:sphere-iii`).  Here `∑_{ℓ ∈ ℤ} μ_ℓ^{-1} ⟪f, e_ℓ⟫²
= ∑_{ℓ ≥ 0} μ_ℓ^{-1} ‖P_ℓ f‖²` since `‖P_ℓ f‖² = ⟪f, e_ℓ⟫² + ⟪f, e_{−ℓ}⟫²` and `μ_{−ℓ} = μ_ℓ`. -/
theorem representable_iff_summable (f : Lp ℝ 2 circleMeasure) :
    Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f ↔
      (∀ ℓ, mercerEigenvalue σ hσ hσ1 σw σb ℓ = 0 → ⟪f, trigMode ℓ⟫ = 0) ∧
        Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2 := by
  have h := representable_iff_of_eigenbasis _ _ _ trigBasis (kernelOp_trigBasis σ hσ hσ1 σw σb) f
  simpa only [coe_trigBasis] using h

/-- **`thm:sphere` (iii), representability.** When all Mercer eigenvalues are positive (which is
the case for `σ_b > 0` and a non-polynomial activation, `thm:sphere-ii`),
`f ∈ ran S_{ν₀} ⟺ ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫² < ∞` (eq. R-explicit). -/
@[blueprint "thm:sphere-iii"
  (statement := /-- Assume $\mu_\ell>0$ for all $\ell$ (by (ii) this holds when $\sigma_b>0$ and
    $\sigma$ is not a polynomial). Then
    $f\in\ran S_{\nu_0}\iff\sum_{\ell\ge0}\mu_\ell^{-1}\|P_\ell f\|^2_{L^2(\tau)}<\infty$,
    where $\|P_\ell f\|^2=\langle f,e_\ell\rangle^2+\langle f,e_{-\ell}\rangle^2$ in the real
    trigonometric basis $(e_\ell)_{\ell\in\mathbb Z}$ of Definition~\ref{def:trig-system}, i.e.\
    $\sum_{\ell\in\mathbb Z}\mu_\ell^{-1}\langle f,e_\ell\rangle^2<\infty$.
    (Lemma~\ref{lem:singular-system} for the eigenbasis of Theorem~\ref{thm:sphere-i}.) -/)]
theorem representable_iff_summable_of_pos (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ)
    (f : Lp ℝ 2 circleMeasure) :
    Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f ↔
      Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2 := by
  rw [representable_iff_summable]
  exact ⟨fun h => h.2, fun h => ⟨fun ℓ hℓ => absurd hℓ (hpos ℓ).ne', h⟩⟩

/-- **`thm:sphere` (iii), the explicit canonical ridgelet transform.** Under (R),
`u₀† = ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫ S* e_ℓ` in `L²(ν₀)` (eq. u-dagger-explicit), the terms being
mutually orthogonal, with `(S* e_ℓ)(w, b) = ∫ σ(w·x(θ) − b) e_ℓ(θ) τ(dθ)`
(`coeFn_synthesisAdjoint_trigMode`). -/
@[blueprint "thm:sphere-iii-udagger"
  (statement := /-- Under (R), $u_0^\dagger=S_{\nu_0}^\dagger f=\sum_{\ell\in\mathbb Z}\mu_\ell^{-1}
    \langle f,e_\ell\rangle S^*e_\ell=\sum_{\ell\ge0}\mu_\ell^{-1}S^*P_\ell f$, with
    $(S^*e_\ell)(w,b)=\frac1{2\pi}\int_0^{2\pi}\sigma(w_1\cos\theta+w_2\sin\theta-b)
    e_\ell(\theta)\dd\theta$, the series converging in $L^2(\nu_0)$ with mutually orthogonal terms,
    and $\|u_0^\dagger\|^2_{L^2(\nu_0)}
    =\sum_{\ell\in\mathbb Z}\mu_\ell^{-1}\langle f,e_\ell\rangle^2
    =\sum_{\ell\ge0}\mu_\ell^{-1}\|P_\ell f\|^2$. -/)]
theorem hasSum_canonicalRidgelet {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :
    HasSum (fun ℓ : ℤ => ((mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫) •
        synthesisAdjoint (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ))
      (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) := by
  have h := hasSum_canonicalRidgelet_of_eigenbasis _ _ _ trigBasis
    (kernelOp_trigBasis σ hσ hσ1 σw σb) hf
  simpa only [coe_trigBasis] using h

/-- **`thm:sphere` (iii), the norm.** Under (R), `‖u₀†‖² = ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫²`. -/
theorem norm_sq_canonicalRidgelet {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :
    ‖canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f‖ ^ 2 =
      ∑' ℓ : ℤ, (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2 := by
  have h := norm_sq_canonicalRidgelet_of_eigenbasis _ _ _ trigBasis
    (kernelOp_trigBasis σ hσ hσ1 σw σb) hf
  simpa only [coe_trigBasis] using h

/-- **`thm:sphere` (v), combination with learning.** Along a schedule `λ_n → 0`, `κ_n → 0` of
minimizers for a representable target, the conditional mean amplitudes converge in `L²(ν₀)` to
the explicit weighted ridgelet transform `u₀† = ∑ μ_ℓ^{-1} ⟪f, e_ℓ⟫ S* e_ℓ`, and the coefficient
measures converge in total variation to `u₀† ν₀` (`thm:m4-strong`; the hypotheses of the
convergence theorem only use the boundedness and measurability of the activation). -/
@[blueprint "thm:sphere-v"
  (statement := /-- Under (R), Theorem~\ref{thm:m4-strong} ($\lambda_n\to0$, $\kappa_n\to0$)
    gives $m_n^*\to u_0^\dagger$ in $L^2(\nu_0)$ and $\Pi\rho_n^*\to u_0^\dagger\nu_0$ in total
    variation: the learned conditional mean amplitude converges to the explicit weighted ridgelet
    transform $u_0^\dagger=\sum_\ell\mu_\ell^{-1}S^*P_\ell f$ of
    Theorem~\ref{thm:sphere-iii-udagger}, the $\tau$-weighted ridgelet transform $S^*$ with
    the activation as filter applied to the sharpened target
    $K_{\nu_0}^{-1}f=\sum_\ell\mu_\ell^{-1}P_\ell f$. -/)]
theorem sphere_convergence (f : Lp ℝ 2 circleMeasure) {lam β : ℕ → ℝ}
    {ρ : ℕ → Measure (ℝ × (ℂ × ℝ))} [∀ n, IsProbabilityMeasure (ρ n)]
    (hs : MinimizerSchedule (circleFeature σ hσ hσ1) circleMeasure f (hiddenLaw σw σb) lam β ρ) :
    Tendsto (fun n => meanAmpLp (circleFeature σ hσ hσ1) circleMeasure f (lam n) (hiddenLaw σw σb)
        (ρ n)) atTop
      (𝓝 (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f)) ∧
    Tendsto (fun n => SignedMeasure.massNorm (coeffMeasure (ρ n) -
      (hiddenLaw σw σb).withDensityᵥ
        (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f :
          ℂ × ℝ → ℝ))) atTop (𝓝 0) ∧
    HasSum (fun ℓ : ℤ => ((mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫) •
        synthesisAdjoint (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ))
      (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :=
  ⟨tendsto_meanAmpLp _ _ f _ hs, tendsto_massNorm_coeffMeasure_sub _ _ f _ hs,
    hasSum_canonicalRidgelet σ hσ hσ1 σw σb hs.rep⟩

end Sphere

/-! ### The Hermite expansion of the kernel (Mehler formula) -/

section Hermite

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- **`lem:hermite-kernel`** (on the circle, where `s_x ≡ s`): the Mehler expansion
`k_{ν₀}(x(θ), x(θ')) = ∑_k a_k(s)² ρ^k` with `ρ = (σ_w² cos(θ − θ') + σ_b²)/s²`, i.e.
`κ(φ) = κ̃(cos φ)`. -/
@[blueprint "lem:hermite-kernel"
  (statement := /-- For all $x,x'\in\R^m$,
    $k_{\nu_0}(x,x')=\int\varphi_z(x)\varphi_z(x')\nu_0(\dd z)
    =\sum_{k\ge0}a_k(s_x)a_k(s_{x'})\rho_{xx'}^{\,k}$, the series converging absolutely;
    on the circle $s_x\equiv s$ and $\kappa(\phi)=\tilde\kappa(\cos\phi)
    =\kappa_s\bigl((\sigma_w^2\cos\phi+\sigma_b^2)/s^2\bigr)$.
    (In Lean: the case $\|x\|=\|x'\|=1$.) -/)]
theorem zonalKernel_eq_zonalSeries (hσw : 0 < σw) (φ : AddCircle (2 * π)) :
    zonalKernel σ hσ hσ1 σw σb φ = zonalSeries σ σw σb (cosMode 1 φ) := by
  have hs : 0 < σw ^ 2 + σb ^ 2 := by positivity
  /-- The pre-activations at `x(φ)` and `x(0)` form a standard Gaussian pair with correlation
  `ρ(φ) = (σ_w² cos φ + σ_b²)/s²`, and the Mehler-type identity gives
  `κ(φ) = ∑_k a_k(s)² ρ(φ)^k = κ_s(ρ(φ))`. -/
  rw [zonalKernel_eq_tsum σ hσ hσ1 σw σb hs φ]
  rfl

/-- **`thm:sphere` (i), the series for the eigenvalues** (eq. mercer-eigenvalues):
`μ_ℓ = ∑_{n ≥ |ℓ|, n ≡ ℓ (2)} c_n 2^{-n} C(n, (n − |ℓ|)/2)`. -/
@[blueprint "thm:sphere-i-series"
  (statement := /-- $\mu_\ell=\sum_{n\ge\ell,\ n\equiv\ell\ (2)}c_n2^{-n}\binom n{(n-\ell)/2}$
    with $c_n:=\sum_{k\ge n}a_k(s)^2\binom kn(\sigma_w^2/s^2)^n(\sigma_b^2/s^2)^{k-n}$:
    expand $\tilde\kappa(t)=\sum_nc_nt^n$ (nonnegative coefficients, Tonelli) and insert
    $\frac1{2\pi}\int_0^{2\pi}\cos^n\phi\cos(\ell\phi)\dd\phi=2^{-n}\binom n{(n-\ell)/2}$. -/)]
theorem mercerEigenvalue_eq_tsum (hσw : 0 < σw) (ℓ : ℤ) :
    mercerEigenvalue σ hσ hσ1 σw σb ℓ =
      ∑' n : ℕ, if ℓ.natAbs ≤ n ∧ (n - ℓ.natAbs) % 2 = 0 then
        zonalPowerCoeff σ σw σb n * (2 : ℝ)⁻¹ ^ n * (n.choose ((n - ℓ.natAbs) / 2) : ℝ) else 0 := by
  have hs : 0 < σw ^ 2 + σb ^ 2 := by positivity
  /-- `μ_ℓ = ∑_k a_k² c_{k,ℓ}` with `c_{k,ℓ} = ∫ ρ^k cos(ℓ·) dτ`, expand `ρ^k` binomially and
  rearrange the double series of nonnegative terms (`mercerEigenvalue_eq_tsum_zonalPowerCoeff`),
  then insert the Fourier coefficients of `cos^n` (`lem:cos-pow-fourier`). -/
  rw [mercerEigenvalue_eq_tsum_zonalPowerCoeff σ hσ hσ1 σw σb hs ℓ]
  refine tsum_congr fun n => ?_
  unfold cosPowFourier
  split_ifs
  · ring
  · simp

/-- **`thm:sphere` (ii), positivity.** If `σ_b > 0` and `σ` is not (Lebesgue-a.e. equal to) a
polynomial, then `μ_ℓ > 0` for all `ℓ`. (The activation enters only through its a.e. class, so
"not a polynomial" is taken a.e.) -/
@[blueprint "thm:sphere-ii"
  (statement := /-- If $\sigma_b>0$ and $\sigma$ is not (a.e.\ equal to) a polynomial, then
    $\mu_\ell>0$ for all $\ell$, $K_{\nu_0}$ is injective and
    $\overline{\ran S_{\nu_0}}=L^2(\tau)$. (A non-polynomial $\sigma$ has $a_k(s)\ne0$ for
    infinitely many $k$, so every $c_n>0$ and $\mu_\ell\ge c_\ell2^{-\ell}>0$.) -/)]
theorem mercerEigenvalue_pos (hσw : 0 < σw) (hσb : 0 < σb)
    (hpoly : ¬ ∃ p : Polynomial ℝ, σ =ᵐ[volume] fun t => p.eval t) (ℓ : ℤ) :
    0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ := by
  have hs : 0 < σw ^ 2 + σb ^ 2 := by positivity
  have hspos : 0 < totalScale σw σb := Real.sqrt_pos.mpr hs
  /-- Step 1: `σ(s·)` is not `γ`-a.e. a polynomial, so `a_k(s) ≠ 0` for some `k ≥ |ℓ|`
  (completeness of the Hermite polynomials). -/
  have hpoly' : ¬ ∃ p : Polynomial ℝ,
      (fun g => σ (totalScale σw σb * g)) =ᵐ[gaussianReal 0 1] fun g => p.eval g := by
    rintro ⟨p, hp⟩
    exact hpoly ⟨_, ae_eq_polynomial_of_ae_eq_comp_mul hσ hspos.ne' hp⟩
  obtain ⟨k, hk, hak⟩ := exists_gaussianHermiteCoeff_ne_zero
    (memLp_two_activation_scaled hσ hσ1 _) hpoly' ℓ.natAbs
  rw [← hermiteCoeff_eq_gaussianHermiteCoeff] at hak
  /-- Step 2: `μ_ℓ = ∑_k a_k² c_{k,ℓ} ≥ a_k² c_{k,ℓ} > 0`, since `c_{k,ℓ} > 0` for `k ≥ |ℓ|`
  when `σ_b > 0`. -/
  rw [mercerEigenvalue_eq_tsum_zonalCorrCoeff σ hσ hσ1 σw σb hs ℓ]
  refine lt_of_lt_of_le ?_
    ((summable_hermiteCoeff_sq_mul_zonalCorrCoeff σ hσ hσ1 σw σb hs ℓ).le_tsum k
      fun j _ => mul_nonneg (sq_nonneg _) (zonalCorrCoeff_nonneg σw σb j ℓ))
  exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hak)))
    (zonalCorrCoeff_pos σw σb hσw hσb hk)

end Hermite

/-! ### The source condition through the eigenbasis: `thm:sphere` (iv) -/

section SourceCondition

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (ν : Measure Z)
  [IsProbabilityMeasure ν]
variable {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 P)) {μ : ι → ℝ}
  (hK : ∀ i, kernelOp Φ P ν (e i) = μ i • e i)
include hK

/-- The coordinates of `K_ν g`: `⟪e_i, K_ν g⟫ = μ_i ⟪e_i, g⟫`. -/
theorem inner_basis_kernelOp (g : Lp ℝ 2 P) (i : ι) :
    ⟪e i, kernelOp Φ P ν g⟫ = μ i * ⟪e i, g⟫ :=
  e.inner_map_of_eigen hK g i

/-- A preimage under `K_ν`: if `∑ μ_i^{-2} ⟪f, e_i⟫² < ∞` (and `⟪f, e_i⟫ = 0` where `μ_i = 0`),
then `g = ∑ μ_i^{-1} ⟪f, e_i⟫ e_i ∈ L²(P)` satisfies `K_ν g = f`. -/
theorem exists_kernelOp_eq_of_summable (f : Lp ℝ 2 P) (h0 : ∀ i, μ i = 0 → ⟪f, e i⟫ = 0)
    (hs : Summable fun i => (μ i)⁻¹ ^ 2 * ⟪f, e i⟫ ^ 2) :
    ∃ g : Lp ℝ 2 P, kernelOp Φ P ν g = f ∧ ∀ i, ⟪e i, g⟫ = (μ i)⁻¹ * ⟪f, e i⟫ := by
  classical
  set c : ι → ℝ := fun i => (μ i)⁻¹ * ⟪f, e i⟫ with hc_def
  have hs' : Summable fun i => c i ^ 2 := by simpa only [hc_def, mul_pow] using hs
  have hmem : Memℓp c 2 := by
    refine memℓp_gen' (C := ∑' i, c i ^ 2) fun t => ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    exact hs'.sum_le_tsum t fun i _ => sq_nonneg _
  set g : Lp ℝ 2 P := e.repr.symm ⟨c, hmem⟩ with hg_def
  have hg : ∀ i, ⟪e i, g⟫ = c i := fun i => by
    rw [← e.repr_apply_apply, hg_def, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨g, ?_, hg⟩
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_basis_kernelOp Φ P ν e hK, hg, hc_def]
  dsimp only
  by_cases hi : μ i = 0
  · have h0' : ⟪e i, f⟫ = 0 := by rw [real_inner_comm]; exact h0 i hi
    simp [hi, h0 i hi, h0']
  · rw [real_inner_comm]
    field_simp

/-- **The range of `K_ν` through the eigenbasis**: `f ∈ ran K_ν ⟺ ∑ μ_i^{-2} ⟪f, e_i⟫² < ∞`
(and `⟪f, e_i⟫ = 0` where `μ_i = 0`). -/
theorem mem_range_kernelOp_iff (f : Lp ℝ 2 P) :
    (∃ g : Lp ℝ 2 P, kernelOp Φ P ν g = f) ↔
      (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧ Summable fun i => (μ i)⁻¹ ^ 2 * ⟪f, e i⟫ ^ 2 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [real_inner_comm, inner_basis_kernelOp Φ P ν e hK, hi, zero_mul]
    · refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun i => ?_) (e.summable_inner_mul_inner g g)
      have h : ⟪kernelOp Φ P ν g, e i⟫ = μ i * ⟪e i, g⟫ := by
        rw [real_inner_comm, inner_basis_kernelOp Φ P ν e hK]
      rw [h, real_inner_comm (e i) g]
      by_cases hi : μ i = 0
      · rw [hi]
        simp only [inv_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        exact mul_self_nonneg _
      · rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hi, one_pow, one_mul, sq]
  · rintro ⟨h0, hs⟩
    obtain ⟨g, hg, -⟩ := exists_kernelOp_eq_of_summable Φ P ν e hK f h0 hs
    exact ⟨g, hg⟩

/-- **`thm:sphere` (iv) for `a = 1/2`, general form.** The source condition of order `1/2`
(`u† = S_ν* g`, i.e. `f = K_ν g`) holds for some source norm if and only if
`∑ μ_i^{-2} ⟪f, e_i⟫² < ∞` (and `⟪f, e_i⟫ = 0` where `μ_i = 0`). -/
theorem exists_sourceCondition_half_iff (f : Lp ℝ 2 P) :
    (∃ G, SourceCondition Φ P ν f (1 / 2) G) ↔
      (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧ Summable fun i => (μ i)⁻¹ ^ 2 * ⟪f, e i⟫ ^ 2 := by
  rw [← mem_range_kernelOp_iff Φ P ν e hK]
  constructor
  · rintro ⟨G, h | h⟩
    · obtain ⟨-, g, -, hg⟩ := h
      exact ⟨g, hg⟩
    · norm_num at h
  · rintro ⟨g, hg⟩
    exact ⟨‖g‖, Or.inl ⟨rfl, g, le_rfl, hg⟩⟩

/-- **`thm:sphere` (iv) for `a = 1`, general form.** The source condition of order `1`
(`u† = T₀ g₀`, i.e. `f = S_ν T₀ g₀ = K_ν S_ν g₀`) holds for some source norm if and only if
`∑ μ_i^{-3} ⟪f, e_i⟫² < ∞` (and `⟪f, e_i⟫ = 0` where `μ_i = 0`). -/
theorem exists_sourceCondition_one_iff (f : Lp ℝ 2 P) :
    (∃ G, SourceCondition Φ P ν f 1 G) ↔
      (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧ Summable fun i => (μ i)⁻¹ ^ 3 * ⟪f, e i⟫ ^ 2 := by
  have hnn : ∀ i, 0 ≤ (μ i)⁻¹ := fun i => inv_nonneg.mpr (eigen_nonneg Φ P ν e hK i)
  constructor
  · rintro ⟨G, h | h⟩
    · norm_num at h
    · obtain ⟨-, g₀, -, hg₀⟩ := h
      set h := synthesis Φ P ν g₀ with hh_def
      have hf : kernelOp Φ P ν h = f := hg₀
      have hrep : Representable Φ P ν h := (representable_iff Φ P ν h).mpr ⟨g₀, rfl⟩
      obtain ⟨-, hhs⟩ := summable_of_representable Φ P ν e hK hrep
      have hcoord : ∀ i, ⟪f, e i⟫ = μ i * ⟪h, e i⟫ := fun i => by
        rw [← hf, real_inner_comm, inner_basis_kernelOp Φ P ν e hK, real_inner_comm]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [hcoord, hi, zero_mul]
      · refine Summable.of_nonneg_of_le
          (fun i => mul_nonneg (pow_nonneg (hnn i) 3) (sq_nonneg _)) (fun i => ?_) hhs
        rw [hcoord]
        by_cases hi : μ i = 0
        · simp [hi]
        · apply le_of_eq
          field_simp
  · rintro ⟨h0, hs⟩
    /-- `∑ μ_i^{-2} ⟪f, e_i⟫² ≤ ∑ μ_i^{-3} ⟪f, e_i⟫²` since `μ_i ≤ 1`. -/
    have hs2 : Summable fun i => (μ i)⁻¹ ^ 2 * ⟪f, e i⟫ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hnn i) 2) (sq_nonneg _))
        (fun i => ?_) hs
      by_cases hi : μ i = 0
      · simp [hi]
      · have hpos : 0 < μ i := lt_of_le_of_ne (eigen_nonneg Φ P ν e hK i) (Ne.symm hi)
        have h1 : 1 ≤ (μ i)⁻¹ := (one_le_inv₀ hpos).mpr (eigen_le_one Φ P ν e hK i)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (sq_nonneg _)
    obtain ⟨h, hKh, hcoord⟩ := exists_kernelOp_eq_of_summable Φ P ν e hK f h0 hs2
    /-- `h = ∑ μ_i^{-1} ⟪f, e_i⟫ e_i ∈ ran S_ν` by `lem:singular-system`. -/
    have hrep : Representable Φ P ν h := by
      rw [representable_iff_of_eigenbasis Φ P ν e hK]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [real_inner_comm, hcoord, hi, inv_zero, zero_mul]
      · convert hs using 1
        funext i
        rw [real_inner_comm, hcoord]
        ring
    obtain ⟨g₀, hg₀⟩ := (representable_iff Φ P ν h).mp hrep
    refine ⟨‖g₀‖, Or.inr ⟨rfl, g₀, le_rfl, ?_⟩⟩
    rw [T₀_apply, hg₀]
    exact hKh

/-! #### The source condition of general order through the eigenbasis -/

/-- `S_ν* e_i` is an eigenvector of `T₀ = S_ν* S_ν` with eigenvalue `μ_i`:
`T₀ S_ν* e_i = S_ν* K_ν e_i = μ_i S_ν* e_i`. -/
theorem T₀_synthesisAdjoint_basis (i : ι) :
    T₀ Φ P ν (synthesisAdjoint Φ P ν (e i)) = μ i • synthesisAdjoint Φ P ν (e i) := by
  rw [T₀_apply, synthesis_synthesisAdjoint_apply, hK, map_smul]

variable [MeasurableSpace.CountablyGenerated Z]

/-- **The spectral power on the singular system.** `T₀^a S_ν* e_i = μ_i^a S_ν* e_i`: although
`T₀^a` (`sourcePower`) is defined through a chosen eigenbasis of `T₀`, it acts on every
eigenvector of `T₀` as expected (`lem:spectral-power-eigenvector`), in particular on the
singular vectors of the given eigenbasis of `K_ν`. -/
theorem sourcePower_synthesisAdjoint_basis {a : ℝ} (ha : 0 ≤ a) (i : ι) :
    sourcePower Φ P ν a (synthesisAdjoint Φ P ν (e i)) =
      μ i ^ a • synthesisAdjoint Φ P ν (e i) :=
  HilbertBasis.spectralPower_apply_eigenvector (T₀Basis Φ P ν) (T₀_T₀Basis Φ P ν)
    (T₀Eigenvalue_nonneg Φ P ν) (T₀Eigenvalue_le_one Φ P ν) ha
    (T₀_synthesisAdjoint_basis Φ P ν e hK i)

/-- `T₀^a v_i = μ_i^a v_i` on the singular vectors. -/
theorem sourcePower_singularVec {a : ℝ} (ha : 0 ≤ a) (i : {i : ι // μ i ≠ 0}) :
    sourcePower Φ P ν a (singularVec Φ P ν e μ i) = μ i.1 ^ a • singularVec Φ P ν e μ i := by
  unfold singularVec
  rw [map_smul, sourcePower_synthesisAdjoint_basis Φ P ν e hK ha, smul_comm]

/-- The coordinates of `S_ν T₀^a g₀`: `⟪S_ν T₀^a g₀, e_i⟫ = μ_i^a ⟪g₀, S_ν* e_i⟫`
(`T₀^a` is self-adjoint). -/
theorem inner_synthesis_sourcePower_basis {a : ℝ} (ha : 0 ≤ a) (g₀ : Lp ℝ 2 ν) (i : ι) :
    ⟪synthesis Φ P ν (sourcePower Φ P ν a g₀), e i⟫ =
      μ i ^ a * ⟪g₀, synthesisAdjoint Φ P ν (e i)⟫ := by
  have hsym : ∀ x y, ⟪sourcePower Φ P ν a x, y⟫ = ⟪x, sourcePower Φ P ν a y⟫ := fun x y =>
    (HilbertBasis.spectralPower_isSelfAdjoint (T₀Basis Φ P ν) (T₀Eigenvalue_nonneg Φ P ν)
      (T₀Eigenvalue_le_one Φ P ν) ha).isSymmetric x y
  rw [inner_synthesis_basis, hsym, sourcePower_synthesisAdjoint_basis Φ P ν e hK ha,
    real_inner_smul_right]

omit hK in
/-- `t^{-2a-1} (t^a)² = t⁻¹` for `t > 0`. -/
theorem rpow_neg_two_mul_sub_one_mul_rpow_sq {t a : ℝ} (ht : 0 < t) :
    t ^ (-(2 * a) - 1) * (t ^ a) ^ 2 = t⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_neg_one]
  congr 1
  push_cast
  ring

/-- **`thm:sphere` (iv) for general order, general form.** For a Hilbert basis `(e_i)` of
eigenvectors of `K_ν`, the source condition (SC$_a$) of order `a > 0` (`u† = T₀^a g₀`,
`SourceConditionPow`) holds for some source norm if and only if `∑ μ_i^{-2a-1} ⟪f, e_i⟫² < ∞`
(and `⟪f, e_i⟫ = 0` where `μ_i = 0`).  In the singular system `v_i = μ_i^{-1/2} S_ν* e_i`:
`⟪S_ν T₀^a g₀, e_i⟫ = μ_i^{a+1/2} ⟪g₀, v_i⟫`, so `μ_i^{-2a-1} ⟪f, e_i⟫² = ⟪g₀, v_i⟫²` is
summable by Bessel's inequality; conversely `g₀ = ∑ μ_i^{-a-1/2} ⟪f, e_i⟫ v_i` converges and
`S_ν T₀^a g₀ = ∑ ⟪f, e_i⟫ e_i = f`. -/
theorem exists_sourceConditionPow_iff {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 P) :
    (∃ G, SourceConditionPow Φ P ν f a G) ↔
      (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧
        Summable fun i => μ i ^ (-(2 * a) - 1) * ⟪f, e i⟫ ^ 2 := by
  classical
  have hμ0 := eigen_nonneg Φ P ν e hK
  have hv := orthonormal_singularVec Φ P ν e hK
  constructor
  · rintro ⟨G, -, g₀, -, hg₀⟩
    /-- Step 1: `⟪f, e_i⟫ = μ_i^a ⟪g₀, S_ν* e_i⟫`. -/
    have hcoord : ∀ i, ⟪f, e i⟫ = μ i ^ a * ⟪g₀, synthesisAdjoint Φ P ν (e i)⟫ := fun i => by
      rw [← hg₀, inner_synthesis_sourcePower_basis Φ P ν e hK ha.le]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hcoord, synthesisAdjoint_basis_eq_zero Φ P ν e hK hi, inner_zero_right, mul_zero]
    /-- Step 2: `μ_i^{-2a-1} ⟪f, e_i⟫² = ⟪v_i, g₀⟫²`, summable by Bessel's inequality. -/
    refine summable_of_sum_le
      (fun i => mul_nonneg (Real.rpow_nonneg (hμ0 i) _) (sq_nonneg _)) (c := ‖g₀‖ ^ 2)
      fun t => ?_
    calc ∑ i ∈ t, μ i ^ (-(2 * a) - 1) * ⟪f, e i⟫ ^ 2
        = ∑ i ∈ t.filter (fun i => μ i ≠ 0),
            ((μ i ^ (1 / 2 : ℝ))⁻¹ * ⟪g₀, synthesisAdjoint Φ P ν (e i)⟫) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : μ i = 0
          · rw [if_neg (fun h' => h' h), h, Real.zero_rpow (by linarith), zero_mul]
          · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
            rw [if_pos h, hcoord, mul_pow, mul_pow, inv_pow, rpow_half_sq (hμ0 i), ← mul_assoc,
              rpow_neg_two_mul_sub_one_mul_rpow_sq hpos]
      _ = ∑ j ∈ t.subtype (fun i => μ i ≠ 0),
            ((μ j.1 ^ (1 / 2 : ℝ))⁻¹ * ⟪g₀, synthesisAdjoint Φ P ν (e j.1)⟫) ^ 2 :=
          (Finset.sum_subtype_eq_sum_filter _).symm
      _ = ∑ j ∈ t.subtype (fun i => μ i ≠ 0), ⟪singularVec Φ P ν e μ j, g₀⟫ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by
            simp only [singularVec, real_inner_smul_left]
            congr 2
            exact real_inner_comm _ _
      _ ≤ ‖g₀‖ ^ 2 := by
          have hb := hv.sum_inner_products_le (s := t.subtype fun i => μ i ≠ 0) g₀
          simpa only [Real.norm_eq_abs, sq_abs] using hb
  · rintro ⟨h0, hs⟩
    /-- Step 1: the coefficients `c_i = μ_i^{-a-1/2} ⟪f, e_i⟫` (`μ_i ≠ 0`) are in `ℓ²`. -/
    set c : {i : ι // μ i ≠ 0} → ℝ := fun i => μ i.1 ^ (-a - 1 / 2) * ⟪f, e i.1⟫ with hc_def
    have hc_sq : ∀ i, c i ^ 2 = μ i.1 ^ (-(2 * a) - 1) * ⟪f, e i.1⟫ ^ 2 := fun i => by
      simp only [hc_def, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ0 i.1)]
      congr 1
      push_cast
      ring
    have hs' : Summable fun i : {i : ι // μ i ≠ 0} => c i ^ 2 := by
      simp_rw [hc_sq]
      exact hs.subtype fun i => μ i ≠ 0
    have hmem : Memℓp c 2 := by
      refine memℓp_gen' (C := ∑' i, c i ^ 2) fun t => ?_
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      exact hs'.sum_le_tsum t fun i _ => sq_nonneg _
    set cl : lp (fun _ : {i : ι // μ i ≠ 0} => ℝ) 2 := ⟨c, hmem⟩ with hcl_def
    /-- Step 2: the source element `g₀ = ∑ c_i v_i`. -/
    set g₀ := hv.orthogonalFamily.linearIsometry cl with hg₀_def
    have hsum : HasSum (fun i => c i • singularVec Φ P ν e μ i) g₀ := by
      have h := hv.orthogonalFamily.hasSum_linearIsometry cl
      simpa only [LinearIsometry.toSpanSingleton_apply] using h
    refine ⟨‖g₀‖, ha, g₀, le_rfl, ?_⟩
    /-- Step 3: `S_ν T₀^a (c_i v_i) = c_i μ_i^{a+1/2} e_i = ⟪e_i, f⟫ e_i`. -/
    have hterm : ∀ i : {i : ι // μ i ≠ 0},
        synthesis Φ P ν (sourcePower Φ P ν a (c i • singularVec Φ P ν e μ i)) =
          ⟪e i.1, f⟫ • e i.1 := by
      intro i
      have hpos : 0 < μ i.1 := lt_of_le_of_ne (hμ0 i.1) (Ne.symm i.2)
      rw [map_smul, sourcePower_singularVec Φ P ν e hK ha.le, map_smul, map_smul,
        synthesis_singularVec Φ P ν e hK, smul_smul, smul_smul, real_inner_comm]
      congr 1
      have hkey : μ i.1 ^ (-a - 1 / 2) * μ i.1 ^ a * μ i.1 ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        have : -a - 1 / 2 + a + 1 / 2 = (0 : ℝ) := by ring
        rw [this, Real.rpow_zero]
      simp only [hc_def]
      linear_combination ⟪f, e i.1⟫ * hkey
    /-- Step 4: `S_ν T₀^a g₀ = ∑_{μ_i ≠ 0} ⟪e_i, f⟫ e_i = ∑_i ⟪e_i, f⟫ e_i = f`, the terms with
    `μ_i = 0` vanishing. -/
    have h1 := (synthesis Φ P ν).hasSum ((sourcePower Φ P ν a).hasSum hsum)
    have h2 : HasSum (fun i => ⟪e i, f⟫ • e i) f := by
      simpa only [e.repr_apply_apply] using e.hasSum_repr f
    have h3 : HasSum ((fun i => ⟪e i, f⟫ • e i) ∘ (Subtype.val : {i : ι | μ i ≠ 0} → ι)) f := by
      rw [hasSum_subtype_iff_indicator]
      convert h2 using 1
      funext i
      by_cases hi : μ i = 0
      · have h0' : ⟪e i, f⟫ = 0 := by rw [real_inner_comm]; exact h0 i hi
        simp [Set.indicator, hi, h0']
      · simp [Set.indicator, hi]
    exact h1.unique (h3.congr_fun fun i => hterm i)

end SourceCondition

section SphereSource

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- **`thm:sphere` (iv), `a = 1/2`.** When all `μ_ℓ > 0`, the source condition (SC$_{1/2}$),
`u₀† ∈ ran S_{ν₀}*`, holds if and only if `∑_ℓ μ_ℓ^{-2} ⟪f, e_ℓ⟫² < ∞`. -/
@[blueprint "thm:sphere-iv"
  (statement := /-- Assume $\mu_\ell>0$ for all $\ell$. For $a\in\{1/2,1\}$,
    $u_0^\dagger\in\ran\bigl((S_{\nu_0}^*S_{\nu_0})^a\bigr)\iff
    \sum_{\ell\in\mathbb Z}\mu_\ell^{-2a-1}\langle f,e_\ell\rangle^2<\infty$
    ($=\sum_{\ell\ge0}\mu_\ell^{-2a-1}\|P_\ell f\|^2$), the source condition (SC$_a$) of
    Definition~\ref{def:source-condition} for some source norm $G$. (In the singular system of
    Lemma~\ref{lem:singular-system}: $a=1/2$ is $f\in\ran K_{\nu_0}$, $a=1$ is
    $f\in K_{\nu_0}(\ran S_{\nu_0})$, both read off the coordinates
    $\langle e_\ell,K_{\nu_0}g\rangle=\mu_\ell\langle e_\ell,g\rangle$.) -/)]
theorem exists_sourceCondition_half_iff_summable
    (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ) (f : Lp ℝ 2 circleMeasure) :
    (∃ G, SourceCondition (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f (1 / 2) G) ↔
      Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ ^ 2 * ⟪f, trigMode ℓ⟫ ^ 2 := by
  have h := exists_sourceCondition_half_iff _ _ _ trigBasis (kernelOp_trigBasis σ hσ hσ1 σw σb) f
  simp only [coe_trigBasis] at h
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨fun ℓ hℓ => absurd hℓ (hpos ℓ).ne', h⟩⟩

/-- **`thm:sphere` (iv), `a = 1`.** When all `μ_ℓ > 0`, the source condition (SC$_1$),
`u₀† ∈ ran T₀`, holds if and only if `∑_ℓ μ_ℓ^{-3} ⟪f, e_ℓ⟫² < ∞`. -/
theorem exists_sourceCondition_one_iff_summable
    (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ) (f : Lp ℝ 2 circleMeasure) :
    (∃ G, SourceCondition (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f 1 G) ↔
      Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ ^ 3 * ⟪f, trigMode ℓ⟫ ^ 2 := by
  have h := exists_sourceCondition_one_iff _ _ _ trigBasis (kernelOp_trigBasis σ hσ hσ1 σw σb) f
  simp only [coe_trigBasis] at h
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨fun ℓ hℓ => absurd hℓ (hpos ℓ).ne', h⟩⟩

/-- **`thm:sphere` (iv), general order.** When all `μ_ℓ > 0`, the source condition (SC$_a$) of
order `a > 0` (`u₀† ∈ ran T₀^a`, `SourceConditionPow`) holds for some source norm if and only if
`∑_ℓ μ_ℓ^{-2a-1} ⟪f, e_ℓ⟫² < ∞`. -/
@[blueprint "thm:sphere-iv-pow"
  (statement := /-- Assume $\mu_\ell>0$ for all $\ell$. For every $a>0$,
    $u_0^\dagger\in\ran\bigl((S_{\nu_0}^*S_{\nu_0})^a\bigr)\iff
    \sum_{\ell\in\mathbb Z}\mu_\ell^{-2a-1}\langle f,e_\ell\rangle^2<\infty$, where $T_0^a$ is the
    spectral power of Definition~\ref{def:source-power}. (In the singular system,
    $T_0v_\ell=\mu_\ell v_\ell$ and $(T_0)^a$ maps $v_\ell\mapsto\mu_\ell^av_\ell$ on
    $(\ker S_{\nu_0})^\perp$ and vanishes on $\ker S_{\nu_0}$.) -/)]
theorem exists_sourceConditionPow_iff_summable
    (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ) {a : ℝ} (ha : 0 < a)
    (f : Lp ℝ 2 circleMeasure) :
    (∃ G, SourceConditionPow (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f a G) ↔
      Summable fun ℓ : ℤ =>
        mercerEigenvalue σ hσ hσ1 σw σb ℓ ^ (-(2 * a) - 1) * ⟪f, trigMode ℓ⟫ ^ 2 := by
  have h := exists_sourceConditionPow_iff _ _ _ trigBasis (kernelOp_trigBasis σ hσ hσ1 σw σb)
    ha f
  simp only [coe_trigBasis] at h
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨fun ℓ hℓ => absurd hℓ (hpos ℓ).ne', h⟩⟩

end SphereSource

/-! ### `thm:sphere` (ii), odd activations without bias -/

section Odd

theorem circlePoint_add_pi (θ : AddCircle (2 * π)) :
    circlePoint (θ + ((π : ℝ) : AddCircle (2 * π))) = -circlePoint θ := by
  rw [circlePoint, circlePoint, AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_apply_mk,
    Circle.coe_exp]
  have h : (2 * π / (2 * π) * π : ℝ) = π := by field_simp
  rw [h, Complex.exp_pi_mul_I]
  ring

theorem fourier_coe_pi (ℓ : ℤ) : fourier ℓ ((π : ℝ) : AddCircle (2 * π)) = (-1) ^ ℓ := by
  rw [fourier_coe_apply]
  have h2 : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have h : 2 * π * I * ℓ * π / (2 * π) = ℓ * (π * I) := by
    rw [div_eq_iff h2]; ring
  push_cast
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem cosMode_add_pi_of_even {ℓ : ℤ} (hℓ : Even ℓ) (θ : AddCircle (2 * π)) :
    cosMode ℓ (θ + ((π : ℝ) : AddCircle (2 * π))) = cosMode ℓ θ := by
  rw [cosMode, cosMode, fourier_apply_add, fourier_coe_pi, hℓ.neg_one_zpow, mul_one]

/-- Without bias, `ν₀ = 𝒩(0, σ_w² I₂) ⊗ δ_0` is the image of the weight law under `w ↦ (w, 0)`. -/
theorem hiddenLaw_zero_bias (σw : ℝ) :
    hiddenLaw σw 0 = (weightLaw σw).map (fun w => (w, (0 : ℝ))) := by
  have h : biasVariance 0 = 0 := NNReal.eq (by change ((0 : ℝ) ^ 2) = 0; ring)
  rw [hiddenLaw, h, gaussianReal_zero_var, Measure.prod_dirac]

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw : ℝ)

/-- For an odd activation without bias, `κ(φ + π) = −κ(φ)`. -/
theorem zonalKernel_add_pi (hodd : ∀ t, σ (-t) = -σ t) (φ : AddCircle (2 * π)) :
    zonalKernel σ hσ hσ1 σw 0 (φ + ((π : ℝ) : AddCircle (2 * π))) =
      -zonalKernel σ hσ hσ1 σw 0 φ := by
  unfold zonalKernel kernelFun
  have hm : Measurable fun w : ℂ => (w, (0 : ℝ)) := measurable_id.prodMk measurable_const
  rw [hiddenLaw_zero_bias,
    integral_map (f := fun z : ℂ × ℝ =>
      circleFeature σ hσ hσ1 z (φ + ((π : ℝ) : AddCircle (2 * π))) * circleFeature σ hσ hσ1 z 0)
      hm.aemeasurable (((circleFeature σ hσ hσ1).measurable_swap _).mul
        ((circleFeature σ hσ hσ1).measurable_swap _)).aestronglyMeasurable,
    integral_map (f := fun z : ℂ × ℝ => circleFeature σ hσ hσ1 z φ * circleFeature σ hσ hσ1 z 0)
      hm.aemeasurable (((circleFeature σ hσ hσ1).measurable_swap _).mul
        ((circleFeature σ hσ hσ1).measurable_swap _)).aestronglyMeasurable, ← integral_neg]
  congr 1
  funext w
  simp only [circleFeature_apply, circlePoint_add_pi, inner_neg_right, sub_zero, hodd, neg_mul]

/-- **`thm:sphere` (ii), odd activations without bias.** If `σ_b = 0` and `σ` is odd, then
`μ_ℓ = 0` for even `ℓ` (so `ran S_{ν₀}` consists of odd functions). -/
@[blueprint "thm:sphere-ii-odd"
  (statement := /-- If $\sigma_b=0$ and $\sigma$ is odd, then $\mu_\ell=0$ for even $\ell$, and
    $\ran S_{\nu_0}$ consists of odd functions. ($\kappa(\phi+\pi)=-\kappa(\phi)$, so
    $\mu_\ell=\int\kappa(\phi+\pi)\cos(\ell(\phi+\pi))\,\tau(\dd\phi)=-\mu_\ell$ for even
    $\ell$.) -/)]
theorem mercerEigenvalue_eq_zero_of_even (hodd : ∀ t, σ (-t) = -σ t) {ℓ : ℤ} (hℓ : Even ℓ) :
    mercerEigenvalue σ hσ hσ1 σw 0 ℓ = 0 := by
  have h := integral_add_right_eq_self (μ := circleMeasure)
    (fun φ => zonalKernel σ hσ hσ1 σw 0 φ * cosMode ℓ φ) ((π : ℝ) : AddCircle (2 * π))
  simp only [zonalKernel_add_pi σ hσ hσ1 σw hodd, cosMode_add_pi_of_even hℓ, neg_mul] at h
  rw [integral_neg] at h
  unfold mercerEigenvalue
  linarith

end Odd

/-! ### The error function and the erf kernel: `lem:erf-hermite` -/

section Erf

/-- **`lem:erf-hermite` (1), the Hermite coefficients of erf.** `a_{2j}(s) = 0` and
`a_{2j+1}(s) = (2/√π) (−1)^j (2j)! / (j! √((2j+1)!)) · s^{2j+1}/(1 + 2s²)^{j+1/2}`. -/
@[blueprint "lem:erf-hermite-coeff"
  (statement := /-- For $\sigma=\operatorname{erf}$: $a_{2j}(s)=0$ and
    $a_{2j+1}(s)=\frac2{\sqrt\pi}\frac{(-1)^j(2j)!}{j!\sqrt{(2j+1)!}}
    \frac{s^{2j+1}}{(1+2s^2)^{j+1/2}}$ ($j\ge0$); in particular
    $a_1(s)=\frac2{\sqrt\pi}\frac s{\sqrt{1+2s^2}}$. (Gaussian integration by parts,
    $\sqrt{k!}\,a_k(s)=s^k\E[\sigma^{(k)}(sG)]$, and the generating function of the physicists'
    Hermite polynomials.) -/)]
theorem hermiteCoeff_erf (s : ℝ) (j : ℕ) :
    hermiteCoeff erf s (2 * j) = 0 ∧
    hermiteCoeff erf s (2 * j + 1) =
      2 / √π * ((-1) ^ j * ((2 * j).factorial : ℝ) /
        ((j.factorial : ℝ) * √(((2 * j + 1).factorial : ℕ) : ℝ))) *
        (s ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2)) :=
  ⟨hermiteCoeff_erf_even s j, hermiteCoeff_erf_odd s j⟩

/-- **`lem:erf-hermite` (2), the arcsine kernel.** `κ_s(ρ) = (2/π) arcsin(2s²ρ/(1 + 2s²))` and
hence `κ(φ) = (2/π) arcsin(2(σ_w² cos φ + σ_b²)/(1 + 2s²))` (eq. erf-kernel, Williams 1998). -/
@[blueprint "lem:erf-hermite-kernel"
  (statement := /-- For $\sigma=\operatorname{erf}$,
    $\kappa_s(\rho)=\frac2\pi\arcsin\frac{2s^2\rho}{1+2s^2}$, hence on the circle
    $\kappa(\phi)=\tilde\kappa(\cos\phi)=\frac2\pi\arcsin\frac{2(\sigma_w^2\cos\phi+\sigma_b^2)}
    {1+2s^2}$, $s^2=\sigma_w^2+\sigma_b^2$ (the arcsine kernel of Williams 1998; the series of
    Lemma~\ref{lem:erf-hermite-coeff} is the Taylor series of the arcsine). -/)]
theorem zonalKernel_erf (σw σb : ℝ) (hσw : 0 < σw) (φ : AddCircle (2 * π)) :
    zonalKernel erf measurable_erf abs_erf_le_one σw σb φ =
      2 / π * Real.arcsin (2 * (σw ^ 2 * cosMode 1 φ + σb ^ 2) / (1 + 2 * (σw ^ 2 + σb ^ 2))) := by
  -- TODO(lem:erf-hermite-kernel): with `zonalKernel_eq_zonalSeries` and `hermiteCoeff_erf` the
  -- kernel is the series `∑_j (2/π) (2j)!/(4^j (j!)² (2j+1)) y^{2j+1}`, `y = 2s²ρ/(1+2s²)`; the
  -- identification with `arcsin y` needs the Taylor series of `arcsin` (the binomial series of
  -- `(1 − y²)^{-1/2}`), which is not in Mathlib.
  sorry

end Erf

/-! ### Decay of the eigenvalues and the strength of (R): `prop:eigen-decay` -/

section Decay

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- **From eigenvalue decay to the smoothness of representable targets.** If `w_ℓ μ_ℓ ≤ C` for a
nonnegative weight `w`, then (R) implies `∑_ℓ w_ℓ ⟪f, e_ℓ⟫² < ∞`
(`w_ℓ ⟪f, e_ℓ⟫² ≤ C μ_ℓ^{-1} ⟪f, e_ℓ⟫²`). -/
theorem summable_weight_of_representable {w : ℤ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) {C : ℝ}
    (hC : ∀ ℓ, w ℓ * mercerEigenvalue σ hσ hσ1 σw σb ℓ ≤ C) {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :
    Summable fun ℓ : ℤ => w ℓ * ⟪f, trigMode ℓ⟫ ^ 2 := by
  obtain ⟨h0, hs⟩ := (representable_iff_summable σ hσ hσ1 σw σb f).mp hf
  refine Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (hw ℓ) (sq_nonneg _)) (fun ℓ => ?_)
    (hs.mul_left C)
  by_cases hℓ : mercerEigenvalue σ hσ hσ1 σw σb ℓ = 0
  · rw [h0 ℓ hℓ]
    simp
  · have hpos : 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ :=
      lt_of_le_of_ne (mercerEigenvalue_nonneg σ hσ hσ1 σw σb ℓ) (Ne.symm hℓ)
    have h1 : w ℓ ≤ C * (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos]
      exact hC ℓ
    calc w ℓ * ⟪f, trigMode ℓ⟫ ^ 2
        ≤ C * (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = C * ((mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2) := by ring

/-- **`prop:eigen-decay` (1), erf: geometric decay of the eigenvalues.**
`μ_ℓ ≤ C e^{−η|ℓ|}` for some `η > 0`. -/
@[blueprint "prop:eigen-decay-erf"
  (statement := /-- For $\sigma=\operatorname{erf}$ and $\sigma_b>0$ there are $\eta>0$ and
    $C<\infty$ with $\mu_\ell\le Ce^{-\eta|\ell|}$: $\phi\mapsto\tilde\kappa(\cos\phi)$ is
    $2\pi$-periodic and holomorphic on a strip $|\Im\phi|<\eta$, since
    $|2(\sigma_w^2t+\sigma_b^2)/(1+2s^2)|<1$ on $[-1,1]$, and its Fourier coefficients decay
    geometrically. -/)]
theorem mercerEigenvalue_erf_le (hσw : 0 < σw) (hσb : 0 < σb) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ ℓ : ℤ,
      mercerEigenvalue erf measurable_erf abs_erf_le_one σw σb ℓ ≤
        C * Real.exp (-η * |(ℓ : ℝ)|) := by
  have hs : 0 < σw ^ 2 + σb ^ 2 := by positivity
  /-- `μ_ℓ ≤ ∑_{k ≥ |ℓ|} a_k(s)² ≤ (2/π) ∑_{k ≥ |ℓ|} q^k = (2/(π(1 − q))) q^{|ℓ|}` with
  `q = 2s²/(1 + 2s²) < 1`, from the explicit Hermite coefficients of erf
  (`mercerEigenvalue_erf_le_pow`); take `η = −log q`. -/
  set q := 2 * (σw ^ 2 + σb ^ 2) / (1 + 2 * (σw ^ 2 + σb ^ 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    linarith
  refine ⟨-Real.log q, neg_pos.mpr (Real.log_neg hq0 hq1), 2 / π / (1 - q), fun ℓ => ?_⟩
  refine (mercerEigenvalue_erf_le_pow σw σb hs ℓ).trans (le_of_eq ?_)
  congr 1
  have habs : |(ℓ : ℝ)| = ((ℓ.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, show -(-Real.log q) * ((ℓ.natAbs : ℕ) : ℝ) =
    ((ℓ.natAbs : ℕ) : ℝ) * Real.log q by ring, Real.exp_nat_mul, Real.exp_log hq0]

/-- **`prop:eigen-decay` (1), consequence for representable targets.** Under (R) with erf,
`∑_ℓ e^{η|ℓ|} ⟪f, e_ℓ⟫² < ∞` for some `η > 0` (so `f` is real analytic). -/
@[blueprint "prop:eigen-decay-erf-analytic"
  (statement := /-- For $\sigma=\operatorname{erf}$, $\sigma_b>0$, (R) implies
    $\sum_\ell e^{\eta|\ell|}\|P_\ell f\|^2<\infty$ for some $\eta>0$, so $f$ is real analytic in
    $\theta$ (holomorphic extension to a strip $|\Im\theta|<\eta/2$):
    $\|P_\ell f\|^2\le\|u_0^\dagger\|^2\mu_\ell\le C\|u_0^\dagger\|^2e^{-\eta|\ell|}$. -/)]
theorem summable_exp_of_representable_erf (hσw : 0 < σw) (hσb : 0 < σb)
    {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature erf measurable_erf abs_erf_le_one) circleMeasure
      (hiddenLaw σw σb) f) :
    ∃ η > (0 : ℝ), Summable fun ℓ : ℤ => Real.exp (η * |(ℓ : ℝ)|) * ⟪f, trigMode ℓ⟫ ^ 2 := by
  obtain ⟨η, hη, C, hC⟩ := mercerEigenvalue_erf_le σw σb hσw hσb
  refine ⟨η, hη, summable_weight_of_representable _ _ _ σw σb
    (fun ℓ => (Real.exp_pos _).le) (C := C) (fun ℓ => ?_) hf⟩
  have h := hC ℓ
  have hexp : Real.exp (η * |(ℓ : ℝ)|) * Real.exp (-η * |(ℓ : ℝ)|) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (η * |(ℓ : ℝ)|) * mercerEigenvalue erf measurable_erf abs_erf_le_one σw σb ℓ
      ≤ Real.exp (η * |(ℓ : ℝ)|) * (C * Real.exp (-η * |(ℓ : ℝ)|)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = C * (Real.exp (η * |(ℓ : ℝ)|) * Real.exp (-η * |(ℓ : ℝ)|)) := by ring
    _ = C := by rw [hexp, mul_one]

/-- **`prop:eigen-decay` (2), tanh: superpolynomial decay of the eigenvalues.**
`μ_ℓ ≤ C_p |ℓ|^{−p}` for every `p`. -/
@[blueprint "prop:eigen-decay-tanh"
  (statement := /-- For $\sigma=\tanh$ and $\sigma_b>0$, $\mu_\ell=O(|\ell|^{-p})$ for every
    $p>0$: $\sum_kk^{2p}a_k(s)^2=\|N^p\tanh(s\cdot)\|^2_{L^2(\gamma)}<\infty$ for the
    Ornstein--Uhlenbeck number operator $N$, so $\phi\mapsto\tilde\kappa(\cos\phi)$ is
    $C^\infty$ and its Fourier coefficients decay faster than any power. -/)]
theorem mercerEigenvalue_tanh_le (hσw : 0 < σw) (hσb : 0 < σb) (p : ℝ) :
    ∃ C : ℝ, ∀ ℓ : ℤ, ℓ ≠ 0 →
      mercerEigenvalue Real.tanh Real.continuous_tanh.measurable Real.abs_tanh_le_one σw σb ℓ ≤
        C * |(ℓ : ℝ)| ^ (-p) := by
  have hs : 0 < σw ^ 2 + σb ^ 2 := by positivity
  set s := totalScale σw σb with hs_def
  set f : ℝ → ℝ := fun g => Real.tanh (s * g) with hf_def
  /-- `f = tanh(s·)` is smooth with bounded derivatives `s^i tanh^{(i)}(s·)`. -/
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)
  have hb : ∀ i, ∃ M, ∀ y, |iteratedDeriv i f y| ≤ M := fun i => by
    obtain ⟨C, hC⟩ := Real.exists_bound_iteratedDeriv_tanh i
    refine ⟨|s| ^ i * C, fun y => ?_⟩
    rw [hf_def, iteratedDeriv_comp_const_mul Real.contDiff_tanh s]
    simp only [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC (s * y)) (by positivity)
  /-- With `m = ⌈p⌉₊`, `μ_ℓ ≤ ‖f^{(m)}‖² / (|ℓ| − m + 1)^m` for `|ℓ| ≥ m`
  (`mercerEigenvalue_le_of_smooth`, by iterated Gaussian integration by parts). -/
  set m := ⌈p⌉₊ with hm
  have hpm : p ≤ m := Nat.le_ceil p
  set S := ∑' n, gaussianHermiteCoeff (iteratedDeriv m f) n ^ 2 with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => sq_nonneg _
  refine ⟨max (2 ^ m * S) (max 1 ((2 * m : ℝ) ^ p)), fun ℓ hℓ => ?_⟩
  set L := ℓ.natAbs with hL
  have hL1 : 1 ≤ L := Int.natAbs_pos.mpr hℓ
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have habs : |(ℓ : ℝ)| = L := by rw [hL, Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  by_cases hcase : 2 * m ≤ L
  · /-- Large `|ℓ|`: `(|ℓ| − m + 1)^{-m} ≤ 2^m |ℓ|^{-m} ≤ 2^m |ℓ|^{-p}`. -/
    have h1 := mercerEigenvalue_le_of_smooth Real.tanh Real.continuous_tanh.measurable
      Real.abs_tanh_le_one σw σb hs hf hb m ℓ (by omega)
    have hLm : (L : ℝ) / 2 ≤ (L : ℝ) - m + 1 := by
      have : (2 * m : ℝ) ≤ L := by exact_mod_cast hcase
      linarith
    have hLhalf : 0 < (L : ℝ) / 2 := by positivity
    calc mercerEigenvalue Real.tanh Real.continuous_tanh.measurable Real.abs_tanh_le_one σw σb ℓ
        ≤ S / ((L : ℝ) - m + 1) ^ m := h1
      _ ≤ S / ((L : ℝ) / 2) ^ m :=
          div_le_div_of_nonneg_left hS0 (by positivity) (pow_le_pow_left₀ hLhalf.le hLm m)
      _ = 2 ^ m * S * (L : ℝ) ^ (-(m : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow]
          field_simp
      _ ≤ 2 ^ m * S * (L : ℝ) ^ (-p) := by
          gcongr
      _ ≤ max (2 ^ m * S) (max 1 ((2 * m : ℝ) ^ p)) * (L : ℝ) ^ (-p) := by
          gcongr
          exact le_max_left _ _
  · /-- Small `|ℓ| < 2m`: `μ_ℓ ≤ 1 ≤ C |ℓ|^{-p}`. -/
    have hμ := mercerEigenvalue_le_one Real.tanh Real.continuous_tanh.measurable
      Real.abs_tanh_le_one σw σb ℓ
    have hLlt : (L : ℝ) < 2 * m := by exact_mod_cast (not_le.mp hcase)
    have hLpos : (0 : ℝ) < L := by linarith
    rcases le_or_gt 0 p with hp | hp
    · have hm0 : (0 : ℝ) < 2 * m := by linarith
      have h1 : (2 * m : ℝ) ^ (-p) ≤ (L : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hLpos hLlt.le (by linarith)
      calc mercerEigenvalue Real.tanh Real.continuous_tanh.measurable Real.abs_tanh_le_one σw σb ℓ
          ≤ 1 := hμ
        _ = (2 * m : ℝ) ^ p * (2 * m : ℝ) ^ (-p) := by
            rw [← Real.rpow_add hm0]
            simp
        _ ≤ (2 * m : ℝ) ^ p * (L : ℝ) ^ (-p) := by gcongr
        _ ≤ max (2 ^ m * S) (max 1 ((2 * m : ℝ) ^ p)) * (L : ℝ) ^ (-p) := by
            gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
    · have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (-p) := Real.one_le_rpow hLr (by linarith)
      calc mercerEigenvalue Real.tanh Real.continuous_tanh.measurable Real.abs_tanh_le_one σw σb ℓ
          ≤ 1 := hμ
        _ ≤ 1 * (L : ℝ) ^ (-p) := by rw [one_mul]; exact h1
        _ ≤ max (2 ^ m * S) (max 1 ((2 * m : ℝ) ^ p)) * (L : ℝ) ^ (-p) := by
            gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)

/-- **`prop:eigen-decay` (2), consequence for representable targets.** Under (R) with tanh,
`∑_ℓ |ℓ|^p ⟪f, e_ℓ⟫² < ∞` for every `p` (so `f ∈ C^∞(S¹)`). -/
@[blueprint "prop:eigen-decay-tanh-smooth"
  (statement := /-- For $\sigma=\tanh$, $\sigma_b>0$, (R) implies
    $\sum_\ell|\ell|^{p}\|P_\ell f\|^2<\infty$ for every $p$, so $\|P_\ell f\|=O(|\ell|^{-p})$
    for every $p$ and $f\in C^\infty(S^1)$. -/)]
theorem summable_rpow_of_representable_tanh (hσw : 0 < σw) (hσb : 0 < σb) (p : ℝ)
    {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature Real.tanh Real.continuous_tanh.measurable
      Real.abs_tanh_le_one) circleMeasure (hiddenLaw σw σb) f) :
    Summable fun ℓ : ℤ => |(ℓ : ℝ)| ^ p * ⟪f, trigMode ℓ⟫ ^ 2 := by
  obtain ⟨C, hC⟩ := mercerEigenvalue_tanh_le σw σb hσw hσb p
  refine summable_weight_of_representable _ _ _ σw σb (fun ℓ => Real.rpow_nonneg (abs_nonneg _) _)
    (C := max C 1) (fun ℓ => ?_) hf
  by_cases hℓ : ℓ = 0
  · subst hℓ
    by_cases hp : p = 0
    · subst hp
      simp only [Int.cast_zero, abs_zero, Real.rpow_zero, one_mul]
      exact (mercerEigenvalue_le_one _ _ _ σw σb 0).trans (le_max_right _ _)
    · simp [Real.zero_rpow hp]
  · have habs : 0 < |(ℓ : ℝ)| := abs_pos.mpr (by exact_mod_cast hℓ)
    have h := hC ℓ hℓ
    have hinv : |(ℓ : ℝ)| ^ p * |(ℓ : ℝ)| ^ (-p) = 1 := by
      rw [← Real.rpow_add habs]; simp
    calc |(ℓ : ℝ)| ^ p * mercerEigenvalue Real.tanh _ _ σw σb ℓ
        ≤ |(ℓ : ℝ)| ^ p * (C * |(ℓ : ℝ)| ^ (-p)) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg _) _)
      _ = C * (|(ℓ : ℝ)| ^ p * |(ℓ : ℝ)| ^ (-p)) := by ring
      _ = C := by rw [hinv, mul_one]
      _ ≤ max C 1 := le_max_left _ _

end Decay

end

end LeanTends2Ridgelet
