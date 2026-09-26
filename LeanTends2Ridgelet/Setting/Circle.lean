import Mathlib
import Architect
import OperatorRidgelet.ToMathlib.HermiteGaussian
import LeanTends2Ridgelet.Setting.Feature

/-!
# Setting of the explicit geometry on the circle

Section 11 (`subsec:sphere`) of the paper, the case `m = 2`: inputs uniform on the circle
`S¹ ⊂ ℝ²` and a Gaussian hidden law with bias.  The definitions:

* the input space is the additive circle `AddCircle (2π)` of angles `θ`, with the normalized
  arc-length measure `τ = haarAddCircle` (Mathlib's Fourier theory lives there), and the point
  `x(θ) = (cos θ, sin θ) ∈ ℝ²` is `circlePoint θ = e^{iθ} ∈ ℂ`, where `ℂ` is the Euclidean plane
  `ℝ²` (`⟪w, z⟫_ℝ = w₁z₁ + w₂z₂`); rotations of the plane are then the multiplications by unit
  complex numbers;
* the feature `φ_{(w,b)}(θ) = σ(⟪w, x(θ)⟫ − b)` (`circleFeature`) for a bounded measurable
  activation `σ` with `|σ| ≤ 1` (`tanh`, `erf`), on the hidden-parameter space `Z = ℂ × ℝ`;
* the hidden law `ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` (`hiddenLaw`), with the isotropic Gaussian
  `𝒩(0, σ_w² I₂) = (σ_w ·)_* stdGaussian ℂ` (`weightLaw`);
* the kernel function `k_ν(x, x') = ∫ φ_z(x) φ_z(x') ν(dz)` of a feature map (`kernelFun`), the
  zonal function `κ(φ) = k_{ν₀}(x(φ), x(0))` (`zonalKernel`; `k_{ν₀}(x(θ), x(θ')) = κ(θ − θ')` is
  `kernelFun_eq_zonalKernel` in `ExplicitGeometry/Circle`) and its Fourier coefficients
  `μ_ℓ = ∫ κ(φ) cos(ℓφ) τ(dφ)` (`mercerEigenvalue`), the Mercer eigenvalues of `K_{ν₀}`;
* the real Fourier modes `cos(ℓθ)`, `sin(ℓθ)` (`cosMode`, `sinMode`, as functions and as elements
  `cosModeLp`, `sinModeLp` of `L²(τ)`) and the real trigonometric system `trigMode : ℤ → L²(τ)`,
  `trigMode 0 = 1`, `trigMode ℓ = √2 cos(ℓθ)` (`ℓ > 0`), `trigMode ℓ = √2 sin(ℓθ)` (`ℓ < 0`),
  an orthonormal basis of `L²(τ)` (`trigBasis` in `ExplicitGeometry/Circle`), so that the
  paper's `‖P_ℓ f‖² = ⟪f, e_ℓ⟫² + ⟪f, e_{−ℓ}⟫²`;
* the Hermite coefficients `a_k(s) = 𝔼[σ(sG) h_k(G)]` of the activation (`hermiteCoeff`) and
  the dual activation `κ_s(ρ) = ∑ a_k(s)² ρ^k` (`dualActivation`) of `lem:hermite-kernel`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory Real Complex
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

/-- The period `2π` of the circle is positive (needed by Mathlib's Fourier theory on
`AddCircle (2π)`). -/
instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The circle and the point `x(θ)` -/

/-- The normalized arc-length measure `τ` on the circle `S¹ = AddCircle (2π)` (the Haar
probability measure). -/
@[blueprint "def:circle-measure"
  (statement := /-- Let $P_X=\tau$ be the normalized arc-length measure on
    $S^1=\R/2\pi\mathbb Z$, i.e.\ the Haar probability measure of the additive circle. -/)]
abbrev circleMeasure : Measure (AddCircle (2 * π)) := AddCircle.haarAddCircle

/-- The point `x(θ) = (cos θ, sin θ)` of the unit circle, as the unit complex number
`e^{iθ} ∈ ℂ = ℝ²`. -/
@[blueprint "def:circle-point"
  (statement := /-- For $\theta\in\R/2\pi\mathbb Z$ let $x(\theta):=(\cos\theta,\sin\theta)\in\R^2$,
    identified with $e^{i\theta}\in\mathbb C=\R^2$. -/)]
def circlePoint (θ : AddCircle (2 * π)) : ℂ := (AddCircle.toCircle θ : ℂ)

theorem circlePoint_coe (t : ℝ) : circlePoint (t : AddCircle (2 * π)) = Complex.exp (t * I) := by
  rw [circlePoint, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

theorem circlePoint_zero : circlePoint (0 : AddCircle (2 * π)) = 1 := by
  simp [circlePoint]

theorem norm_circlePoint (θ : AddCircle (2 * π)) : ‖circlePoint θ‖ = 1 :=
  Circle.norm_coe _

theorem continuous_circlePoint : Continuous circlePoint :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem measurable_circlePoint : Measurable circlePoint := continuous_circlePoint.measurable

/-- `⟪w, x(θ)⟫ = w₁ cos θ + w₂ sin θ`. -/
theorem inner_circlePoint_coe (w : ℂ) (t : ℝ) :
    ⟪w, circlePoint (t : AddCircle (2 * π))⟫ = w.re * Real.cos t + w.im * Real.sin t := by
  rw [Complex.inner, circlePoint_coe]
  simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ### The feature `σ(⟪w, x(θ)⟫ − b)` -/

/-- The feature `φ_{(w,b)}(θ) = σ(⟪w, x(θ)⟫ − b)` on the circle, for a measurable activation `σ`
with `|σ| ≤ 1` (`tanh`, `erf`); the hidden parameter is `z = (w, b) ∈ ℂ × ℝ = ℝ² × ℝ`. -/
@[blueprint "def:circle-feature"
  (statement := /-- Let $\sigma\colon\R\to\R$ be measurable with $|\sigma|\le1$ ($\tanh$ or
    $\operatorname{erf}$). The feature on $S^1$ with hidden parameter $z=(w,b)\in\R^2\times\R$
    is $\varphi_z(x(\theta)):=\sigma(w\cdot x(\theta)-b)=\sigma(w_1\cos\theta+w_2\sin\theta-b)$,
    a feature map in the sense of Definition~\ref{def:feature}. -/)]
def circleFeature (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) :
    Feature (AddCircle (2 * π)) (ℂ × ℝ) where
  φ z θ := σ (⟪z.1, circlePoint θ⟫ - z.2)
  measurable := by
    refine hσ.comp ?_
    exact ((continuous_fst.fst.inner (continuous_circlePoint.comp continuous_snd)).sub
      continuous_fst.snd).measurable
  abs_le_one z θ := hσ1 _

@[simp] theorem circleFeature_apply (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1)
    (z : ℂ × ℝ) (θ : AddCircle (2 * π)) :
    circleFeature σ hσ hσ1 z θ = σ (⟪z.1, circlePoint θ⟫ - z.2) := rfl

/-! ### The Gaussian hidden law -/

/-- The isotropic Gaussian `𝒩(0, σ_w² I₂)` on the plane `ℂ = ℝ²`: the image of the standard
Gaussian under the scaling by `σ_w`. -/
@[blueprint "def:weight-law"
  (statement := /-- $\calN(0,\sigma_w^2I_2)$ on $\R^2$, the law of $\sigma_wG$ for a standard
    Gaussian vector $G$ of $\R^2$. -/)]
def weightLaw (σw : ℝ) : Measure ℂ := (stdGaussian ℂ).map (fun w => σw • w)

instance (σw : ℝ) : IsProbabilityMeasure (weightLaw σw) :=
  Measure.isProbabilityMeasure_map (measurable_const_smul σw).aemeasurable

/-- The variance `σ_b²` as an element of `ℝ≥0`. -/
def biasVariance (σb : ℝ) : NNReal := ⟨σb ^ 2, sq_nonneg σb⟩

/-- The hidden law `ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` on `Z = ℂ × ℝ`. -/
@[blueprint "def:hidden-law"
  (statement := /-- The hidden law is
    $\nu_0=\calN(0,\sigma_w^2I_2)\otimes\calN(0,\sigma_b^2)$ on $Z=\R^2\times\R$,
    $\sigma_w>0$, $\sigma_b\ge0$ (for $\sigma_b=0$ the bias law is $\delta_0$). -/)]
def hiddenLaw (σw σb : ℝ) : Measure (ℂ × ℝ) :=
  (weightLaw σw).prod (gaussianReal 0 (biasVariance σb))

instance (σw σb : ℝ) : IsProbabilityMeasure (hiddenLaw σw σb) := by
  unfold hiddenLaw; infer_instance

/-! ### The kernel function, the zonal function and the Mercer eigenvalues -/

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The kernel function `k_ν(x, x') = ∫ φ_z(x) φ_z(x') ν(dz)` of a feature map and a base
measure, the integral kernel of `K_ν` (`lem:operators-kernel-formula`). -/
@[blueprint "def:kernel-function"
  (statement := /-- For a feature map $\varphi$ and $\nu\in\calP(Z)$ the \emph{kernel function}
    is $k_\nu(x,x'):=\int_Z\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$. -/)]
def kernelFun (Φ : Feature X Z) (ν : Measure Z) (x x' : X) : ℝ :=
  ∫ z, Φ z x * Φ z x' ∂ν

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- The zonal function `κ(φ) = k_{ν₀}(x(φ), x(0))`, so that `k_{ν₀}(x(θ), x(θ')) = κ(θ − θ')`
(`kernelFun_eq_zonalKernel`); it is the paper's `κ̃(cos φ)`. -/
@[blueprint "def:zonal-kernel"
  (statement := /-- The \emph{zonal function} of the kernel is
    $\kappa(\phi):=k_{\nu_0}(x(\phi),x(0))$, $\phi\in\R/2\pi\mathbb Z$; by rotation invariance of
    $\nu_0$, $k_{\nu_0}(x(\theta),x(\theta'))=\kappa(\theta-\theta')$, and
    $\kappa(\phi)=\tilde\kappa(\cos\phi)$ in the notation of Theorem~\ref{thm:sphere}. -/)]
def zonalKernel : AddCircle (2 * π) → ℝ :=
  fun φ => kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) φ 0

/-! ### The Fourier modes -/

/-- The cosine mode `cos(ℓθ) = Re e^{iℓθ}` on the circle. -/
def cosMode (ℓ : ℤ) : AddCircle (2 * π) → ℝ := fun θ => (fourier ℓ θ).re

/-- The sine mode `sin(ℓθ) = Im e^{iℓθ}` on the circle. -/
def sinMode (ℓ : ℤ) : AddCircle (2 * π) → ℝ := fun θ => (fourier ℓ θ).im

theorem cosMode_coe (ℓ : ℤ) (t : ℝ) :
    cosMode ℓ (t : AddCircle (2 * π)) = Real.cos (ℓ * t) := by
  rw [cosMode, fourier_coe_apply]
  have h2 : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have h : 2 * π * I * ℓ * t / (2 * π) = (ℓ * t : ℝ) * I := by
    rw [div_eq_iff h2]; push_cast; ring
  push_cast
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem sinMode_coe (ℓ : ℤ) (t : ℝ) :
    sinMode ℓ (t : AddCircle (2 * π)) = Real.sin (ℓ * t) := by
  rw [sinMode, fourier_coe_apply]
  have h2 : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have h : 2 * π * I * ℓ * t / (2 * π) = (ℓ * t : ℝ) * I := by
    rw [div_eq_iff h2]; push_cast; ring
  push_cast
  rw [h, Complex.exp_ofReal_mul_I_im]

theorem continuous_cosMode (ℓ : ℤ) : Continuous (cosMode ℓ) :=
  Complex.continuous_re.comp (fourier ℓ).continuous

theorem continuous_sinMode (ℓ : ℤ) : Continuous (sinMode ℓ) :=
  Complex.continuous_im.comp (fourier ℓ).continuous

theorem abs_cosMode_le_one (ℓ : ℤ) (θ : AddCircle (2 * π)) : |cosMode ℓ θ| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (by simp [fourier_apply])

theorem abs_sinMode_le_one (ℓ : ℤ) (θ : AddCircle (2 * π)) : |sinMode ℓ θ| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (by simp [fourier_apply])

theorem memLp_cosMode (ℓ : ℤ) : MemLp (cosMode ℓ) 2 circleMeasure :=
  MemLp.of_bound (continuous_cosMode ℓ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact abs_cosMode_le_one ℓ θ)

theorem memLp_sinMode (ℓ : ℤ) : MemLp (sinMode ℓ) 2 circleMeasure :=
  MemLp.of_bound (continuous_sinMode ℓ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact abs_sinMode_le_one ℓ θ)

/-- The cosine mode `cos(ℓθ)` as an element of `L²(τ)`. -/
@[blueprint "def:fourier-modes"
  (statement := /-- The real Fourier modes $\cos(\ell\theta)$, $\sin(\ell\theta)$
    ($\ell\in\mathbb Z$) as elements of $L^2(\tau)$; $\calH_0=\operatorname{span}\{1\}$ and
    $\calH_\ell=\operatorname{span}\{\cos\ell\theta,\sin\ell\theta\}$ for $\ell\ge1$. -/)]
def cosModeLp (ℓ : ℤ) : Lp ℝ 2 circleMeasure := (memLp_cosMode ℓ).toLp _

/-- The sine mode `sin(ℓθ)` as an element of `L²(τ)`. -/
def sinModeLp (ℓ : ℤ) : Lp ℝ 2 circleMeasure := (memLp_sinMode ℓ).toLp _

theorem coeFn_cosModeLp (ℓ : ℤ) :
    (cosModeLp ℓ : AddCircle (2 * π) → ℝ) =ᵐ[circleMeasure] cosMode ℓ :=
  MemLp.coeFn_toLp _

theorem coeFn_sinModeLp (ℓ : ℤ) :
    (sinModeLp ℓ : AddCircle (2 * π) → ℝ) =ᵐ[circleMeasure] sinMode ℓ :=
  MemLp.coeFn_toLp _

/-- The real trigonometric system, indexed by `ℤ`: `e_0 = 1`, `e_ℓ = √2 cos(ℓθ)` for `ℓ > 0`
and `e_ℓ = √2 sin(ℓθ)` for `ℓ < 0`.  It is an orthonormal basis of `L²(τ)` (`trigBasis`), and
`‖P_ℓ f‖² = ⟪f, e_ℓ⟫² + ⟪f, e_{−ℓ}⟫²` for `ℓ ≥ 1`. -/
@[blueprint "def:trig-system"
  (statement := /-- The real trigonometric system $(e_\ell)_{\ell\in\mathbb Z}$ of $L^2(\tau)$:
    $e_0:=1$, $e_\ell:=\sqrt2\cos(\ell\theta)$ for $\ell>0$ and $e_\ell:=\sqrt2\sin(\ell\theta)$
    for $\ell<0$. It is an orthonormal basis of $L^2(\tau)$, $\{e_\ell,e_{-\ell}\}$ is an
    orthonormal basis of $\calH_\ell$ ($\ell\ge1$), and
    $\|P_\ell f\|^2=\langle f,e_\ell\rangle^2+\langle f,e_{-\ell}\rangle^2$. -/)]
def trigMode (ℓ : ℤ) : Lp ℝ 2 circleMeasure :=
  if ℓ = 0 then cosModeLp 0 else if 0 < ℓ then √2 • cosModeLp ℓ else √2 • sinModeLp ℓ

/-- The Mercer eigenvalue `μ_ℓ = ∫ κ(φ) cos(ℓφ) τ(dφ) = (1/2π) ∫₀^{2π} κ̃(cos φ) cos(ℓφ) dφ`, the
`ℓ`-th Fourier (cosine) coefficient of the zonal function; even in `ℓ`. -/
@[blueprint "def:mercer-eigenvalue"
  (statement := /-- $\mu_\ell:=\frac1{2\pi}\int_0^{2\pi}\tilde\kappa(\cos\phi)\cos(\ell\phi)\dd\phi
    =\int\kappa(\phi)\cos(\ell\phi)\,\tau(\dd\phi)$, $\ell\in\mathbb Z$ (even in $\ell$). -/)]
def mercerEigenvalue (ℓ : ℤ) : ℝ :=
  ∫ φ, zonalKernel σ hσ hσ1 σw σb φ * cosMode ℓ φ ∂circleMeasure

/-! ### Hermite coefficients and the dual activation -/

/-- The normalized probabilists' Hermite polynomial `h_k = He_k/√k!`, an orthonormal basis of
`L²(𝒩(0,1))`, evaluated at `g`. -/
def normalizedHermite (k : ℕ) (g : ℝ) : ℝ :=
  (Polynomial.hermiteR k).eval g / √(k.factorial : ℝ)

/-- The Hermite coefficients `a_k(s) = 𝔼[σ(sG) h_k(G)]`, `G ∼ 𝒩(0,1)`, of the scaled activation
(eq. (hermite-coefficients) of the paper). -/
@[blueprint "def:hermite-coefficients"
  (statement := /-- $a_k(s):=\E_{G\sim\gamma}[\sigma(sG)h_k(G)]$ for $k\ge0$, $s\ge0$, where
    $\gamma=\calN(0,1)$ and $h_k=He_k/\sqrt{k!}$ are the normalized probabilists' Hermite
    polynomials. -/)]
def hermiteCoeff (s : ℝ) (k : ℕ) : ℝ :=
  ∫ g, σ (s * g) * normalizedHermite k g ∂gaussianReal 0 1

/-- The dual activation `κ_s(ρ) = ∑_k a_k(s)² ρ^k`. -/
@[blueprint "def:dual-activation"
  (statement := /-- $\kappa_s(\rho):=\sum_{k\ge0}a_k(s)^2\rho^k$, $\rho\in[-1,1]$ (the dual
    activation of Daniely et al.); the series converges absolutely since
    $\sum_ka_k(s)^2=\|\sigma(s\cdot)\|^2_{L^2(\gamma)}\le\|\sigma\|_\infty^2$. -/)]
def dualActivation (s ρ : ℝ) : ℝ :=
  ∑' k : ℕ, hermiteCoeff σ s k ^ 2 * ρ ^ k

/-- The error function `erf(u) = (2/√π) ∫₀^u e^{−t²} dt` (not in Mathlib); bounded by one
(`abs_erf_le_one` in `ExplicitGeometry/CircleHermite`), so that it is an admissible activation. -/
@[blueprint "def:erf"
  (statement := /-- $\operatorname{erf}(u):=\frac2{\sqrt\pi}\int_0^ue^{-t^2}\dd t$; it is odd,
    continuous, real analytic and $|\operatorname{erf}|\le1$. -/)]
def erf (u : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2)

/-- The paper's `s² = σ_w² + σ_b²`, the variance of `⟪w, x⟫ − b` for `‖x‖ = 1`. -/
def totalScale : ℝ := √(σw ^ 2 + σb ^ 2)

/-- The paper's `κ̃(t) = κ_s((σ_w² t + σ_b²)/s²)`, `t = cos φ ∈ [−1, 1]`. -/
def zonalSeries (t : ℝ) : ℝ :=
  dualActivation σ (totalScale σw σb) ((σw ^ 2 * t + σb ^ 2) / (σw ^ 2 + σb ^ 2))

end

end LeanTends2Ridgelet
