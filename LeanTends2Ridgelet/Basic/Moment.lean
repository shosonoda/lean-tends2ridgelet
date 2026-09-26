import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.ToMathlib.DonskerVaradhan
import LeanTends2Ridgelet.ToMathlib.GaussianMoments

/-!
# Finite relative entropy implies finite second amplitude moment

Lemma `lem:moment` of the paper (Section 2): for `ρ ∈ 𝒟`, i.e. a probability measure on
`Θ = ℝ × Z` with `KL(ρ‖μ_U) < ∞`, and every `η ∈ (0,1)`,

`∫ a² dρ ≤ (2β/(ηλ)) [KL(ρ‖μ_U) + ½ log(1/(1-η))]`,

in particular (`η = 1/2`) `∫ a² dρ ≤ (4β/λ) [KL(ρ‖μ_U) + ½ log 2]`.  The proof is the
Donsker–Varadhan inequality with `g(θ) = (ηλ/(2β)) a²` and the Gaussian exponential moment
`∫ e^{s a²} 𝒩(0, β/λ)(da) = (1-η)^{-1/2}` of the first marginal of `μ_U`.

Consequences: `a² ∈ L¹(ρ)`, `a ∈ L¹(ρ)`, `∫ |a| dρ ≤ (∫ a² dρ)^{1/2}`, and the realization
`F_ρ` is well defined and bounded by `∫ |a| dρ` (`abs_realization_le_of_klDiv_ne_top`; the
bound `abs_realization_le` for `a ∈ L¹(ρ)` is in `LeanTends2Ridgelet.Setting.Measures`, and the
instance `isProbabilityMeasure_gibbsRef` in `LeanTends2Ridgelet.Setting.FreeEnergy`).

Since the Bochner integral of a non-integrable function is `0`, the integrability of `a²` is
established first, through a Lebesgue-integral form of the Donsker–Varadhan inequality obtained
by truncation `g ∧ n ↑ g` and monotone convergence
(`InformationTheory.lintegral_ofReal_le_of_klDiv_ne_top`, `ToMathlib/DonskerVaradhan`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace LeanTends2Ridgelet

open InformationTheory

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The first marginal of the Gibbs reference measure -/

/-- Integrals of functions of the amplitude alone against `μ_U` are integrals against the
`a`-marginal `𝒩(0, β/λ)`. -/
@[blueprint "lem:gibbs-reference-fst-integral"
  (statement := /-- For $\nu_0\in\calP(Z)$ and $f\colon\R\to\R$ measurable,
    $\int_\Theta f(a)\,\mu_U(\dd a\dd z)=\int_{\R} f(a)\,\calN(0,\beta/\lambda)(\dd a)$. -/)]
theorem integral_fst_gibbsRef (lam β : ℝ) (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (gaussianReal 0 (β / lam).toNNReal)) :
    ∫ θ, f θ.1 ∂gibbsRef lam β ν₀ = ∫ a, f a ∂gaussianReal 0 (β / lam).toNNReal := by
  have hmap : (gibbsRef lam β ν₀).map Prod.fst = gaussianReal 0 (β / lam).toNNReal := by
    unfold gibbsRef
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hmap] at hf
  rw [← hmap, integral_map measurable_fst.aemeasurable hf]

/-- The exponential-square moment of the amplitude under `μ_U`:
`∫ e^{s a²} dμ_U = (1 - 2 s β/λ)^{-1/2}` for `2 s β/λ < 1`, with integrability. -/
@[blueprint "lem:gibbs-reference-exp-moment"
  (statement := /-- Let $\lambda,\beta>0$, $\nu_0\in\calP(Z)$ and $2s\beta/\lambda<1$. Then
    $a\mapsto e^{sa^2}$ is $\mu_U$-integrable and
    $\int_\Theta e^{sa^2}\,\mu_U(\dd\theta)=(1-2s\beta/\lambda)^{-1/2}$. -/)]
theorem integral_exp_mul_fst_sq_gibbsRef {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {s : ℝ} (hs : 2 * s * (β / lam) < 1) :
    Integrable (fun θ : ℝ × Z => Real.exp (s * θ.1 ^ 2)) (gibbsRef lam β ν₀) ∧
      ∫ θ, Real.exp (s * θ.1 ^ 2) ∂gibbsRef lam β ν₀ = (√(1 - 2 * s * (β / lam)))⁻¹ := by
  have hv : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  have hs' : 2 * s * ((β / lam).toNNReal : ℝ) < 1 := by rwa [hv]
  have hG : Integrable (fun a : ℝ => Real.exp (s * a ^ 2)) (gaussianReal 0 (β / lam).toNNReal) :=
    integrable_exp_mul_sq_gaussianReal hs'
  refine ⟨?_, ?_⟩
  · unfold gibbsRef
    exact hG.comp_fst ν₀
  · rw [integral_fst_gibbsRef lam β ν₀ hG.aestronglyMeasurable,
      integral_exp_mul_sq_gaussianReal hs', hv]

/-! ### The second-moment bound -/

/-- **Lemma `lem:moment`.** For `ρ ∈ 𝒟` and `η ∈ (0,1)`,
`∫ a² dρ ≤ (2β/(ηλ)) [KL(ρ‖μ_U) + ½ log(1/(1-η))]`. -/
@[blueprint "lem:moment"
  (statement := /-- Let $\lambda,\beta>0$, $\nu_0\in\calP(Z)$, and let $\rho\in\calD$, i.e.
    $\rho\in\calP(\Theta)$ with $\KL(\rho\|\mu_U)<\infty$. For every $\eta\in(0,1)$,
    \[
      \int_\Theta a^2\,\rho(\dd a\dd z)\le\frac{2\beta}{\eta\lambda}
      \Bigl[\KL(\rho\|\mu_U)+\tfrac12\log\tfrac1{1-\eta}\Bigr].
    \]
    Only $|\varphi_z|\le1$ of (A3) and $\nu_0\in\calP(Z)$ of (A4), (A5) enter. -/)]
theorem integral_fst_sq_le_of_klDiv_ne_top {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∫ θ, θ.1 ^ 2 ∂ρ ≤ 2 * β / (η * lam) *
      ((klDiv ρ (gibbsRef lam β ν₀)).toReal + 1 / 2 * Real.log (1 / (1 - η))) := by
  /-- Step 1: the test function `g(θ) = c a²` with `c = ηλ/(2β)`, so that `2 c β/λ = η < 1`. -/
  set c : ℝ := η * lam / (2 * β) with hc_def
  have hc : 0 < c := by positivity
  have h2c : 2 * c * (β / lam) = η := by
    rw [hc_def]; field_simp
  have hgm : Measurable fun θ : ℝ × Z => c * θ.1 ^ 2 := (measurable_fst.pow_const 2).const_mul c
  have hg0 : ∀ θ : ℝ × Z, 0 ≤ c * θ.1 ^ 2 := fun θ => by positivity
  /-- Step 2: the Gaussian exponential moment `∫ e^g dμ_U = (1-η)^{-1/2}`. -/
  obtain ⟨hexp, hZ⟩ := integral_exp_mul_fst_sq_gibbsRef hlam hβ ν₀ (s := c) (by rw [h2c]; exact hη1)
  rw [h2c] at hZ
  /-- Step 3: `g ∈ L¹(ρ)` (Lebesgue-integral Donsker–Varadhan), hence `a² ∈ L¹(ρ)`. -/
  have hint : Integrable (fun θ : ℝ × Z => c * θ.1 ^ 2) ρ :=
    integrable_of_klDiv_ne_top hkl hgm hg0 hexp
  /-- Step 4: the Donsker–Varadhan inequality `c ∫ a² dρ ≤ KL + log (1-η)^{-1/2}`. -/
  have hdv := integral_le_toReal_klDiv_add_log_integral_exp hkl hint hexp
  rw [integral_const_mul, hZ] at hdv
  /-- Step 5: `log (1-η)^{-1/2} = ½ log (1/(1-η))`, and divide by `c`. -/
  have hlog : Real.log (√(1 - η))⁻¹ = 1 / 2 * Real.log (1 / (1 - η)) := by
    rw [Real.log_inv, Real.log_sqrt (by linarith), Real.log_div one_ne_zero (by linarith),
      Real.log_one]
    ring
  rw [hlog] at hdv
  calc ∫ θ, θ.1 ^ 2 ∂ρ = c⁻¹ * (c * ∫ θ, θ.1 ^ 2 ∂ρ) := by rw [inv_mul_cancel_left₀ hc.ne']
    _ ≤ c⁻¹ * ((klDiv ρ (gibbsRef lam β ν₀)).toReal + 1 / 2 * Real.log (1 / (1 - η))) := by
        gcongr
    _ = 2 * β / (η * lam) *
        ((klDiv ρ (gibbsRef lam β ν₀)).toReal + 1 / 2 * Real.log (1 / (1 - η))) := by
        rw [hc_def, inv_div]

/-- **Lemma `lem:moment`, the case `η = 1/2`.** For `ρ ∈ 𝒟`,
`∫ a² dρ ≤ (4β/λ) [KL(ρ‖μ_U) + ½ log 2]`. -/
@[blueprint "lem:moment-half"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:moment}, taking $\eta=1/2$,
    $\int_\Theta a^2\dd\rho\le\frac{4\beta}{\lambda}
    \bigl[\KL(\rho\|\mu_U)+\tfrac12\log2\bigr]$. -/)]
theorem integral_fst_sq_le_of_klDiv_ne_top_half {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    ∫ θ, θ.1 ^ 2 ∂ρ ≤ 4 * β / lam *
      ((klDiv ρ (gibbsRef lam β ν₀)).toReal + 1 / 2 * Real.log 2) := by
  have h := integral_fst_sq_le_of_klDiv_ne_top hlam hβ ν₀ ρ hkl (η := 1 / 2) (by norm_num)
    (by norm_num)
  have h1 : (2 : ℝ) * β / (1 / 2 * lam) = 4 * β / lam := by
    field_simp
    ring
  have h2 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rwa [h1, h2] at h

/-! ### Consequences: integrability of the amplitude and boundedness of the realization -/

/-- For `ρ ∈ 𝒟`, `a² ∈ L¹(ρ)`. -/
@[blueprint "lem:moment-integrable-sq"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:moment}, $\int_\Theta a^2\dd\rho<\infty$,
    i.e. $a\mapsto a^2$ is $\rho$-integrable. -/)]
theorem integrable_fst_sq_of_klDiv_ne_top {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ := by
  /-- The test function `g(θ) = (λ/(4β)) a²` of the case `η = 1/2`. -/
  set c : ℝ := lam / (4 * β) with hc_def
  have hc : 0 < c := by positivity
  have h2c : 2 * c * (β / lam) < 1 := by
    rw [hc_def]
    have : 2 * (lam / (4 * β)) * (β / lam) = 1 / 2 := by field_simp; ring
    rw [this]; norm_num
  obtain ⟨hexp, -⟩ := integral_exp_mul_fst_sq_gibbsRef hlam hβ ν₀ h2c
  have hint : Integrable (fun θ : ℝ × Z => c * θ.1 ^ 2) ρ :=
    integrable_of_klDiv_ne_top hkl ((measurable_fst.pow_const 2).const_mul c)
      (fun θ => by positivity) hexp
  have := hint.const_mul c⁻¹
  simpa [inv_mul_cancel_left₀ hc.ne'] using this

/-- If `a² ∈ L¹(ρ)` for a finite measure `ρ`, then `a ∈ L¹(ρ)`. -/
@[blueprint "lem:integrable-fst-of-sq"
  (statement := /-- If $\rho$ is a finite measure on $\Theta$ with $\int a^2\dd\rho<\infty$, then
    $\int|a|\dd\rho<\infty$ (since $|a|\le a^2+1$). -/)]
theorem integrable_fst_of_integrable_sq (ρ : Measure (ℝ × Z)) [IsFiniteMeasure ρ]
    (hsq : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ) :
    Integrable (fun θ : ℝ × Z => θ.1) ρ :=
  (hsq.add (integrable_const 1)).mono' measurable_fst.aestronglyMeasurable
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs θ.1, abs_nonneg θ.1, sq_nonneg (|θ.1| - 1)])

/-- For `ρ ∈ 𝒟`, `a ∈ L¹(ρ)` and `a² ∈ L¹(ρ)`. -/
@[blueprint "lem:moment-integrable"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:moment}, $\int|a|\dd\rho<\infty$ and
    $\int a^2\dd\rho<\infty$. -/)]
theorem integrable_fst_of_klDiv_ne_top {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    Integrable (fun θ : ℝ × Z => θ.1) ρ ∧ Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ :=
  ⟨integrable_fst_of_integrable_sq ρ (integrable_fst_sq_of_klDiv_ne_top hlam hβ ν₀ ρ hkl),
    integrable_fst_sq_of_klDiv_ne_top hlam hβ ν₀ ρ hkl⟩

/-- Cauchy–Schwarz: `∫ |a| dρ ≤ (∫ a² dρ)^{1/2}` for a probability measure `ρ` with
`a² ∈ L¹(ρ)`. -/
@[blueprint "lem:abs-fst-le-sqrt"
  (statement := /-- For $\rho\in\calP(\Theta)$ with $\int a^2\dd\rho<\infty$,
    $\int|a|\dd\rho\le\bigl(\int a^2\dd\rho\bigr)^{1/2}$ (Cauchy--Schwarz). -/)]
theorem integral_abs_fst_le_sqrt (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hsq : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ) :
    ∫ θ, |θ.1| ∂ρ ≤ √(∫ θ, θ.1 ^ 2 ∂ρ) := by
  /-- `Var[|a|] = ∫ a² − (∫ |a|)² ≥ 0`. -/
  have hmem : MemLp (fun θ : ℝ × Z => |θ.1|) 2 ρ :=
    (memLp_two_iff_integrable_sq measurable_fst.abs.aestronglyMeasurable).mpr (by
      simpa [sq_abs] using hsq)
  have hvar := variance_nonneg (fun θ : ℝ × Z => |θ.1|) ρ
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  refine (Real.le_sqrt (integral_nonneg fun θ => abs_nonneg _)
    (integral_nonneg fun θ => sq_nonneg _)).mpr ?_
  linarith

/-- For `ρ ∈ 𝒟`, `∫ |a| dρ ≤ (∫ a² dρ)^{1/2}`. -/
@[blueprint "lem:moment-abs"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:moment},
    $\int|a|\dd\rho\le\bigl(\int a^2\dd\rho\bigr)^{1/2}<\infty$. -/)]
theorem integral_abs_fst_le_sqrt_of_klDiv_ne_top {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    ∫ θ, |θ.1| ∂ρ ≤ √(∫ θ, θ.1 ^ 2 ∂ρ) :=
  integral_abs_fst_le_sqrt ρ (integrable_fst_sq_of_klDiv_ne_top hlam hβ ν₀ ρ hkl)

/-- For `ρ ∈ 𝒟`, the realization is bounded by `∫ |a| dρ ≤ (∫ a² dρ)^{1/2}`. -/
@[blueprint "lem:realization-bound-domain"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:moment}, for every $x\in\calX$,
    $|F_\rho(x)|\le\int|a|\dd\rho\le\bigl(\int a^2\dd\rho\bigr)^{1/2}$. -/)]
theorem abs_realization_le_of_klDiv_ne_top (Φ : Feature X Z) {lam β : ℝ} (hlam : 0 < lam)
    (hβ : 0 < β) (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ] (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) (x : X) :
    |realization Φ ρ x| ≤ ∫ θ, |θ.1| ∂ρ ∧ ∫ θ, |θ.1| ∂ρ ≤ √(∫ θ, θ.1 ^ 2 ∂ρ) :=
  ⟨abs_realization_le Φ ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hkl).1 x,
    integral_abs_fst_le_sqrt_of_klDiv_ne_top hlam hβ ν₀ ρ hkl⟩

end LeanTends2Ridgelet
