import Mathlib
import Architect
import LeanTends2Ridgelet.Structure.GibbsMinimizer
import LeanTends2Ridgelet.RegularizationLimit.Representer
import LeanTends2Ridgelet.ToMathlib.GaussianCompleteSquare

/-!
# Energy comparison under representability

Section 6.2 of the paper (`lem:kl-gaussian-conditional`, `thm:m4-energy`), for the minimizer
`ρ*` of the free energy (`lem:minimizer`, `thm:m1`), with `r* = F_{ρ*} − f`, `s* = S* r*`,
`ν* = ν_{ρ*}`, `m* = −s*/λ` and `κ = λ/β`, under the representability assumption (R) of
`RegularizationLimit/Representer` with the minimum-norm representer `u₀† = S_{ν₀}† f`:

* the measures with Gaussian conditional laws `ρ_{ν,u} = ν(dz) ⊗ 𝒩(u(z), β/λ)(da)`
  (`gaussianConditional`; the competitor `ρ̃_u = ρ_{ν₀,u}` of the paper), their moments,
  realization `S_ν u` and coefficient measure `u ν` (`lem:kl-gaussian-conditional-moments`),
  and their relative entropies: `KL(ρ_{ν,u}‖μ_U) = KL(ν‖ν₀) + (κ/2)‖u‖²_{L²(ν)}`
  (`lem:kl-gaussian-conditional-reference`) and
  `KL(ρ_{ν,u}‖ρ_{ν',u'}) = KL(ν‖ν') + (κ/2)‖u − u'‖²_{L²(ν)}`
  (`lem:kl-gaussian-conditional-pair`), by an explicit density and a Fubini computation;
* `thm:m4-energy`: (a) the energy comparison `L(ρ*) + β KL(ρ*‖μ_U) ≤ (λ/2)‖u₀‖²` for every
  representer `u₀`, hence `‖r*‖² ≤ λ‖u₀†‖²`, `KL(ρ*‖μ_U) ≤ (κ/2)‖u₀†‖²` and
  `KL(ν*‖ν₀) ≤ (κ/2)‖u₀†‖²`; (b) the chain rule
  `KL(ρ*‖μ_U) = KL(ν*‖ν₀) + (κ/2)‖m*‖²_{L²(ν*)}` and the energy bound
  `‖m*‖²_{L²(ν*)} + (2β/λ) KL(ν*‖ν₀) + (2/λ) L(ρ*) ≤ ‖u₀†‖²`; (c) the Pythagorean identity
  `‖u₀‖² = (4/λ) L(ρ*) + ‖m*‖²_{L²(ν*)} + ‖u₀ − m*‖²_{L²(ν₀)} + (2/κ)[KL(ν*‖ν₀) + KL(ν₀‖ν*)]`
  and its consequences; (d) the normalizing constant `Z̃ = Z*/Z₀ = ∫ e^{κ m*²/2} dν₀`,
  `KL(ν*‖ν₀) = (κ/2)‖m*‖²_{L²(ν*)} − log Z̃` and `1 ≤ Z̃ ≤ exp((κ/2)‖u₀†‖²)`.

The conditional mean amplitude is used in its everywhere-defined version `m* = −s*/λ`
(`thm:m1`), as the element `meanAmpLp` of `L²(ν)` for any finite `ν` (`ν*` and `ν₀`); the
definitions `gaussianConditional`, `meanAmpLp` and `hiddenPartition` are in
`Setting/RegularizationLimit`.  In the
project `ν₀` is a primitive probability measure, so the convention (eq:convention-V1) of the
paper ("keep `ν₀` fixed while `(λ, β)` vary") is automatic.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace LeanTends2Ridgelet

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Measures with Gaussian conditional laws -/

section GaussianConditional

variable {lam β : ℝ}

/-- The amplitude kernel of `−λ u` is `z ↦ 𝒩(u(z), β/λ)`. -/
theorem ampKernel_neg_mul_apply (hlam : lam ≠ 0) {u : Z → ℝ} (hu : Measurable u) (z : Z) :
    ampKernel lam β (fun z => -lam * u z) z = gaussianReal (u z) (β / lam).toNNReal := by
  rw [ampKernel_apply (hu.const_mul (-lam))]
  congr 1
  field_simp

/-- The amplitude kernel of `s` is that of `−λ (−s/λ)`. -/
theorem ampKernel_neg_mul_neg_div (hlam : lam ≠ 0) (s : Z → ℝ) :
    (ampKernel lam β fun z => -lam * (-s z / lam)) = ampKernel lam β s := by
  congr 1
  funext z
  field_simp

variable (ν : Measure Z) [IsProbabilityMeasure ν] {u : Z → ℝ}

omit [IsProbabilityMeasure ν] in
/-- `ρ_{ν,u}.map swap = ν ⊗ κ_u`. -/
theorem map_swap_gaussianConditional :
    (gaussianConditional lam β ν u).map Prod.swap = ν ⊗ₘ ampKernel lam β fun z => -lam * u z := by
  unfold gaussianConditional
  rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- `ρ_{ν,u}` is a probability measure. -/
theorem isProbabilityMeasure_gaussianConditional (hu : Measurable u) :
    IsProbabilityMeasure (gaussianConditional lam β ν u) := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu.const_mul (-lam))
  unfold gaussianConditional
  exact Measure.isProbabilityMeasure_map measurable_swap.aemeasurable

/-- The hidden marginal of `ρ_{ν,u}` is `ν`. -/
theorem hiddenMarginal_gaussianConditional (hu : Measurable u) :
    hiddenMarginal (gaussianConditional lam β ν u) = ν := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu.const_mul (-lam))
  unfold hiddenMarginal gaussianConditional
  rw [Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd ν _

/-- Integrability with respect to `ρ_{ν,u}` through the disintegration (Fubini). -/
theorem integrable_gaussianConditional_iff (hlam : lam ≠ 0) (hu : Measurable u)
    {g : ℝ × Z → ℝ} (hg : Measurable g) :
    Integrable g (gaussianConditional lam β ν u) ↔
      (∀ᵐ z ∂ν, Integrable (fun a => g (a, z)) (gaussianReal (u z) (β / lam).toNNReal)) ∧
        Integrable (fun z => ∫ a, ‖g (a, z)‖ ∂gaussianReal (u z) (β / lam).toNNReal) ν := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu.const_mul (-lam))
  unfold gaussianConditional
  rw [integrable_map_measure hg.aestronglyMeasurable measurable_swap.aemeasurable,
    Measure.integrable_compProd_iff (hg.comp measurable_swap).aestronglyMeasurable]
  simp only [Function.comp_apply, Prod.swap_prod_mk, ampKernel_neg_mul_apply hlam hu]

/-- Integration with respect to `ρ_{ν,u}` through the disintegration (Fubini). -/
theorem integral_gaussianConditional (hlam : lam ≠ 0) (hu : Measurable u) {g : ℝ × Z → ℝ}
    (hg : Integrable g (gaussianConditional lam β ν u)) :
    ∫ θ, g θ ∂gaussianConditional lam β ν u =
      ∫ z, ∫ a, g (a, z) ∂gaussianReal (u z) (β / lam).toNNReal ∂ν := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu.const_mul (-lam))
  unfold gaussianConditional at hg ⊢
  rw [integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]
  rw [integrable_map_measure hg.aestronglyMeasurable measurable_swap.aemeasurable] at hg
  have hg' : Integrable (fun p : Z × ℝ => g (Prod.swap p))
      (ν ⊗ₘ ampKernel lam β fun z => -lam * u z) := hg
  rw [Measure.integral_compProd hg']
  simp only [Prod.swap_prod_mk, ampKernel_neg_mul_apply hlam hu]

variable (hlam : 0 < lam) (hβ : 0 < β)
include hlam hβ

/-- The second moment `∫ a² dρ_{ν,u}` is finite for `u ∈ L²(ν)`. -/
theorem integrable_fst_sq_gaussianConditional (hu : Measurable u) (hu2 : MemLp u 2 ν) :
    Integrable (fun θ : ℝ × Z => θ.1 ^ 2) (gaussianConditional lam β ν u) := by
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  rw [integrable_gaussianConditional_iff ν hlam.ne' hu (measurable_fst.pow_const 2)]
  refine ⟨ae_of_all _ fun z => ?_, ?_⟩
  · simpa using (memLp_id_gaussianReal (μ := u z) (v := (β / lam).toNNReal) 2).integrable_sq
  · simp_rw [Real.norm_eq_abs, abs_sq, integral_sq_gaussianReal, hvc]
    exact hu2.integrable_sq.add (integrable_const _)

/-- **`lem:kl-gaussian-conditional` (1), the second moment.**
`∫ a² dρ_{ν,u} = ‖u‖²_{L²(ν)} + β/λ`. -/
@[blueprint "lem:kl-gaussian-conditional-sq-moment"
  (statement := /-- For $\nu\in\calP(Z)$ and $u\in L^2(\nu)$ measurable,
    $\int a^2\dd\rho_{\nu,u}=\|u\|^2_{L^2(\nu)}+\sigma^2$ ($\E X^2=\mu^2+\sigma^2$ for
    $X\sim\calN(\mu,\sigma^2)$, integrated against $\nu$). -/)]
theorem integral_fst_sq_gaussianConditional (hu : Measurable u) (hu2 : MemLp u 2 ν) :
    ∫ θ, θ.1 ^ 2 ∂gaussianConditional lam β ν u = ∫ z, u z ^ 2 ∂ν + β / lam := by
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  rw [integral_gaussianConditional ν hlam.ne' hu
    (integrable_fst_sq_gaussianConditional ν hlam hβ hu hu2)]
  simp_rw [integral_sq_gaussianReal, hvc]
  rw [integral_add hu2.integrable_sq (integrable_const _)]
  simp

/-- `a ∈ L¹(ρ_{ν,u})` for `u ∈ L²(ν)`. -/
theorem integrable_fst_gaussianConditional (hu : Measurable u) (hu2 : MemLp u 2 ν) :
    Integrable (fun θ : ℝ × Z => θ.1) (gaussianConditional lam β ν u) := by
  haveI := isProbabilityMeasure_gaussianConditional ν (lam := lam) (β := β) hu
  exact integrable_fst_of_integrable_sq (gaussianConditional lam β ν u)
    (integrable_fst_sq_gaussianConditional ν hlam hβ hu hu2)

/-- **`lem:kl-gaussian-conditional` (1), the first absolute moment.**
`∫ |a| dρ_{ν,u} ≤ ‖u‖_{L¹(ν)} + σ√(2/π)`, `σ² = β/λ`. -/
@[blueprint "lem:kl-gaussian-conditional-abs-moment"
  (statement := /-- For $\nu\in\calP(Z)$ and $u\in L^2(\nu)$ measurable,
    $\int|a|\dd\rho_{\nu,u}\le\|u\|_{L^1(\nu)}+\sigma\sqrt{2/\pi}<\infty$
    ($\E|X|\le|\mu|+\sigma\sqrt{2/\pi}$ for $X\sim\calN(\mu,\sigma^2)$, and
    $u\in L^2(\nu)\subset L^1(\nu)$). -/)]
theorem integral_abs_fst_gaussianConditional_le (hu : Measurable u) (hu2 : MemLp u 2 ν) :
    ∫ θ, |θ.1| ∂gaussianConditional lam β ν u ≤ ∫ z, |u z| ∂ν + √(2 * β / (π * lam)) := by
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  have hfst := integrable_fst_gaussianConditional ν hlam hβ hu hu2
  have hu1 : Integrable u ν := hu2.integrable one_le_two
  have hsqrt : √(2 * (β / lam) / π) = √(2 * β / (π * lam)) := by
    congr 1; field_simp
  /-- Step 1: the inner Gaussian moment bound `∫ |a| 𝒩(u(z), σ²)(da) ≤ |u(z)| + σ√(2/π)`. -/
  have hinner : ∀ z, ∫ a, |a| ∂gaussianReal (u z) (β / lam).toNNReal ≤
      |u z| + √(2 * β / (π * lam)) := fun z => by
    have := integral_abs_gaussianReal_le (u z) (β / lam).toNNReal
    rwa [hvc, hsqrt] at this
  have hF : Integrable (fun z => ∫ a, |a| ∂gaussianReal (u z) (β / lam).toNNReal) ν := by
    have := ((integrable_gaussianConditional_iff ν hlam.ne' hu measurable_fst.abs).mp
      hfst.abs).2
    simpa only [Real.norm_eq_abs, abs_abs] using this
  have hG : Integrable (fun z => |u z| + √(2 * β / (π * lam))) ν :=
    hu1.abs.add (integrable_const _)
  /-- Step 2: integrate against `ν`. -/
  rw [integral_gaussianConditional ν hlam.ne' hu hfst.abs]
  calc ∫ z, ∫ a, |a| ∂gaussianReal (u z) (β / lam).toNNReal ∂ν
      ≤ ∫ z, (|u z| + √(2 * β / (π * lam))) ∂ν := integral_mono hF hG hinner
    _ = ∫ z, |u z| ∂ν + √(2 * β / (π * lam)) := by
        rw [integral_add hu1.abs (integrable_const _)]
        simp

/-- **`lem:kl-gaussian-conditional` (1), the realization.** `F_{ρ_{ν,u}} = S_ν u` pointwise. -/
@[blueprint "lem:kl-gaussian-conditional-realization"
  (statement := /-- For $\nu\in\calP(Z)$ and $u\in L^2(\nu)$ measurable,
    $F_{\rho_{\nu,u}}(x)=\int_Z\bigl[\int_\R a\,\calN(u(z),\sigma^2)(\dd a)\bigr]
    \varphi_z(x)\,\nu(\dd z)=(S_\nu u)(x)$ for every $x$ (Fubini, since
    $\int|a|\dd\rho_{\nu,u}<\infty$). -/)]
theorem realization_gaussianConditional (Φ : Feature X Z) (hu : Measurable u)
    (hu2 : MemLp u 2 ν) :
    realization Φ (gaussianConditional lam β ν u) = synthesisFun Φ ν u := by
  funext x
  have hfst := integrable_fst_gaussianConditional ν hlam hβ hu hu2
  unfold realization synthesisFun
  rw [integral_gaussianConditional ν hlam.ne' hu (integrable_fst_mul_feature Φ _ hfst x)]
  congr 1
  funext z
  simp only
  rw [integral_mul_const, integral_id_gaussianReal]

/-- **`lem:kl-gaussian-conditional` (1), the coefficient measure.** `Πρ_{ν,u} = u ν`. -/
@[blueprint "lem:kl-gaussian-conditional-moments"
  (statement := /-- For $\nu\in\calP(Z)$ and $u\in L^2(\nu)$ (measurable),
    $\int|a|\dd\rho_{\nu,u}\le\|u\|_{L^1(\nu)}+\sigma\sqrt{2/\pi}<\infty$,
    $\int a^2\dd\rho_{\nu,u}=\|u\|^2_{L^2(\nu)}+\sigma^2$, $F_{\rho_{\nu,u}}=S_\nu u$ and
    $\Pi\rho_{\nu,u}=u\,\nu$. (For $X\sim\calN(\mu,\sigma^2)$, $\E|X|\le|\mu|+\sigma\sqrt{2/\pi}$
    and $\E X^2=\mu^2+\sigma^2$; apply this with $\mu=u(z)$ and integrate against $\nu$; Fubini
    gives $F_{\rho_{\nu,u}}(x)=\int_Z[\int_\R a\,\calN(u(z),\sigma^2)(\dd a)]\varphi_z(x)\nu(\dd z)
    =(S_\nu u)(x)$ and likewise $\Pi\rho_{\nu,u}=u\nu$.) -/)]
theorem coeffMeasure_gaussianConditional (hu : Measurable u) (hu2 : MemLp u 2 ν) :
    coeffMeasure (gaussianConditional lam β ν u) = ν.withDensityᵥ u := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu.const_mul (-lam))
  have hfst := integrable_fst_gaussianConditional ν hlam hβ hu hu2
  have hu1 : Integrable u ν := hu2.integrable one_le_two
  have hmeas : Measurable fun p : Z × ℝ => p.2 := measurable_snd
  have hint : Integrable (fun p : Z × ℝ => p.2)
      ((gaussianConditional lam β ν u).map Prod.swap) := by
    rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_swap.aemeasurable]
    exact hfst
  rw [map_swap_gaussianConditional] at hint
  refine VectorMeasure.ext fun A hA => ?_
  rw [coeffMeasure, VectorMeasure.map_apply _ measurable_snd hA,
    withDensityᵥ_apply hfst (measurable_snd hA), withDensityᵥ_apply hu1 hA]
  /-- Step 1: transport the set integral through the disintegration. -/
  have h1 : ∫ θ in Prod.snd ⁻¹' A, θ.1 ∂gaussianConditional lam β ν u =
      ∫ p in A ×ˢ Set.univ, p.2 ∂(gaussianConditional lam β ν u).map Prod.swap := by
    rw [setIntegral_map (hA.prod MeasurableSet.univ) hmeas.aestronglyMeasurable
      measurable_swap.aemeasurable]
    have hset : Prod.swap ⁻¹' (A ×ˢ (Set.univ : Set ℝ)) = (Prod.snd ⁻¹' A : Set (ℝ × Z)) := by
      ext θ; simp
    rw [hset]; rfl
  rw [h1, map_swap_gaussianConditional,
    Measure.setIntegral_compProd hA MeasurableSet.univ hint.integrableOn]
  /-- Step 2: the inner integral is the Gaussian mean `u(z)`. -/
  refine setIntegral_congr_fun hA fun z _ => ?_
  simp only [Measure.restrict_univ]
  rw [ampKernel_neg_mul_apply hlam.ne' hu, integral_id_gaussianReal]

omit hβ in
/-- The Gibbs reference measure is `ρ_{ν₀,0}`. -/
theorem gibbsRef_eq_gaussianConditional_zero :
    gibbsRef lam β ν = gaussianConditional lam β ν fun _ => 0 := by
  have hk : (ampKernel lam β fun z => -lam * (fun _ : Z => (0 : ℝ)) z) =
      Kernel.const Z (gaussianReal 0 (β / lam).toNNReal) := by
    ext1 z
    rw [ampKernel_neg_mul_apply hlam.ne' measurable_const, Kernel.const_apply]
  unfold gaussianConditional gibbsRef
  rw [hk, Measure.compProd_const, Measure.prod_swap]

end GaussianConditional

/-! ### Relative entropies of measures with Gaussian conditional laws -/

section KL

variable {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
include hlam hβ

/-- **The density of `ρ_{ν,u}` with respect to `ρ_{ν',u'}`** for `ν ≪ ν'`:
`dρ_{ν,u}/dρ_{ν',u'}(a, z) = (dν/dν')(z) exp(κ (a(u − u')(z) − (u² − u'²)(z)/2))`,
`κ = λ/β = 1/σ²`. -/
@[blueprint "lem:gaussian-conditional-density"
  (statement := /-- If $\nu\ll\nu'$ and $u,u'$ are measurable then $\rho_{\nu,u}\ll\rho_{\nu',u'}$
    with
    $\frac{\dd\rho_{\nu,u}}{\dd\rho_{\nu',u'}}(a,z)
    =\frac{\dd\nu}{\dd\nu'}(z)\exp\Bigl(\frac{-(a-u(z))^2+(a-u'(z))^2}{2\sigma^2}\Bigr)
    =\frac{\dd\nu}{\dd\nu'}(z)
    \exp\Bigl(\kappa\bigl(a(u-u')(z)-\tfrac12(u^2-u'{}^2)(z)\bigr)\Bigr)$. -/)]
theorem gaussianConditional_eq_withDensity {ν ν' : Measure Z} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {u u' : Z → ℝ} (hu : Measurable u) (hu' : Measurable u')
    (hac : ν ≪ ν') :
    gaussianConditional lam β ν u = (gaussianConditional lam β ν' u').withDensity fun θ =>
      ν.rnDeriv ν' θ.2 * ENNReal.ofReal (Real.exp
        (lam / β * (θ.1 * (u θ.2 - u' θ.2) - (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2))) := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu.const_mul (-lam))
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) (hu'.const_mul (-lam))
  have hv : (β / lam).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  set E : ℝ × Z → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp
    (lam / β * (θ.1 * (u θ.2 - u' θ.2) - (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2))) with hE
  have hEm : Measurable E := by
    simp only [hE]
    fun_prop
  have hGm : Measurable fun θ : ℝ × Z => ν.rnDeriv ν' θ.2 * E θ :=
    ((Measure.measurable_rnDeriv ν ν').comp measurable_snd).mul hEm
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hGm hg]
  unfold gaussianConditional
  rw [lintegral_map hg measurable_swap, lintegral_map (hGm.mul hg) measurable_swap,
    Measure.lintegral_compProd (f := fun p => g p.swap) (hg.comp measurable_swap),
    Measure.lintegral_compProd (f := fun p => ((fun θ => ν.rnDeriv ν' θ.2 * E θ) * g) p.swap)
      ((hGm.mul hg).comp measurable_swap)]
  simp only [Prod.swap_prod_mk, Pi.mul_apply]
  /-- The exponent in the Gaussian shift identity, with `σ² = β/λ`. -/
  have hexp : ∀ z a, (a * (u z - u' z) - (u z ^ 2 - u' z ^ 2) / 2) /
      ((β / lam).toNNReal : ℝ) = lam / β * (a * (u z - u' z) - (u z ^ 2 - u' z ^ 2) / 2) := by
    intro z a
    rw [hvc]
    field_simp
  have hEg : Measurable fun p : Z × ℝ => E (p.2, p.1) * g (p.2, p.1) :=
    (hEm.mul hg).comp measurable_swap
  symm
  calc ∫⁻ z, ∫⁻ a, ν.rnDeriv ν' z * E (a, z) * g (a, z)
          ∂ampKernel lam β (fun z => -lam * u' z) z ∂ν'
      = ∫⁻ z, ν.rnDeriv ν' z *
          ∫⁻ a, E (a, z) * g (a, z) ∂ampKernel lam β (fun z => -lam * u' z) z ∂ν' := by
        congr 1; funext z
        rw [← lintegral_const_mul (f := fun a => E (a, z) * g (a, z)) _
          ((hEm.mul hg).comp measurable_prodMk_right)]
        congr 1; funext a
        ring
    _ = ∫⁻ z, ∫⁻ a, E (a, z) * g (a, z) ∂ampKernel lam β (fun z => -lam * u' z) z ∂ν :=
        lintegral_rnDeriv_mul hac (hEg.lintegral_kernel_prod_right'
          (κ := ampKernel lam β fun z => -lam * u' z)).aemeasurable
    _ = ∫⁻ z, ∫⁻ a, g (a, z) ∂ampKernel lam β (fun z => -lam * u z) z ∂ν := by
        /-- For fixed `z`, the Gaussian shift identity `E(·, z) 𝒩(u'(z), σ²) = 𝒩(u(z), σ²)`. -/
        congr 1; funext z
        rw [ampKernel_neg_mul_apply hlam.ne' hu', ampKernel_neg_mul_apply hlam.ne' hu]
        have hEz : Measurable fun a : ℝ => ENNReal.ofReal (Real.exp
            ((a * (u z - u' z) - (u z ^ 2 - u' z ^ 2) / 2) / ((β / lam).toNNReal : ℝ))) := by
          fun_prop
        have hgz : Measurable fun a : ℝ => g (a, z) := hg.comp measurable_prodMk_right
        rw [← gaussianReal_withDensity_exp_shift hv (u z) (u' z),
          lintegral_withDensity_eq_lintegral_mul _ hEz hgz]
        congr 1
        funext a
        simp only [Pi.mul_apply, hE, hexp]

/-- **`lem:kl-gaussian-conditional` (3).** For `ν ≪ ν'` with `KL(ν‖ν') < ∞` and
`u, u' ∈ L²(ν)`, `KL(ρ_{ν,u}‖ρ_{ν',u'}) < ∞` and
`KL(ρ_{ν,u}‖ρ_{ν',u'}) = KL(ν‖ν') + (κ/2)‖u − u'‖²_{L²(ν)}`. -/
@[blueprint "lem:kl-gaussian-conditional-pair"
  (statement := /-- If $\nu,\nu'\in\calP(Z)$, $u\in L^2(\nu)$, $u'$ measurable, $\nu\ll\nu'$,
    $\KL(\nu\|\nu')<\infty$ and $u'\in L^2(\nu)$, then $\KL(\rho_{\nu,u}\|\rho_{\nu',u'})<\infty$
    and
    \[
      \KL(\rho_{\nu,u}\|\rho_{\nu',u'})=\KL(\nu\|\nu')+\frac\kappa2\|u-u'\|^2_{L^2(\nu)} .
    \]
    (By Lemma~\ref{lem:gaussian-conditional-density},
    $\log\frac{\dd\rho_{\nu,u}}{\dd\rho_{\nu',u'}}=\log\frac{\dd\nu}{\dd\nu'}(z)
    +\kappa(a(u-u')-\tfrac12(u^2-u'{}^2))$, which is $\rho_{\nu,u}$-integrable since
    $|a(u-u')|\le\frac12(a^2+(u-u')^2)$ with $\int a^2\dd\rho_{\nu,u}<\infty$; and
    $\int a\,\calN(u,\sigma^2)(\dd a)=u$ gives $\int\kappa(u(u-u')-\tfrac12(u^2-u'{}^2))\dd\nu
    =\frac\kappa2\|u-u'\|^2_{L^2(\nu)}$.) -/)]
theorem klDiv_gaussianConditional_pair {ν ν' : Measure Z} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {u u' : Z → ℝ} (hu : Measurable u) (hu' : Measurable u')
    (hu2 : MemLp u 2 ν) (hu'2 : MemLp u' 2 ν) (hac : ν ≪ ν') (hkl : klDiv ν ν' ≠ ⊤) :
    klDiv (gaussianConditional lam β ν u) (gaussianConditional lam β ν' u') ≠ ⊤ ∧
      (klDiv (gaussianConditional lam β ν u) (gaussianConditional lam β ν' u')).toReal =
        (klDiv ν ν').toReal + lam / β / 2 * ∫ z, (u z - u' z) ^ 2 ∂ν := by
  set ρ := gaussianConditional lam β ν u with hρ_def
  set ρ' := gaussianConditional lam β ν' u' with hρ'_def
  haveI : IsProbabilityMeasure ρ := isProbabilityMeasure_gaussianConditional ν hu
  haveI : IsProbabilityMeasure ρ' := isProbabilityMeasure_gaussianConditional ν' hu'
  set G : ℝ × Z → ℝ≥0∞ := fun θ => ν.rnDeriv ν' θ.2 * ENNReal.ofReal (Real.exp
    (lam / β * (θ.1 * (u θ.2 - u' θ.2) - (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2))) with hG
  have hGm : Measurable G := by
    refine ((Measure.measurable_rnDeriv ν ν').comp measurable_snd).mul ?_
    fun_prop
  have hρ : ρ = ρ'.withDensity G := gaussianConditional_eq_withDensity hlam hβ hu hu' hac
  have hac' : ρ ≪ ρ' := hρ ▸ withDensity_absolutelyContinuous ρ' G
  have hmap : ρ.map Prod.snd = ν := hiddenMarginal_gaussianConditional ν hu
  /-- Step 1: the log-likelihood ratio, `ρ`-a.e. (where `dν/dν' ∈ (0, ∞)`). -/
  have hrn : ρ.rnDeriv ρ' =ᵐ[ρ'] G := hρ ▸ Measure.rnDeriv_withDensity ρ' hGm
  have hpos : ∀ᵐ θ ∂ρ, 0 < ν.rnDeriv ν' θ.2 ∧ ν.rnDeriv ν' θ.2 ≠ ⊤ := by
    have h1 : ∀ᵐ z ∂ν, 0 < ν.rnDeriv ν' z ∧ ν.rnDeriv ν' z ≠ ⊤ :=
      (Measure.rnDeriv_pos hac).and (hac.ae_le (Measure.rnDeriv_ne_top ν ν'))
    have h2 : ∀ᵐ z ∂(ρ.map Prod.snd), 0 < ν.rnDeriv ν' z ∧ ν.rnDeriv ν' z ≠ ⊤ := by
      rw [hmap]; exact h1
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  have hllr : llr ρ ρ' =ᵐ[ρ] fun θ => llr ν ν' θ.2 +
      lam / β * (θ.1 * (u θ.2 - u' θ.2) - (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2) := by
    filter_upwards [hac'.ae_le hrn, hpos] with θ hθ hθ'
    simp only [llr, hθ, hG, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [Real.log_mul (ENNReal.toReal_pos hθ'.1.ne' hθ'.2).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  /-- Step 2: integrability of the log-likelihood ratio. -/
  have hνint : Integrable (llr ν ν') ν := (klDiv_ne_top_iff.mp hkl).2
  have hmapint : ∀ {h : Z → ℝ}, Measurable h → Integrable h ν →
      Integrable (fun θ : ℝ × Z => h θ.2) ρ := fun {h} hh hint => by
    rw [← hmap] at hint
    exact (integrable_map_measure hh.aestronglyMeasurable measurable_snd.aemeasurable).mp hint
  have hllrρ := hmapint (measurable_llr ν ν') hνint
  have hu2ρ := hmapint (hu.pow_const 2) hu2.integrable_sq
  have hu'2ρ := hmapint (hu'.pow_const 2) hu'2.integrable_sq
  have hw2ρ : Integrable (fun θ : ℝ × Z => (u θ.2 - u' θ.2) ^ 2) ρ :=
    hmapint ((hu.sub hu').pow_const 2) (hu2.sub hu'2).integrable_sq
  have hsq : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ :=
    integrable_fst_sq_gaussianConditional ν hlam hβ hu hu2
  have hmul : Integrable (fun θ : ℝ × Z => θ.1 * (u θ.2 - u' θ.2)) ρ := by
    refine ((hsq.add hw2ρ).const_mul (1 / 2)).mono'
      (measurable_fst.mul ((hu.sub hu').comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_nonneg (|θ.1| - |u θ.2 - u' θ.2|), sq_abs θ.1, sq_abs (u θ.2 - u' θ.2)]
  have hsub2 : Integrable (fun θ : ℝ × Z => (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2) ρ :=
    (hu2ρ.sub hu'2ρ).div_const 2
  have hint2 : Integrable (fun θ : ℝ × Z =>
      lam / β * (θ.1 * (u θ.2 - u' θ.2) - (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2)) ρ :=
    (hmul.sub hsub2).const_mul _
  have hint : Integrable (fun θ : ℝ × Z => llr ν ν' θ.2 +
      lam / β * (θ.1 * (u θ.2 - u' θ.2) - (u θ.2 ^ 2 - u' θ.2 ^ 2) / 2)) ρ :=
    hllrρ.add hint2
  have hkl' : klDiv ρ ρ' ≠ ⊤ :=
    klDiv_ne_top_iff.mpr ⟨hac', (integrable_congr hllr).mpr hint⟩
  refine ⟨hkl', ?_⟩
  /-- Step 3: integrate, using Fubini through the disintegration for the term `a (u − u')`. -/
  rw [toReal_klDiv_of_measure_eq hac' (by simp), integral_congr_ae hllr,
    integral_add hllrρ hint2, integral_const_mul, integral_sub hmul hsub2, integral_div,
    integral_sub hu2ρ hu'2ρ]
  have hmapint' : ∀ {h : Z → ℝ}, Measurable h →
      ∫ θ, h θ.2 ∂ρ = ∫ z, h z ∂ν := fun {h} hh => by
    rw [← hmap, integral_map measurable_snd.aemeasurable hh.aestronglyMeasurable]
  have h1 : ∫ θ, llr ν ν' θ.2 ∂ρ = (klDiv ν ν').toReal := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), hmapint' (measurable_llr ν ν')]
  have h4 : ∫ θ, θ.1 * (u θ.2 - u' θ.2) ∂ρ = ∫ z, u z * (u z - u' z) ∂ν := by
    rw [integral_gaussianConditional ν hlam.ne' hu hmul]
    congr 1; funext z
    simp only
    rw [integral_mul_const, integral_id_gaussianReal]
  rw [h1, h4, hmapint' (hu.pow_const 2), hmapint' (hu'.pow_const 2)]
  have hmulν : Integrable (fun z => u z * (u z - u' z)) ν := hu2.integrable_mul (hu2.sub hu'2)
  have hd : Integrable (fun z => u z ^ 2 - u' z ^ 2) ν :=
    hu2.integrable_sq.sub hu'2.integrable_sq
  have h5 : ∫ z, (u z - u' z) ^ 2 ∂ν =
      ∫ z, (2 * (u z * (u z - u' z)) - (u z ^ 2 - u' z ^ 2)) ∂ν := by
    congr 1; funext z; ring
  rw [h5, integral_sub (hmulν.const_mul 2) hd, integral_const_mul,
    integral_sub hu2.integrable_sq hu'2.integrable_sq]
  ring

/-- **`lem:kl-gaussian-conditional` (2).** For `ν ≪ ν₀` with `KL(ν‖ν₀) < ∞` and `u ∈ L²(ν)`,
`ρ_{ν,u} ∈ 𝒟` and `KL(ρ_{ν,u}‖μ_U) = KL(ν‖ν₀) + (κ/2)‖u‖²_{L²(ν)}`. -/
@[blueprint "lem:kl-gaussian-conditional-reference"
  (statement := /-- If $\nu\in\calP(Z)$, $u\in L^2(\nu)$ measurable, $\nu\ll\nu_0$ and
    $\KL(\nu\|\nu_0)<\infty$, then $\rho_{\nu,u}\in\calD$ and
    \[
      \KL(\rho_{\nu,u}\|\mu_U)=\KL(\nu\|\nu_0)+\frac\lambda{2\beta}\|u\|^2_{L^2(\nu)}
      =\KL(\nu\|\nu_0)+\frac\kappa2\|u\|^2_{L^2(\nu)} .
    \]
    (Lemma~\ref{lem:kl-gaussian-conditional-pair} with $\nu'=\nu_0$ and $u'=0$, since
    $\mu_U=\rho_{\nu_0,0}$.) -/)]
theorem klDiv_gaussianConditional_gibbsRef {ν : Measure Z} [IsProbabilityMeasure ν]
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {u : Z → ℝ} (hu : Measurable u)
    (hu2 : MemLp u 2 ν) (hac : ν ≪ ν₀) (hkl : klDiv ν ν₀ ≠ ⊤) :
    klDiv (gaussianConditional lam β ν u) (gibbsRef lam β ν₀) ≠ ⊤ ∧
      (klDiv (gaussianConditional lam β ν u) (gibbsRef lam β ν₀)).toReal =
        (klDiv ν ν₀).toReal + lam / β / 2 * ∫ z, u z ^ 2 ∂ν := by
  rw [gibbsRef_eq_gaussianConditional_zero ν₀ hlam]
  have h := klDiv_gaussianConditional_pair hlam hβ hu measurable_const hu2
    (memLp_const (0 : ℝ)) hac hkl
  simpa using h

omit hlam hβ in
/-- Finiteness of the relative entropies between two probability measures with a bounded
density `e^{−c} ≤ dν/dν₀ ≤ e^{c}`: `KL(ν‖ν₀) < ∞` and `KL(ν₀‖ν) < ∞`. -/
@[blueprint "lem:klDiv-ne-top-of-bounded-density"
  (statement := /-- Let $\nu_0,\nu\in\calP(Z)$ with $\nu=w\,\nu_0$ for a measurable $w$ with
    $e^{-c}\le w\le e^{c}$. Then $\KL(\nu\|\nu_0)<\infty$ and $\KL(\nu_0\|\nu)<\infty$, since
    $\log\frac{\dd\nu}{\dd\nu_0}=\log w$ and $\log\frac{\dd\nu_0}{\dd\nu}=-\log w$ are bounded
    by $|c|$. -/)]
theorem klDiv_ne_top_of_withDensity_bounded {ν₀ ν : Measure Z} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν] {w : Z → ℝ} (hw : Measurable w) {c : ℝ}
    (hlo : ∀ z, Real.exp (-c) ≤ w z) (hhi : ∀ z, w z ≤ Real.exp c)
    (hν : ν = ν₀.withDensity fun z => ENNReal.ofReal (w z)) :
    klDiv ν ν₀ ≠ ⊤ ∧ klDiv ν₀ ν ≠ ⊤ := by
  have hwpos : ∀ z, 0 < w z := fun z => (Real.exp_pos _).trans_le (hlo z)
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hw.ennreal_ofReal
  have hac : ν ≪ ν₀ := hν ▸ withDensity_absolutelyContinuous _ _
  have hac' : ν₀ ≪ ν := by
    rw [hν]
    exact withDensity_absolutelyContinuous' hwm.aemeasurable
      (ae_of_all _ fun z => by simp [hwpos z])
  /-- `log w` is bounded by `|c|`, hence integrable for every probability measure. -/
  have hbound : ∀ z, |Real.log (w z)| ≤ |c| := by
    intro z
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) (hlo z)
      rw [Real.log_exp] at this
      linarith [le_abs_self c]
    · have := Real.log_le_log (hwpos z) (hhi z)
      rw [Real.log_exp] at this
      linarith [le_abs_self c]
  have hint : ∀ (μ : Measure Z) [IsProbabilityMeasure μ],
      Integrable (fun z => Real.log (w z)) μ := fun μ _ =>
    Integrable.of_bound hw.log.aestronglyMeasurable |c|
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbound z)
  /-- `llr ν ν₀ = log w` and `llr ν₀ ν = −log w`. -/
  have hrn : ν.rnDeriv ν₀ =ᵐ[ν₀] fun z => ENNReal.ofReal (w z) :=
    hν ▸ Measure.rnDeriv_withDensity ν₀ hwm
  have hllr : llr ν ν₀ =ᵐ[ν₀] fun z => Real.log (w z) := by
    filter_upwards [hrn] with z hz
    simp [llr, hz, ENNReal.toReal_ofReal (hwpos z).le]
  have hllr' : llr ν₀ ν =ᵐ[ν₀] fun z => -Real.log (w z) := by
    filter_upwards [Measure.inv_rnDeriv hac', hrn] with z hz hz'
    simp only [Pi.inv_apply] at hz
    have h3 : ν₀.rnDeriv ν z = (ENNReal.ofReal (w z))⁻¹ := by rw [← hz', ← hz, inv_inv]
    change Real.log (ν₀.rnDeriv ν z).toReal = -Real.log (w z)
    rw [h3, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hwpos z).le, Real.log_inv]
  exact ⟨klDiv_ne_top_iff.mpr ⟨hac, (integrable_congr (hac.ae_le hllr)).mpr (hint ν)⟩,
    klDiv_ne_top_iff.mpr ⟨hac', (integrable_congr hllr').mpr (hint ν₀).neg⟩⟩

end KL

/-! ### Theorem `thm:m4-energy`: the energy comparison -/

section Theorem

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- The function underlying `meanAmpLp` is `ν`-a.e. `−s_ρ/λ`. -/
theorem coeFn_meanAmpLp (lam : ℝ) (ν : Measure Z) [IsFiniteMeasure ν] (ρ : Measure (ℝ × Z)) :
    (meanAmpLp Φ P f lam ν ρ : Z → ℝ) =ᵐ[ν]
      fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
  MemLp.coeFn_toLp _

/-- `meanAmpLp = −λ⁻¹ S_ν* r_ρ` in `L²(ν)`. -/
theorem meanAmpLp_eq_smul_synthesisAdjoint (lam : ℝ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (ρ : Measure (ℝ × Z)) :
    meanAmpLp Φ P f lam ν ρ = -(1 / lam) • synthesisAdjoint Φ P ν (residualLp Φ P f ρ) :=
  toLp_neg_analysis_div Φ P ν _

/-- `‖meanAmpLp‖²_{L²(ν)} = ∫ (s_ρ/λ)² dν`. -/
theorem norm_sq_meanAmpLp (lam : ℝ) (ν : Measure Z) [IsFiniteMeasure ν] (ρ : Measure (ℝ × Z)) :
    ‖meanAmpLp Φ P f lam ν ρ‖ ^ 2 =
      ∫ z, (analysis Φ P (residualLp Φ P f ρ) z / lam) ^ 2 ∂ν := by
  rw [norm_sq_eq_integral_sq]
  refine integral_congr_ae ((coeFn_meanAmpLp Φ P f lam ν ρ).mono fun z hz => ?_)
  simp only [hz, neg_div, neg_sq]

/-- `‖u − meanAmpLp‖²_{L²(ν)} = ∫ (u − (−s_ρ/λ))² dν` for `u ∈ L²(ν)`. -/
theorem norm_sq_sub_meanAmpLp (lam : ℝ) (ν : Measure Z) [IsFiniteMeasure ν]
    (ρ : Measure (ℝ × Z)) (u : Lp ℝ 2 ν) :
    ‖u - meanAmpLp Φ P f lam ν ρ‖ ^ 2 =
      ∫ z, ((u : Z → ℝ) z - -analysis Φ P (residualLp Φ P f ρ) z / lam) ^ 2 ∂ν := by
  rw [norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u (meanAmpLp Φ P f lam ν ρ), coeFn_meanAmpLp Φ P f lam ν ρ]
    with z h1 h2
  rw [h1, Pi.sub_apply, h2]

/-! #### The competitor `ρ̃_u = ρ_{ν₀,u}` -/

variable (hlam : 0 < lam) (hβ : 0 < β)
include hlam hβ

/-- **The competitor.** For `u₀ ∈ L²(ν₀)` with `S_{ν₀} u₀ = f`, the competitor
`ρ̃ = ρ_{ν₀,u₀}` lies in `𝒟`, has realization `f`, zero risk, `KL(ρ̃‖μ_U) = (κ/2)‖u₀‖²` and
free energy `(λ/2)‖u₀‖²`. -/
@[blueprint "lem:competitor-free-energy"
  (statement := /-- Let $u_0\in L^2(\nu_0)$ be a representer of $f$ and
    $\tilde\rho:=\tilde\rho_{u_0}=\rho_{\nu_0,u_0}$. Then $\tilde\rho\in\calD$,
    $F_{\tilde\rho}=S_{\nu_0}u_0=f$, $L(\tilde\rho)=0$,
    $\KL(\tilde\rho\|\mu_U)=\frac\lambda{2\beta}\|u_0\|^2_{L^2(\nu_0)}$ and
    $\calF(\tilde\rho)=\frac\lambda2\|u_0\|^2_{L^2(\nu_0)}$
    (Lemma~\ref{lem:kl-gaussian-conditional-reference} with $\nu=\nu_0$). -/)]
theorem competitor_freeEnergy {u₀ : Lp ℝ 2 ν₀} (hu₀ : synthesis Φ P ν₀ u₀ = f) :
    klDiv (gaussianConditional lam β ν₀ (u₀ : Z → ℝ)) (gibbsRef lam β ν₀) ≠ ⊤ ∧
      realizationLp Φ P (gaussianConditional lam β ν₀ (u₀ : Z → ℝ)) = f ∧
      populationRisk Φ P f (gaussianConditional lam β ν₀ (u₀ : Z → ℝ)) = 0 ∧
      (klDiv (gaussianConditional lam β ν₀ (u₀ : Z → ℝ)) (gibbsRef lam β ν₀)).toReal =
        lam / β / 2 * ‖u₀‖ ^ 2 ∧
      freeEnergy Φ P f lam β ν₀ (gaussianConditional lam β ν₀ (u₀ : Z → ℝ)) =
        lam / 2 * ‖u₀‖ ^ 2 := by
  have hu : Measurable (u₀ : Z → ℝ) := (Lp.stronglyMeasurable u₀).measurable
  set ρ' := gaussianConditional lam β ν₀ (u₀ : Z → ℝ) with hρ'
  haveI : IsProbabilityMeasure ρ' := isProbabilityMeasure_gaussianConditional ν₀ hu
  /-- Step 1: `KL(ρ̃‖μ_U) = (κ/2)‖u₀‖²`. -/
  obtain ⟨hkl, hklval⟩ := klDiv_gaussianConditional_gibbsRef hlam hβ ν₀ hu (Lp.memLp u₀)
    Measure.AbsolutelyContinuous.rfl (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
  rw [klDiv_self, ENNReal.toReal_zero, zero_add, ← norm_sq_eq_integral_sq] at hklval
  /-- Step 2: `F_ρ̃ = S_{ν₀} u₀ = f`, so `L(ρ̃) = 0`. -/
  have hfst := integrable_fst_gaussianConditional ν₀ hlam hβ hu (Lp.memLp u₀)
  have hF : realizationLp Φ P ρ' = f := by
    rw [← hu₀]
    refine Lp.ext ?_
    filter_upwards [coeFn_realizationLp Φ P ρ' hfst, coeFn_synthesis Φ P ν₀ u₀] with x h1 h2
    rw [h1, h2, realization_gaussianConditional ν₀ hlam hβ Φ hu (Lp.memLp u₀)]
  have hL : populationRisk Φ P f ρ' = 0 := by
    rw [populationRisk_eq Φ P f ρ' hfst]
    unfold residualLp
    rw [hF, sub_self, norm_zero]
    ring
  refine ⟨hkl, hF, hL, hklval, ?_⟩
  unfold freeEnergy
  rw [hL, hklval]
  field_simp
  ring

/-! #### The minimizer -/

variable (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hρ hmin

/-- The `L²(ν*)` class of `m*` is `meanAmpLp` for `ν = ν*`. -/
theorem toLp_condMeanAmp_eq_meanAmpLp :
    (memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).toLp (condMeanAmp ρ) =
      meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ :=
  MemLp.toLp_congr _ _ (condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin)

/-- **`thm:m1` (a) in the notation of `lem:kl-gaussian-conditional`.** `ρ* = ρ_{ν*,m*}` with
`m* = −s*/λ`. -/
@[blueprint "lem:minimizer-eq-gaussian-conditional"
  (statement := /-- $\rho^*=\rho_{\nu^*,m^*}$ with $m^*=-s^*/\lambda$ and variance
    $\beta/\lambda$ (Theorem~\ref{thm:m1-decomposition}). -/)]
theorem eq_gaussianConditional_of_isMinimizer :
    ρ = gaussianConditional lam β (hiddenMarginal ρ)
      fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam := by
  have h := (map_swap_eq_compProd_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2
  unfold gaussianConditional
  rw [ampKernel_neg_mul_neg_div hlam.ne']
  exact h

/-- `KL(ν*‖ν₀) < ∞` and `KL(ν₀‖ν*) < ∞`, from the two-sided density bound of `thm:m1` (d). -/
@[blueprint "lem:klDiv-hidden-marginal-ne-top"
  (statement := /-- $\KL(\nu^*\|\nu_0)<\infty$ and $\KL(\nu_0\|\nu^*)<\infty$: by
    \eqref{eq:m1-density-ratio}, $\log\frac{\dd\nu^*}{\dd\nu_0}$ is bounded. -/)]
theorem klDiv_hiddenMarginal_ne_top_of_isMinimizer :
    klDiv (hiddenMarginal ρ) ν₀ ≠ ⊤ ∧ klDiv ν₀ (hiddenMarginal ρ) ≠ ⊤ := by
  obtain ⟨w, hw, hwb, hν⟩ := density_ratio_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  exact klDiv_ne_top_of_withDensity_bounded hw (fun z => (hwb z).1) (fun z => (hwb z).2) hν

/-- **`thm:m4-energy` (b), the chain rule.**
`KL(ρ*‖μ_U) = KL(ν*‖ν₀) + (κ/2)‖m*‖²_{L²(ν*)}`. -/
@[blueprint "thm:m4-energy-chain"
  (statement := /-- \emph{Chain rule.}
    \[
      \KL(\rho^*\|\mu_U)=\KL(\nu^*\|\nu_0)+\frac{\lambda}{2\beta}\|m^*\|^2_{L^2(\nu^*)},
    \]
    and consequently, under (R),
    \[
      \|m^*\|^2_{L^2(\nu^*)}+\frac{2\beta}\lambda\KL(\nu^*\|\nu_0)+\frac2\lambda L(\rho^*)
      \le\|u_0^\dagger\|^2_{L^2(\nu_0)} .
    \]
    (By Theorem~\ref{thm:m1-decomposition}, $\rho^*=\rho_{\nu^*,m^*}$; $\nu^*\ll\nu_0$ with
    $\KL(\nu^*\|\nu_0)<\infty$ and $m^*\in L^2(\nu^*)$, so
    Lemma~\ref{lem:kl-gaussian-conditional-reference} applies; then substitute into
    Theorem~\ref{thm:m4-energy-comparison}.) -/)]
theorem klDiv_eq_of_isMinimizer :
    (klDiv ρ (gibbsRef lam β ν₀)).toReal =
      (klDiv (hiddenMarginal ρ) ν₀).toReal +
        lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by
  have hm : Measurable fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
    (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable).neg.div_const lam
  have h := klDiv_gaussianConditional_gibbsRef hlam hβ ν₀ hm
    (memLp_neg_analysis_div Φ P (hiddenMarginal ρ) _)
    (hiddenMarginal_equiv_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
    (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  rw [← eq_gaussianConditional_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] at h
  rw [h.2, norm_sq_meanAmpLp]
  simp only [neg_div, neg_sq]

omit [IsProbabilityMeasure ρ] hρ in
/-- **`thm:m4-energy` (a), the energy comparison.** For every representer `u₀` of `f`,
`L(ρ*) + β KL(ρ*‖μ_U) ≤ (λ/2)‖u₀‖²_{L²(ν₀)}`, hence with `u₀ = u₀†`. -/
@[blueprint "thm:m4-energy-comparison"
  (statement := /-- \emph{Energy comparison.} Assume (A1), (A3), (A4), (A5), $f\in L^2(P_X)$ and
    (R). Let $u_0$ be any representer of $f$ and $u_0^\dagger$ the minimum-norm representer.
    Then
    \[
      L(\rho^*)+\beta\,\KL(\rho^*\|\mu_U)\le\frac\lambda2\|u_0\|^2_{L^2(\nu_0)},
      \qquad\text{hence}\qquad
      L(\rho^*)+\beta\,\KL(\rho^*\|\mu_U)\le\frac\lambda2\|u_0^\dagger\|^2_{L^2(\nu_0)} .
    \]
    (Minimality of $\rho^*$ against the competitor $\tilde\rho_{u_0}$,
    Lemma~\ref{lem:competitor-free-energy}.) -/)]
theorem energy_comparison_of_isMinimizer (hf : Representable Φ P ν₀ f) :
    (∀ u₀ : Lp ℝ 2 ν₀, synthesis Φ P ν₀ u₀ = f →
      populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
        lam / 2 * ‖u₀‖ ^ 2) ∧
    populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
      lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have key : ∀ u₀ : Lp ℝ 2 ν₀, synthesis Φ P ν₀ u₀ = f →
      populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
        lam / 2 * ‖u₀‖ ^ 2 := by
    intro u₀ hu₀
    obtain ⟨hkl, -, -, -, hF⟩ := competitor_freeEnergy Φ P f ν₀ hlam hβ hu₀
    have hu : Measurable (u₀ : Z → ℝ) := (Lp.stronglyMeasurable u₀).measurable
    haveI := isProbabilityMeasure_gaussianConditional ν₀ (lam := lam) (β := β) hu
    have hle := hmin _ ⟨inferInstance, hkl⟩
    rw [hF] at hle
    exact hle
  exact ⟨key, key _ (synthesis_canonicalRidgelet Φ P ν₀ hf)⟩

/-- **`thm:m4-energy` (a), the consequences.** `‖r*‖² ≤ λ‖u₀†‖²`,
`KL(ρ*‖μ_U) ≤ (κ/2)‖u₀†‖²` and `KL(ν*‖ν₀) ≤ (κ/2)‖u₀†‖²`. -/
@[blueprint "thm:m4-energy-consequences"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:m4-energy-comparison},
    \[
      \|r^*\|^2_{L^2(P_X)}=2L(\rho^*)\le\lambda\|u_0^\dagger\|^2,\qquad
      \KL(\rho^*\|\mu_U)\le\frac\kappa2\|u_0^\dagger\|^2,\qquad
      \KL(\nu^*\|\nu_0)\le\frac\kappa2\|u_0^\dagger\|^2 .
    \]
    (The first two from $L(\rho^*)=\frac12\|r^*\|^2$, $\KL\ge0$ and $L\ge0$; the third from the
    chain rule of Theorem~\ref{thm:m4-energy-chain} and $\|m^*\|^2\ge0$.) -/)]
theorem energy_consequences_of_isMinimizer (hf : Representable Φ P ν₀ f) :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤ lam * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 ∧
      (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤ lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal ≤
        lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have h := (energy_comparison_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin hf).2
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hK : 0 ≤ (klDiv ρ (gibbsRef lam β ν₀)).toReal := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ populationRisk Φ P f ρ := by rw [hL]; positivity
  have hchain := klDiv_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hM : 0 ≤ lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have h2 : β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
        lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
      linarith
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · have h2 : β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
        lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
      linarith
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

/-- **`thm:m4-energy` (b), the energy bound.**
`‖m*‖²_{L²(ν*)} + (2β/λ) KL(ν*‖ν₀) + (2/λ) L(ρ*) ≤ ‖u₀†‖²`. -/
theorem energy_chain_of_isMinimizer (hf : Representable Φ P ν₀ f) :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
      2 * β / lam * (klDiv (hiddenMarginal ρ) ν₀).toReal +
      2 / lam * populationRisk Φ P f ρ ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have h := (energy_comparison_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin hf).2
  rw [klDiv_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] at h
  have h' : 2 / lam * (populationRisk Φ P f ρ + β * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
      lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2)) ≤
      2 / lam * (lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) := by gcongr
  have e1 : 2 / lam * (populationRisk Φ P f ρ + β * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
      lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2)) =
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
        2 * β / lam * (klDiv (hiddenMarginal ρ) ν₀).toReal +
        2 / lam * populationRisk Φ P f ρ := by
    field_simp
    ring
  have e2 : 2 / lam * (lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) =
      ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
    field_simp
  rw [e1, e2] at h'
  exact h'

/-- **`thm:m4-energy` (c), the Pythagorean identity.** For every representer `u₀` of `f`,
`‖u₀‖² = (4/λ) L(ρ*) + ‖m*‖²_{L²(ν*)} + ‖u₀ − m*‖²_{L²(ν₀)} + (2/κ)[KL(ν*‖ν₀) + KL(ν₀‖ν*)]`. -/
@[blueprint "thm:m4-energy-pythagoras"
  (statement := /-- \emph{Pythagorean identity.} For every representer $u_0$,
    \[
      \|u_0\|^2_{L^2(\nu_0)}
      =\frac4\lambda L(\rho^*)+\|m^*\|^2_{L^2(\nu^*)}+\|u_0-m^*\|^2_{L^2(\nu_0)}
      +\frac2\kappa\Bigl[\KL(\nu^*\|\nu_0)+\KL(\nu_0\|\nu^*)\Bigr].
    \]
    (Apply the strong-convexity identity of Lemma~\ref{lem:minimizer-strong-convexity} to the
    competitor $\tilde\rho=\tilde\rho_{u_0}$: $\calF(\tilde\rho)-\calF(\rho^*)
    =L(\rho^*)+\beta\KL(\tilde\rho\|\rho^*)$, so
    $\frac\lambda2\|u_0\|^2=2L(\rho^*)+\beta\KL(\rho^*\|\mu_U)+\beta\KL(\tilde\rho\|\rho^*)$;
    then Theorem~\ref{thm:m4-energy-chain} and Lemma~\ref{lem:kl-gaussian-conditional-pair}
    with $\nu=\nu_0$, $u=u_0$, $\nu'=\nu^*$, $u'=m^*$ give
    $\KL(\tilde\rho\|\rho^*)=\KL(\nu_0\|\nu^*)+\frac\kappa2\|u_0-m^*\|^2_{L^2(\nu_0)}$;
    multiply by $2/\lambda$.) -/)]
theorem pythagoras_of_isMinimizer {u₀ : Lp ℝ 2 ν₀} (hu₀ : synthesis Φ P ν₀ u₀ = f) :
    ‖u₀‖ ^ 2 = 4 / lam * populationRisk Φ P f ρ +
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 + ‖u₀ - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 +
      2 / (lam / β) * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal ρ)).toReal) := by
  have hu : Measurable (u₀ : Z → ℝ) := (Lp.stronglyMeasurable u₀).measurable
  have hm : Measurable fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
    (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable).neg.div_const lam
  set ρ' := gaussianConditional lam β ν₀ (u₀ : Z → ℝ) with hρ'
  haveI : IsProbabilityMeasure ρ' := isProbabilityMeasure_gaussianConditional ν₀ hu
  obtain ⟨hkl, hF, -, -, hFE⟩ := competitor_freeEnergy Φ P f ν₀ hlam hβ hu₀
  /-- Step 1: the strong-convexity identity at the competitor. -/
  obtain ⟨-, hid, -⟩ := freeEnergy_sub_eq Φ P f ν₀ hlam hβ ρ hρ hmin ρ' hkl
  rw [hFE, hF] at hid
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hres : ‖f - realizationLp Φ P ρ‖ = ‖residualLp Φ P f ρ‖ := by
    unfold residualLp; rw [norm_sub_rev]
  rw [hres, ← hL] at hid
  /-- Step 2: `KL(ρ*‖μ_U)` by the chain rule and `KL(ρ̃‖ρ*)` by the pair formula. -/
  have hchain := klDiv_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hpair := klDiv_gaussianConditional_pair hlam hβ hu hm (Lp.memLp u₀)
    (memLp_neg_analysis_div Φ P ν₀ _)
    (hiddenMarginal_equiv_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2
    (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2
  rw [← eq_gaussianConditional_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] at hpair
  rw [← norm_sq_sub_meanAmpLp] at hpair
  unfold freeEnergy at hid
  rw [hchain, hpair.2] at hid
  /-- Step 3: rearrange and multiply by `2/λ`. -/
  have e1 : β * (lam / β / 2) = lam / 2 := by field_simp
  have e2 : 2 / (lam / β) = 2 * β / lam := by field_simp
  have key : ‖u₀‖ ^ 2 = 2 / lam * (lam / 2 * ‖u₀‖ ^ 2) := by field_simp
  have hid' : lam / 2 * ‖u₀‖ ^ 2 = 2 * populationRisk Φ P f ρ +
      β * (klDiv (hiddenMarginal ρ) ν₀).toReal +
      lam / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
      β * (klDiv ν₀ (hiddenMarginal ρ)).toReal +
      lam / 2 * ‖u₀ - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, e1] at hid
    linarith
  rw [e2, key, hid']
  field_simp
  ring

/-- **`thm:m4-energy` (c), the consequences.** `L(ρ*) ≤ (λ/4)‖u₀†‖²`,
`‖u₀† − m*‖_{L²(ν₀)} ≤ ‖u₀†‖` and `KL(ν*‖ν₀) + KL(ν₀‖ν*) ≤ (κ/2)‖u₀†‖²`. -/
@[blueprint "thm:m4-energy-pythagoras-consequences"
  (statement := /-- Since every term on the right-hand side of the Pythagorean identity is
    nonnegative, with $u_0=u_0^\dagger$,
    \[
      L(\rho^*)\le\frac\lambda4\|u_0^\dagger\|^2,\qquad
      \|u_0^\dagger-m^*\|_{L^2(\nu_0)}\le\|u_0^\dagger\|,\qquad
      \KL(\nu^*\|\nu_0)+\KL(\nu_0\|\nu^*)\le\frac\kappa2\|u_0^\dagger\|^2 .
    \] -/)]
theorem pythagoras_consequences_of_isMinimizer (hf : Representable Φ P ν₀ f) :
    populationRisk Φ P f ρ ≤ lam / 4 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 ∧
      ‖canonicalRidgelet Φ P ν₀ f - meanAmpLp Φ P f lam ν₀ ρ‖ ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal ≤
        lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have h := pythagoras_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
    (synthesis_canonicalRidgelet Φ P ν₀ hf)
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hL0 : 0 ≤ populationRisk Φ P f ρ := by rw [hL]; positivity
  have hM : 0 ≤ ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := sq_nonneg _
  have hD : 0 ≤ ‖canonicalRidgelet Φ P ν₀ f - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 := sq_nonneg _
  have hK : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hκ : 0 < 2 / (lam / β) := by positivity
  have h4 : 0 < 4 / lam := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have : 4 / lam * populationRisk Φ P f ρ ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
      nlinarith [mul_nonneg hκ.le hK]
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam] at this
    linarith
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    nlinarith [mul_nonneg hκ.le hK, mul_nonneg h4.le hL0]
  · have : 2 / (lam / β) * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal ρ)).toReal) ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
      nlinarith [mul_nonneg h4.le hL0]
    have e : 2 / (lam / β) = 2 * β / lam := by field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hlam] at this
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

/-- **`thm:m4-energy` (d), the normalizing constant.** `dν*/dν₀ = e^{κ m*²/2}/Z̃`,
`KL(ν*‖ν₀) = (κ/2)‖m*‖²_{L²(ν*)} − log Z̃` and `1 ≤ Z̃ ≤ exp((κ/2)‖u₀†‖²)`, where
`Z̃ = ∫ e^{κ m*²/2} dν₀ = Z*/Z₀`. -/
@[blueprint "thm:m4-energy-normalizing"
  (statement := /-- \emph{Normalizing constant.} With $Z_*$, $Z_0$ as in
    Theorem~\ref{thm:m1-hidden-marginal} and $\tilde Z:=Z_*/Z_0=\int e^{\kappa m^{*2}/2}\dd\nu_0$,
    \[
      \frac{\dd\nu^*}{\dd\nu_0}=\frac{Z_0}{Z_*}\exp\Bigl(\frac\kappa2m^{*2}\Bigr),\qquad
      \KL(\nu^*\|\nu_0)=\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}-\log\frac{Z_*}{Z_0},\qquad
      1\le\frac{Z_*}{Z_0}\le\exp\Bigl(\frac\kappa2\|u_0^\dagger\|^2\Bigr).
    \]
    (By Theorem~\ref{thm:m1-hidden-marginal} and $s^*=-\lambda m^*$,
    $\frac{\dd\nu^*}{\dd\nu_0}=\frac{Z_0}{Z_*}\exp(\frac{s^{*2}}{2\lambda\beta})
    =\frac{Z_0}{Z_*}\exp(\frac{\lambda m^{*2}}{2\beta})$; integrating the logarithm against
    $\nu^*$ gives the formula for $\KL(\nu^*\|\nu_0)$; $\tilde Z\ge1$ since the integrand is
    $\ge1$; and $\KL\ge0$ with Theorem~\ref{thm:m4-energy-chain} give
    $\log\tilde Z\le\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}\le\frac\kappa2\|u_0^\dagger\|^2$.) -/)]
theorem normalizing_of_isMinimizer (hf : Representable Φ P ν₀ f) :
    hiddenMarginal ρ = ν₀.withDensity (fun z => ENNReal.ofReal
        (Real.exp (lam / β / 2 * (-analysis Φ P (residualLp Φ P f ρ) z / lam) ^ 2) /
          hiddenPartition Φ P f ν₀ lam β ρ)) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal =
        lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 -
          Real.log (hiddenPartition Φ P f ν₀ lam β ρ) ∧
      1 ≤ hiddenPartition Φ P f ν₀ lam β ρ ∧
      hiddenPartition Φ P f ν₀ lam β ρ ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) := by
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |s z| ≤ ‖f‖ := (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2.1
  set W : Z → ℝ := fun z => -(s z ^ 2) / (2 * lam * β) with hW
  have hexp : Integrable (fun z => Real.exp (-W z / 1)) ν₀ :=
    integrable_exp_hiddenGibbs ν₀ hlam hβ hs hC
  /-- The exponent identity `κ m*²/2 = s*²/(2λβ) = −W`. -/
  have hpt : ∀ z, Real.exp (lam / β / 2 * (-s z / lam) ^ 2) = Real.exp (-W z / 1) := by
    intro z
    congr 1
    simp only [hW]
    field_simp
  have hZ : hiddenPartition Φ P f ν₀ lam β ρ = ∫ z, Real.exp (-W z / 1) ∂ν₀ := by
    unfold hiddenPartition
    exact integral_congr_ae (ae_of_all _ fun z => hpt z)
  have hν := hiddenMarginal_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hac := (hiddenMarginal_equiv_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hkl := (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  /-- Step 1: the density. -/
  have h1 : hiddenMarginal ρ = ν₀.withDensity (fun z => ENNReal.ofReal
      (Real.exp (lam / β / 2 * (-s z / lam) ^ 2) / hiddenPartition Φ P f ν₀ lam β ρ)) := by
    rw [hν, gibbs_eq_withDensity hexp, hZ]
    congr 1
    funext z
    rw [hpt z]
  /-- Step 2: the relative entropy, by the Gibbs variational identity with `β = 1`. -/
  have hWint : Integrable W (hiddenMarginal ρ) :=
    Integrable.of_bound (by fun_prop) (‖f‖ ^ 2 / (2 * lam * β)) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, hW]
      simp only
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * lam * β), abs_sq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2)
  have h2 := toReal_klDiv_gibbs_of_isProbabilityMeasure (μ := ν₀) (ρ := hiddenMarginal ρ)
    (β := 1) (W := W) hac hWint hexp hkl
  rw [← hν, klDiv_self, ENNReal.toReal_zero, ← hZ] at h2
  have hmsq : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 =
      ∫ z, (s z / lam) ^ 2 ∂hiddenMarginal ρ :=
    norm_sq_meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ
  have hWκ : ∫ z, W z ∂hiddenMarginal ρ =
      -(lam / β / 2 * ∫ z, (s z / lam) ^ 2 ∂hiddenMarginal ρ) := by
    rw [← integral_const_mul, ← integral_neg]
    congr 1
    funext z
    simp only [hW]
    field_simp
  have hKL : (klDiv (hiddenMarginal ρ) ν₀).toReal =
      lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 -
        Real.log (hiddenPartition Φ P f ν₀ lam β ρ) := by
    rw [hmsq]
    linarith
  /-- Step 3: the bounds on `Z̃`. -/
  have hZ1 : 1 ≤ hiddenPartition Φ P f ν₀ lam β ρ := by
    rw [hZ]
    calc (1 : ℝ) = ∫ _z, (1 : ℝ) ∂ν₀ := by simp
      _ ≤ ∫ z, Real.exp (-W z / 1) ∂ν₀ := by
          refine integral_mono (integrable_const _) hexp fun z => ?_
          rw [← hpt z]
          exact Real.one_le_exp (by positivity)
  have hZpos : 0 < hiddenPartition Φ P f ν₀ lam β ρ := by linarith
  have hchain := energy_chain_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hK0 : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal := ENNReal.toReal_nonneg
  have hlog : Real.log (hiddenPartition Φ P f ν₀ lam β ρ) ≤
      lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
    have hm2 : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤
        ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * β / lam) hK0
      have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
      have hL0 : 0 ≤ 2 / lam * populationRisk Φ P f ρ := by rw [hL]; positivity
      linarith
    have := mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ lam / β / 2)
    linarith
  refine ⟨h1, hKL, hZ1, ?_⟩
  rw [← Real.exp_log hZpos]
  exact Real.exp_le_exp.mpr hlog

end Theorem

end LeanTends2Ridgelet
