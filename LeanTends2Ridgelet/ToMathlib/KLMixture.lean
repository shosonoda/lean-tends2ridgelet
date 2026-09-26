import Mathlib
import Architect

/-!
# The Kullback–Leibler divergence as an integral of `klFun`: mixtures and the `χ²` bound

Two consequences of the representation `KL(ρ‖μ) = ∫ klFun (dρ/dμ) dμ`
(`InformationTheory.toReal_klDiv_eq_integral_klFun`), where `klFun x = x log x + 1 − x`:

* convexity along mixtures: for probability measures `ρ, ρ'` with finite divergence from `μ` and
  `ε ∈ [0, 1]`, the mixture `ρ_ε = (1−ε) ρ + ε ρ'` has finite divergence and
  `KL(ρ_ε‖μ) ≤ (1−ε) KL(ρ‖μ) + ε KL(ρ'‖μ)` (`toReal_klDiv_mixture_le`), from the convexity of
  `klFun` and `dρ_ε/dμ = (1−ε) dρ/dμ + ε dρ'/dμ`;
* the `χ²` bound: for `ν = w ν₀` with `w > 0`, `KL(ν‖ν₀) ≤ ∫ (w − 1)² dν₀ = χ²(ν‖ν₀)`
  (`toReal_klDiv_le_integral_sq`), from `log t ≤ t − 1`.

This material belongs upstream (Mathlib, `Mathlib/InformationTheory/KullbackLeibler`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Convexity of the Kullback–Leibler divergence along mixtures -/

variable {α : Type*} {mα : MeasurableSpace α}

/-- The mixture `(1−ε) ρ + ε ρ'` of two probability measures, with coefficients in `ℝ≥0`. -/
theorem isProbabilityMeasure_mixture (ρ ρ' : Measure α) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure ((1 - ε).toNNReal • ρ + ε.toNNReal • ρ') := by
  refine ⟨?_⟩
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ]
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.coe_add, Real.toNNReal_add_toNNReal (by linarith) hε0, sub_add_cancel]
  simp

/-- **Convexity of `KL(·‖μ)` along mixtures.** For probability measures `ρ, ρ'` with finite
divergence from `μ` and `ε ∈ [0, 1]`, the mixture `ρ_ε = (1−ε) ρ + ε ρ'` has finite divergence
and `KL(ρ_ε‖μ) ≤ (1−ε) KL(ρ‖μ) + ε KL(ρ'‖μ)`.  (From the convexity of
`klFun x = x log x + 1 − x`, since `dρ_ε/dμ = (1−ε) dρ/dμ + ε dρ'/dμ`.) -/
@[blueprint "lem:klDiv-mixture"
  (statement := /-- Let $\rho,\rho',\mu$ be probability measures with $\KL(\rho\|\mu)<\infty$ and
    $\KL(\rho'\|\mu)<\infty$, and let $\eps\in[0,1]$. Then
    $\KL((1-\eps)\rho+\eps\rho'\|\mu)\le(1-\eps)\KL(\rho\|\mu)+\eps\KL(\rho'\|\mu)<\infty$.
    (Proof: $\frac{\dd\rho_\eps}{\dd\mu}=(1-\eps)\frac{\dd\rho}{\dd\mu}+\eps\frac{\dd\rho'}{\dd\mu}$
    and $\KL(\rho\|\mu)=\int\phi(\frac{\dd\rho}{\dd\mu})\dd\mu$ with
    $\phi(x)=x\log x+1-x$ convex.) -/)]
theorem toReal_klDiv_mixture_le {ρ ρ' μ : Measure α} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] [IsProbabilityMeasure μ] (hρ : klDiv ρ μ ≠ ⊤)
    (hρ' : klDiv ρ' μ ≠ ⊤) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    klDiv ((1 - ε).toNNReal • ρ + ε.toNNReal • ρ') μ ≠ ⊤ ∧
      (klDiv ((1 - ε).toNNReal • ρ + ε.toNNReal • ρ') μ).toReal ≤
        (1 - ε) * (klDiv ρ μ).toReal + ε * (klDiv ρ' μ).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hρ
  obtain ⟨hac', hint'⟩ := klDiv_ne_top_iff.mp hρ'
  set ρε : Measure α := (1 - ε).toNNReal • ρ + ε.toNNReal • ρ' with hρε
  haveI : IsProbabilityMeasure ρε := isProbabilityMeasure_mixture ρ ρ' hε0 hε1
  have hacε : ρε ≪ μ :=
    (Measure.smul_absolutelyContinuous.trans hac).add_left
      (Measure.smul_absolutelyContinuous.trans hac')
  have h1ε : ((1 - ε).toNNReal : ℝ) = 1 - ε := Real.coe_toNNReal _ (by linarith)
  have hεε : (ε.toNNReal : ℝ) = ε := Real.coe_toNNReal _ hε0
  /-- Step 1: the density of the mixture is the mixture of the densities. -/
  have hrn : (fun x => (ρε.rnDeriv μ x).toReal) =ᵐ[μ]
      fun x => (1 - ε) * (ρ.rnDeriv μ x).toReal + ε * (ρ'.rnDeriv μ x).toReal := by
    have h1 := Measure.rnDeriv_add ((1 - ε).toNNReal • ρ) (ε.toNNReal • ρ') μ
    have h2 := Measure.rnDeriv_smul_left ρ μ (1 - ε).toNNReal
    have h3 := Measure.rnDeriv_smul_left ρ' μ ε.toNNReal
    filter_upwards [h1, h2, h3, Measure.rnDeriv_ne_top ρ μ, Measure.rnDeriv_ne_top ρ' μ]
      with x hx1 hx2 hx3 hx4 hx5
    rw [hρε, hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply,
      ENNReal.toReal_add (by simp [ENNReal.smul_def, ENNReal.mul_ne_top ENNReal.coe_ne_top hx4])
        (by simp [ENNReal.smul_def, ENNReal.mul_ne_top ENNReal.coe_ne_top hx5]),
      ENNReal.toReal_smul, ENNReal.toReal_smul, NNReal.smul_def, NNReal.smul_def, h1ε, hεε,
      smul_eq_mul, smul_eq_mul]
  /-- Step 2: pointwise convexity of `klFun`. -/
  have hconv : ∀ᵐ x ∂μ, klFun (ρε.rnDeriv μ x).toReal ≤
      (1 - ε) * klFun (ρ.rnDeriv μ x).toReal + ε * klFun (ρ'.rnDeriv μ x).toReal := by
    filter_upwards [hrn] with x hx
    rw [hx]
    exact convexOn_klFun.2 (Set.mem_Ici.mpr ENNReal.toReal_nonneg)
      (Set.mem_Ici.mpr ENNReal.toReal_nonneg) (by linarith) hε0 (by ring)
  /-- Step 3: integrability of both sides. -/
  have hR : Integrable (fun x => (1 - ε) * klFun (ρ.rnDeriv μ x).toReal +
      ε * klFun (ρ'.rnDeriv μ x).toReal) μ :=
    (((integrable_klFun_rnDeriv_iff hac).mpr hint).const_mul _).add
      (((integrable_klFun_rnDeriv_iff hac').mpr hint').const_mul _)
  have hL : Integrable (fun x => klFun (ρε.rnDeriv μ x).toReal) μ := by
    refine hR.mono' (measurable_klFun.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
      |>.aestronglyMeasurable) ?_
    filter_upwards [hconv] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact hx
  refine ⟨klDiv_ne_top_iff.mpr ⟨hacε, (integrable_klFun_rnDeriv_iff hacε).mp hL⟩, ?_⟩
  /-- Step 4: integrate. -/
  rw [toReal_klDiv_eq_integral_klFun hacε, toReal_klDiv_eq_integral_klFun hac,
    toReal_klDiv_eq_integral_klFun hac', ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((integrable_klFun_rnDeriv_iff hac).mpr hint).const_mul _)
      (((integrable_klFun_rnDeriv_iff hac').mpr hint').const_mul _)]
  exact integral_mono_ae hL hR hconv

/-! ### The bound `KL ≤ χ²` -/

section ChiSq

variable {ν₀ ν : Measure α} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν] {w : α → ℝ}

/-- **`KL ≤ χ²`.** For `ν = w ν₀` with `w > 0`, `KL(ν‖ν₀) ≤ ∫ (w − 1)² dν₀` (from
`log t ≤ t − 1`: `w log w + 1 − w ≤ (w − 1)²`). -/
@[blueprint "lem:kl-le-chi-sq"
  (statement := /-- For $\nu=w\,\nu_0$ with $w>0$,
    $\KL(\nu\|\nu_0)=\int(w\log w+1-w)\dd\nu_0\le\int(w-1)^2\dd\nu_0=\chi^2(\nu\|\nu_0)$,
    since $\log w\le w-1$. -/)]
theorem toReal_klDiv_le_integral_sq (hw : Measurable w) (hwpos : ∀ z, 0 < w z)
    (hint : Integrable (fun z => (w z - 1) ^ 2) ν₀)
    (hν : ν = ν₀.withDensity fun z => ENNReal.ofReal (w z)) :
    (klDiv ν ν₀).toReal ≤ ∫ z, (w z - 1) ^ 2 ∂ν₀ := by
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hw.ennreal_ofReal
  have hac : ν ≪ ν₀ := hν ▸ withDensity_absolutelyContinuous _ _
  have hrn : ν.rnDeriv ν₀ =ᵐ[ν₀] fun z => ENNReal.ofReal (w z) :=
    hν ▸ Measure.rnDeriv_withDensity ν₀ hwm
  rw [toReal_klDiv_eq_integral_klFun hac]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => klFun_nonneg ENNReal.toReal_nonneg) hint ?_
  filter_upwards [hrn] with z hz
  simp only [hz, ENNReal.toReal_ofReal (hwpos z).le, klFun_apply]
  have hlog := Real.log_le_sub_one_of_pos (hwpos z)
  nlinarith [mul_le_mul_of_nonneg_left hlog (hwpos z).le]

end ChiSq

end InformationTheory
