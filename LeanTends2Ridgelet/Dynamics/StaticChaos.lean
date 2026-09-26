import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Particle
import LeanTends2Ridgelet.Structure.GibbsMinimizer
import LeanTends2Ridgelet.Structure.GradientFlow
import LeanTends2Ridgelet.ToMathlib.KLProduct

/-!
# Static chaos of the finite-particle Gibbs measure

The note `notes-14-static-chaos` (Sections 1–6): the `M`-particle Gibbs measure
`π_M ∝ e^{−M L(ρ_θ)/β} μ_U^{⊗M}` is close to the product `ρ*^{⊗M}` of the minimizer `ρ*` of the
free energy, in relative entropy, uniformly in `M`.  With `s* = S* r_{ρ*}`, `W*(θ) = a s*(z)`,
`Z* = ∫ e^{−W*/β} dμ_U` and `𝓕^M(μ) = M ∫ L(ρ_θ) dμ + β KL(μ‖μ_U^{⊗M})`:

* `lem:pi-gibbs`: the product of Gibbs measures is the Gibbs measure of the sum of the
  potentials, `ρ*^{⊗M} = gibbs μ_U^{⊗M} β (∑_ℓ W*(θ_ℓ))` (`pi_gibbs`);
* `lem:particle-gibbs-basic`: integrability of the particle risk, `π_M` is a probability measure
  in the domain;
* `lem:particle-gibbs-variational`, `lem:particle-gibbs-min`: the Gibbs variational principle
  `𝓕^M(μ) = β KL(μ‖π_M) − β log Z_M`, so `π_M` minimizes `𝓕^M`;
* `thm:static-chaos-identity` (Theorem 14.1): for `μ` with `KL(μ‖μ_U^{⊗M}) < ∞`,
  `𝓕^M(μ) − M ℱ(ρ*) = β KL(μ‖ρ*^{⊗M}) + (M/2) ∫ ‖F_{ρ_θ} − F_{ρ*}‖² dμ`;
* `lem:static-chaos-product-bound`: `∫ ‖F_{ρ_θ} − F_{ρ*}‖² dρ*^{⊗M} ≤ (1/M) ∫ a² dρ*`;
* `thm:static-chaos` (Theorem 14.2):
  `β KL(π_M‖ρ*^{⊗M}) + (M/2) 𝔼_{π_M}‖F_{ρ_θ} − F_{ρ*}‖² ≤ ½ ∫ a² dρ*`;
* `prop:static-chaos-test-function` (Proposition 14.4): for bounded measurable `g`,
  `𝔼_{π_M}|∫ g dΠρ_θ − ∫ g dΠρ*| ≤ C_g/√M` (Donsker–Varadhan on `Θ^M`);
* `lem:particle-gibbs-exchangeable`: `π_M` is invariant under permutations of the particles;
* `thm:static-chaos-order` (Theorem 14.5): under the ergodicity hypothesis (E),
  `limsup_{t→∞} 𝔼|∫ g dΠρ_{θ(t)} − ∫ g dΠρ*| ≤ C_g/√M`.

The coefficient-measure integrals `∫ g dΠρ_θ = (1/M) ∑_ℓ a_ℓ g(z_ℓ)` and
`∫ g dΠρ* = ∫ a g(z) dρ*` are written out explicitly.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

/-- `x² e^{|x|} ≤ 2 e^{2D}` whenever `|x| ≤ D`. -/
theorem sq_mul_exp_abs_le_of_abs_le {x D : ℝ} (h : |x| ≤ D) :
    x ^ 2 * Real.exp |x| ≤ 2 * Real.exp (2 * D) := by
  have hD : 0 ≤ D := (abs_nonneg x).trans h
  have h1 : x ^ 2 ≤ 2 * Real.exp D := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (Real.sq_le_two_mul_exp hD)
  have h2 : Real.exp |x| ≤ Real.exp D := Real.exp_le_exp.mpr h
  calc x ^ 2 * Real.exp |x| ≤ 2 * Real.exp D * Real.exp D := by gcongr
    _ = 2 * Real.exp (2 * D) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-! ## The product of Gibbs measures -/

section PiGibbs

variable {Θ : Type*} [MeasurableSpace Θ] {ι : Type*} [Fintype ι]

/-- **The product of Gibbs measures is the Gibbs measure of the sum.** For a σ-finite nonzero
reference measure `μ` and a potential `W` with `e^{−W/β} ∈ L¹(μ)`,
`(gibbs μ β W)^{⊗ι} = gibbs μ^{⊗ι} β (θ ↦ ∑ᵢ W(θᵢ))`. -/
@[blueprint "lem:pi-gibbs"
  (statement := /-- Let $\mu$ be a nonzero $\sigma$-finite measure on $\Theta$, $\beta>0$ and
    $W$ measurable with $Z_W=\int e^{-W/\beta}\dd\mu<\infty$. Then
    $\hat\mu_W^{\otimes M}=\widehat{(\mu^{\otimes M})}_{W_M}$ with
    $W_M(\theta)=\sum_{\ell}W(\theta_\ell)$, i.e.
    $\frac{\dd\hat\mu_W^{\otimes M}}{\dd\mu^{\otimes M}}(\theta)
    =\prod_\ell\frac{e^{-W(\theta_\ell)/\beta}}{Z_W}=\frac{e^{-W_M(\theta)/\beta}}{Z_W^M}$,
    and $Z_{W_M}=Z_W^M$. -/)]
theorem pi_gibbs (μ : Measure Θ) [SigmaFinite μ] [NeZero μ] (β : ℝ) {W : Θ → ℝ}
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    (Measure.pi fun _ : ι => gibbs μ β W) =
      gibbs (Measure.pi fun _ : ι => μ) β fun θ => ∑ i, W (θ i) := by
  /-- Step 1: `e^{−W_M/β} = ∏ᵢ e^{−W(θᵢ)/β}` and `Z_{W_M} = Z_W^{|ι|}`. -/
  have hprod : ∀ θ : ι → Θ,
      Real.exp (-(∑ i, W (θ i)) / β) = ∏ i, Real.exp (-W (θ i) / β) := by
    intro θ
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  have hexpM : Integrable (fun θ : ι → Θ => Real.exp (-(∑ i, W (θ i)) / β))
      (Measure.pi fun _ : ι => μ) := by
    simp_rw [hprod]
    exact Integrable.fintype_prod fun _ => hexp
  have hZ : 0 < ∫ θ, Real.exp (-W θ / β) ∂μ := integral_exp_pos hexp
  have hZM : ∫ θ, Real.exp (-(∑ i, W (θ i)) / β) ∂(Measure.pi fun _ : ι => μ) =
      (∫ θ, Real.exp (-W θ / β) ∂μ) ^ Fintype.card ι := by
    simp_rw [hprod]
    exact integral_fintype_prod_eq_pow fun θ => Real.exp (-W θ / β)
  /-- Step 2: both sides are `μ^{⊗ι}` with the product density (`lem:pi-withDensity`). -/
  rw [gibbs_eq_withDensity hexp, gibbs_eq_withDensity hexpM, hZM,
    Measure.pi_withDensity_ofReal (fun _ => μ) (fun _ θ => Real.exp (-W θ / β) /
      ∫ θ, Real.exp (-W θ / β) ∂μ) (fun _ => hexp.div_const _) (fun _ θ => by positivity)]
  congr 1
  funext θ
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

end PiGibbs

/-! ## The particle risk: measurability, bounds, integrability -/

section ParticleRisk

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) {M : ℕ}

/-- The realization of the empirical particle measure is the finite-width network
`F_θ(x) = (1/M) ∑_ℓ a_ℓ φ_{z_ℓ}(x)`. -/
theorem realization_particleMeasure (θ : Fin M → ℝ × Z) (x : X) :
    realization Φ (particleMeasure θ) x = (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * Φ (θ ℓ).2 x :=
  integral_particleMeasure
    (measurable_fst.mul ((Φ.measurable_swap x).comp measurable_snd)).stronglyMeasurable θ

/-- `∫ |a| dρ_θ = (1/M) ∑_ℓ |a_ℓ|`. -/
theorem integral_abs_fst_particleMeasure (θ : Fin M → ℝ × Z) :
    ∫ p, |p.1| ∂particleMeasure θ = (1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1| :=
  integral_particleMeasure measurable_fst.abs.stronglyMeasurable θ

/-- The finite-width network `(θ, x) ↦ F_θ(x)` is jointly measurable. -/
theorem measurable_realization_particleMeasure :
    Measurable fun q : (Fin M → ℝ × Z) × X => realization Φ (particleMeasure q.1) q.2 := by
  simp_rw [realization_particleMeasure]
  refine Measurable.const_mul (Finset.measurable_sum _ fun ℓ _ => ?_) _
  have h1 : Measurable fun q : (Fin M → ℝ × Z) × X => (q.1 ℓ).1 :=
    measurable_fst.comp ((measurable_pi_apply ℓ).comp measurable_fst)
  have h2 : Measurable fun q : (Fin M → ℝ × Z) × X => Φ (q.1 ℓ).2 q.2 :=
    Φ.measurable.comp
      ((measurable_snd.comp ((measurable_pi_apply ℓ).comp measurable_fst)).prodMk measurable_snd)
  exact h1.mul h2

variable [IsProbabilityMeasure P]

/-- The particle risk is a measurable function of the particles, for a measurable target. -/
theorem measurable_particleRisk_of_measurable {f : X → ℝ} (hf : Measurable f) :
    Measurable fun θ : Fin M → ℝ × Z => particleRisk Φ P f θ := by
  unfold particleRisk populationRisk
  refine Measurable.const_mul ?_ _
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
    (f := fun q : (Fin M → ℝ × Z) × X => (realization Φ (particleMeasure q.1) q.2 - f q.2) ^ 2)
    ?_)
  exact (((measurable_realization_particleMeasure Φ).sub (hf.comp measurable_snd)).pow_const 2)
    |>.stronglyMeasurable

omit [IsProbabilityMeasure P] in
/-- The particle risk only depends on the `P`-class of the target. -/
theorem particleRisk_congr_ae {f f' : X → ℝ} (h : f =ᵐ[P] f') (θ : Fin M → ℝ × Z) :
    particleRisk Φ P f θ = particleRisk Φ P f' θ := by
  unfold particleRisk populationRisk
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

/-- The particle risk is measurable for an `L²` target. -/
theorem measurable_particleRisk (f : Lp ℝ 2 P) :
    Measurable fun θ : Fin M → ℝ × Z => particleRisk Φ P f θ := by
  have hf := (Lp.memLp f).aestronglyMeasurable
  have h : (fun θ : Fin M → ℝ × Z => particleRisk Φ P f θ) =
      fun θ => particleRisk Φ P hf.mk θ := funext fun θ => particleRisk_congr_ae Φ P hf.ae_eq_mk θ
  rw [h]
  exact measurable_particleRisk_of_measurable Φ P hf.stronglyMeasurable_mk.measurable

omit [IsProbabilityMeasure P] in
/-- The particle risk is nonnegative. -/
theorem particleRisk_nonneg (f : X → ℝ) (θ : Fin M → ℝ × Z) : 0 ≤ particleRisk Φ P f θ :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

/-- The amplitude is integrable against the empirical particle measure. -/
theorem integrable_fst_particleMeasure (θ : Fin M → ℝ × Z) :
    Integrable (fun p : ℝ × Z => p.1) (particleMeasure θ) :=
  integrable_particleMeasure measurable_fst.stronglyMeasurable θ

/-- The `L²(P)` norm of the finite-width network is at most `(1/M) ∑_ℓ |a_ℓ|`. -/
theorem norm_realizationLp_particleMeasure_le (θ : Fin M → ℝ × Z) :
    ‖realizationLp Φ P (particleMeasure θ)‖ ≤ (1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1| := by
  have hmem := memLp_realization Φ P (particleMeasure θ) (integrable_fst_particleMeasure θ)
  rw [realizationLp_eq_toLp Φ P hmem]
  refine norm_toLp_le_of_bound P hmem (by positivity) (ae_of_all _ fun x => ?_)
  rw [← integral_abs_fst_particleMeasure]
  exact abs_realization_le Φ _ (integrable_fst_particleMeasure θ) x

/-- **The bound on the particle risk.** `L(ρ_θ) ≤ ½ ((1/M) ∑_ℓ |a_ℓ| + ‖f‖)²`. -/
@[blueprint "lem:particle-risk-bound"
  (statement := /-- For every $\theta\in\Theta^M$,
    $0\le L(\rho_\theta)\le\tfrac12\bigl(\tfrac1M\sum_\ell|a_\ell|+\|f\|\bigr)^2
    \le\tfrac1M\sum_\ell a_\ell^2+\|f\|^2$. -/)]
theorem particleRisk_le (f : Lp ℝ 2 P) (θ : Fin M → ℝ × Z) :
    particleRisk Φ P f θ ≤ 1 / 2 * ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1| + ‖f‖) ^ 2 := by
  unfold particleRisk
  rw [populationRisk_eq Φ P f (particleMeasure θ) (integrable_fst_particleMeasure θ)]
  have h : ‖residualLp Φ P f (particleMeasure θ)‖ ≤ (1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1| + ‖f‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_realizationLp_particleMeasure_le Φ P θ) le_rfl)
  gcongr

omit [MeasurableSpace Z] in
/-- `((1/M) ∑_ℓ |a_ℓ|)² ≤ (1/M) ∑_ℓ a_ℓ²` (Cauchy–Schwarz). -/
theorem sq_avg_abs_le_avg_sq (θ : Fin M → ℝ × Z) :
    ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1|) ^ 2 ≤ (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun ℓ => |(θ ℓ).1|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  rw [mul_pow, div_pow, one_pow]
  calc 1 / (M : ℝ) ^ 2 * (∑ ℓ, |(θ ℓ).1|) ^ 2 ≤ 1 / (M : ℝ) ^ 2 * (M * ∑ ℓ, (θ ℓ).1 ^ 2) := by
        gcongr
    _ = (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2 := by field_simp

/-- `L(ρ_θ) ≤ (1/M) ∑_ℓ a_ℓ² + ‖f‖²`. -/
theorem particleRisk_le_avg_sq_add (f : Lp ℝ 2 P) (θ : Fin M → ℝ × Z) :
    particleRisk Φ P f θ ≤ (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2 + ‖f‖ ^ 2 := by
  have h1 := particleRisk_le Φ P f θ
  have h2 := sq_avg_abs_le_avg_sq θ
  nlinarith [sq_nonneg ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1| - ‖f‖)]

end ParticleRisk

/-! ## Integrability on the product space and the particle Gibbs measure -/

section ParticleGibbs

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}

/-- **Second moments of the coordinates under a law of finite relative entropy.** If
`KL(μ‖μ_U^{⊗M}) < ∞` then `a_ℓ² ∈ L¹(μ)` for every `ℓ` (Donsker–Varadhan on `Θ^M` with the test
function `(λ/(4β)) a_ℓ²`, whose exponential moment under `μ_U^{⊗M}` is that of `μ_U`). -/
@[blueprint "lem:particle-moment"
  (statement := /-- Let $\mu\in\calP(\Theta^M)$ with $\KL(\mu\|\mu_U^{\otimes M})<\infty$. Then
    $\int a_\ell^2\,\mu(\dd\theta)<\infty$ for every $\ell$, hence $\int|a_\ell|\dd\mu<\infty$ and
    $L(\rho_\theta)$, $\sum_\ell a_\ell s(z_\ell)$ ($s$ bounded measurable) are
    $\mu$-integrable. (Donsker--Varadhan with $g(\theta)=\frac{\lambda}{4\beta}a_\ell^2$,
    $\int e^g\dd\mu_U^{\otimes M}=\int e^{\lambda a^2/(4\beta)}\dd\mu_U=\sqrt2$.) -/)]
theorem integrable_eval_fst_sq_of_klDiv_ne_top (hlam : 0 < lam) (hβ : 0 < β)
    (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) (ℓ : Fin M) :
    Integrable (fun θ : Fin M → ℝ × Z => (θ ℓ).1 ^ 2) μ := by
  set c : ℝ := lam / (4 * β) with hc_def
  have hc : 0 < c := by positivity
  have h2c : 2 * c * (β / lam) < 1 := by
    rw [hc_def]
    have : 2 * (lam / (4 * β)) * (β / lam) = 1 / 2 := by field_simp; ring
    rw [this]; norm_num
  obtain ⟨hexp, -⟩ := integral_exp_mul_fst_sq_gibbsRef hlam hβ ν₀ h2c
  have hexpM : Integrable (fun θ : Fin M → ℝ × Z => Real.exp (c * (θ ℓ).1 ^ 2))
      (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) :=
    integrable_comp_eval (μ := fun _ : Fin M => gibbsRef lam β ν₀) (i := ℓ)
      (f := fun p : ℝ × Z => Real.exp (c * p.1 ^ 2)) hexp
  have hint : Integrable (fun θ : Fin M → ℝ × Z => c * (θ ℓ).1 ^ 2) μ :=
    integrable_of_klDiv_ne_top hμ
      (((measurable_fst.comp (measurable_pi_apply ℓ)).pow_const 2).const_mul c)
      (fun θ => by positivity) hexpM
  have := hint.const_mul c⁻¹
  simpa [inv_mul_cancel_left₀ hc.ne'] using this

/-- If `KL(μ‖μ_U^{⊗M}) < ∞` then `a_ℓ ∈ L¹(μ)`. -/
theorem integrable_eval_fst_of_klDiv_ne_top (hlam : 0 < lam) (hβ : 0 < β)
    (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) (ℓ : Fin M) :
    Integrable (fun θ : Fin M → ℝ × Z => (θ ℓ).1) μ :=
  ((integrable_eval_fst_sq_of_klDiv_ne_top ν₀ hlam hβ μ hμ ℓ).add (integrable_const 1)).mono'
    (measurable_fst.comp (measurable_pi_apply ℓ)).aestronglyMeasurable
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs (θ ℓ).1, abs_nonneg (θ ℓ).1, sq_nonneg (|(θ ℓ).1| - 1)])

/-- If `KL(μ‖μ_U^{⊗M}) < ∞` then `(1/M) ∑_ℓ a_ℓ² ∈ L¹(μ)`. -/
theorem integrable_avg_sq_of_klDiv_ne_top (hlam : 0 < lam) (hβ : 0 < β)
    (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) :
    Integrable (fun θ : Fin M → ℝ × Z => (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2) μ :=
  (integrable_finsetSum _ fun ℓ _ =>
    integrable_eval_fst_sq_of_klDiv_ne_top ν₀ hlam hβ μ hμ ℓ).const_mul _

/-- If `KL(μ‖μ_U^{⊗M}) < ∞` then the particle risk `L(ρ_θ)` is `μ`-integrable. -/
theorem integrable_particleRisk_of_klDiv_ne_top (hlam : 0 < lam) (hβ : 0 < β)
    (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) :
    Integrable (fun θ : Fin M → ℝ × Z => particleRisk Φ P f θ) μ := by
  refine ((integrable_avg_sq_of_klDiv_ne_top ν₀ hlam hβ μ hμ).add
    (integrable_const (‖f‖ ^ 2))).mono' (measurable_particleRisk Φ P f).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (particleRisk_nonneg Φ P f θ), Pi.add_apply]
  exact particleRisk_le_avg_sq_add Φ P f θ

/-- If `KL(μ‖μ_U^{⊗M}) < ∞` then `∑_ℓ a_ℓ s(z_ℓ) ∈ L¹(μ)` for bounded measurable `s`. -/
theorem integrable_sum_fst_mul_of_klDiv_ne_top (hlam : 0 < lam) (hβ : 0 < β)
    (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    Integrable (fun θ : Fin M → ℝ × Z => ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) μ :=
  integrable_finsetSum _ fun ℓ _ =>
    (integrable_eval_fst_of_klDiv_ne_top ν₀ hlam hβ μ hμ ℓ).mul_bdd (c := C)
      ((hs.comp (measurable_snd.comp (measurable_pi_apply ℓ))).aestronglyMeasurable)
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC _)

/-- The Boltzmann weight `e^{−M L(ρ_θ)/β}` is bounded by `1`, hence `μ_U^{⊗M}`-integrable. -/
theorem integrable_exp_neg_particleRisk (hβ : 0 < β) :
    Integrable (fun θ : Fin M → ℝ × Z => Real.exp (-(M * particleRisk Φ P f θ) / β))
      (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) := by
  refine Integrable.of_bound
    ((((measurable_particleRisk Φ P f).const_mul _).neg.div_const β).exp).aestronglyMeasurable
    1 (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ hβ.le)
  have := particleRisk_nonneg Φ P f θ
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

/-- **`lem:particle-gibbs-basic`.** The `M`-particle Gibbs measure is a probability measure. -/
@[blueprint "lem:particle-gibbs-basic"
  (statement := /-- Since $0\le L(\rho_\theta)$, $Z_M=\int e^{-ML(\rho_\theta)/\beta}
    \dd\mu_U^{\otimes M}\in(0,1]$, so $\pi_M$ is a probability measure, and
    $\KL(\pi_M\|\mu_U^{\otimes M})=-\frac M\beta\int L(\rho_\theta)\dd\pi_M-\log Z_M<\infty$
    (the potential $ML(\rho_\theta)$ is $\pi_M$-integrable because $ue^{-u/\beta}\le\beta$). -/)]
theorem isProbabilityMeasure_particleGibbs (hβ : 0 < β) :
    IsProbabilityMeasure (particleGibbs Φ P f lam β ν₀ M) :=
  isProbabilityMeasure_gibbs (integrable_exp_neg_particleRisk Φ P f ν₀ (lam := lam) (M := M) hβ)

/-- The particle risk is integrable against the particle Gibbs measure. -/
theorem integrable_particleRisk_particleGibbs (hβ : 0 < β) :
    Integrable (fun θ : Fin M → ℝ × Z => M * particleRisk Φ P f θ)
      (particleGibbs Φ P f lam β ν₀ M) := by
  have hexp := integrable_exp_neg_particleRisk Φ P f ν₀ (lam := lam) (M := M) hβ
  unfold particleGibbs
  rw [gibbs_eq_tilted hexp, integrable_tilted_iff hexp]
  simp only [smul_eq_mul]
  have hmeas : Measurable fun θ : Fin M → ℝ × Z => M * particleRisk Φ P f θ :=
    (measurable_particleRisk Φ P f).const_mul _
  refine Integrable.of_bound ((hmeas.neg.div_const β).exp.aestronglyMeasurable.mul
    hmeas.aestronglyMeasurable) β (ae_of_all _ fun θ => ?_)
  /-- `u e^{−u/β} ≤ β` for `u ≥ 0`, since `e^{u/β} ≥ 1 + u/β ≥ u/β`. -/
  have hu : 0 ≤ M * particleRisk Φ P f θ :=
    mul_nonneg (Nat.cast_nonneg M) (particleRisk_nonneg Φ P f θ)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hu)]
  have h1 := Real.add_one_le_exp (M * particleRisk Φ P f θ / β)
  have h2 : Real.exp (-(M * particleRisk Φ P f θ) / β) =
      (Real.exp (M * particleRisk Φ P f θ / β))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [h2]
  have h3 : M * particleRisk Φ P f θ / β ≤ Real.exp (M * particleRisk Φ P f θ / β) := by
    linarith
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  calc M * particleRisk Φ P f θ = β * (M * particleRisk Φ P f θ / β) := by field_simp
    _ ≤ β * Real.exp (M * particleRisk Φ P f θ / β) := by gcongr
    _ = Real.exp (M * particleRisk Φ P f θ / β) * β := mul_comm _ _

/-- **`lem:particle-gibbs-basic`.** `KL(π_M‖μ_U^{⊗M}) < ∞`: the particle Gibbs measure lies
in the domain of the `M`-particle free energy. -/
theorem klDiv_particleGibbs_ne_top (hβ : 0 < β) :
    klDiv (particleGibbs Φ P f lam β ν₀ M) (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠
      ⊤ := by
  have hexp := integrable_exp_neg_particleRisk Φ P f ν₀ (lam := lam) (M := M) hβ
  haveI : IsProbabilityMeasure (gibbs (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) β
      fun θ => M * particleRisk Φ P f θ) :=
    isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  unfold particleGibbs
  refine (klDiv_gibbs_ne_top_iff_klDiv_ne_top (gibbs_absolutelyContinuous hexp)
    (integrable_particleRisk_particleGibbs Φ P f ν₀ hβ) hexp).mp ?_
  rw [klDiv_self]
  exact ENNReal.zero_ne_top

end ParticleGibbs

/-! ## The Gibbs variational principle for the particle free energy -/

section Variational

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}

/-- **`lem:particle-gibbs-variational`.** For a probability measure `μ` on `Θ^M` with
`KL(μ‖μ_U^{⊗M}) < ∞`, `KL(μ‖π_M) < ∞` and
`𝓕^M(μ) = β KL(μ‖π_M) − β log Z_M`, `Z_M = ∫ e^{−M L(ρ_θ)/β} dμ_U^{⊗M}`. -/
@[blueprint "lem:particle-gibbs-variational"
  (statement := /-- For $\mu\in\calP(\Theta^M)$ with $\KL(\mu\|\mu_U^{\otimes M})<\infty$,
    $\KL(\mu\|\pi_M)<\infty$ and
    $\calF^M(\mu)=\beta\,\KL(\mu\|\pi_M)-\beta\log Z_M$,
    $Z_M:=\int e^{-ML(\rho_\theta)/\beta}\dd\mu_U^{\otimes M}$
    (Lemma~\ref{lem:gibbs-variational-prob} with $W=ML(\rho_\theta)$ and reference measure
    $\mu_U^{\otimes M}$; $W\in L^1(\mu)$ by Lemma~\ref{lem:particle-moment}). -/)]
theorem particleFreeEnergy_eq (hlam : 0 < lam) (hβ : 0 < β) (μ : Measure (Fin M → ℝ × Z))
    [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv μ (particleGibbs Φ P f lam β ν₀ M) ≠ ⊤ ∧
      particleFreeEnergy Φ P f lam β ν₀ M μ =
        β * (klDiv μ (particleGibbs Φ P f lam β ν₀ M)).toReal -
          β * Real.log (∫ θ, Real.exp (-(M * particleRisk Φ P f θ) / β)
            ∂(Measure.pi fun _ : Fin M => gibbsRef lam β ν₀)) := by
  have hexp := integrable_exp_neg_particleRisk Φ P f ν₀ (lam := lam) (M := M) hβ
  have hac : μ ≪ Measure.pi fun _ : Fin M => gibbsRef lam β ν₀ := (klDiv_ne_top_iff.mp hμ).1
  have hW : Integrable (fun θ : Fin M → ℝ × Z => M * particleRisk Φ P f θ) μ :=
    (integrable_particleRisk_of_klDiv_ne_top Φ P f ν₀ hlam hβ μ hμ).const_mul _
  unfold particleGibbs
  refine ⟨(klDiv_gibbs_ne_top_iff_klDiv_ne_top hac hW hexp).mpr hμ, ?_⟩
  rw [toReal_klDiv_gibbs_of_isProbabilityMeasure hac hW hexp hμ]
  unfold particleFreeEnergy
  rw [integral_const_mul]
  field_simp
  ring

/-- **`lem:particle-gibbs-min`.** `π_M` minimizes the `M`-particle free energy:
`𝓕^M(π_M) ≤ 𝓕^M(μ)` for every probability measure `μ` with `KL(μ‖μ_U^{⊗M}) < ∞`. -/
@[blueprint "lem:particle-gibbs-min"
  (statement := /-- $\pi_M$ is the minimizer of $\calF^M$ on
    $\{\mu\in\calP(\Theta^M):\KL(\mu\|\mu_U^{\otimes M})<\infty\}$:
    $\calF^M(\pi_M)=-\beta\log Z_M\le\calF^M(\mu)$. -/)]
theorem particleFreeEnergy_particleGibbs_le (hlam : 0 < lam) (hβ : 0 < β)
    (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) :
    particleFreeEnergy Φ P f lam β ν₀ M (particleGibbs Φ P f lam β ν₀ M) ≤
      particleFreeEnergy Φ P f lam β ν₀ M μ := by
  haveI := isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  obtain ⟨-, h1⟩ := particleFreeEnergy_eq Φ P f ν₀ hlam hβ (particleGibbs Φ P f lam β ν₀ M)
    (klDiv_particleGibbs_ne_top Φ P f ν₀ hβ)
  obtain ⟨-, h2⟩ := particleFreeEnergy_eq Φ P f ν₀ hlam hβ μ hμ
  rw [h1, h2, klDiv_self, ENNReal.toReal_zero]
  have : 0 ≤ β * (klDiv μ (particleGibbs Φ P f lam β ν₀ M)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  linarith

end Variational

/-! ## The exact decomposition (Theorem 14.1) -/

section Identity

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}
  (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hlam hβ hρs hmin

/-- **The product of the minimizer is a Gibbs measure on `Θ^M`.**
`ρ*^{⊗M} = gibbs μ_U^{⊗M} β (θ ↦ ∑_ℓ a_ℓ s*(z_ℓ))` with `s* = S* r_{ρ*}`. -/
@[blueprint "lem:product-minimizer-gibbs"
  (statement := /-- With $s^*=S^*r_{\rho^*}$ and $W^*(\theta)=a\,s^*(z)$,
    $\rho^{*\otimes M}=\widehat{(\mu_U^{\otimes M})}_{W^*_M}$, $W^*_M(\theta)=\sum_\ell
    a_\ell s^*(z_\ell)=M\int as^*\dd\rho_\theta$, and
    $\log\frac{\dd\rho^{*\otimes M}}{\dd\mu_U^{\otimes M}}(\theta)
    =-\frac1\beta\sum_\ell a_\ell s^*(z_\ell)-M\log Z_*$. -/)]
theorem productMinimizer_eq_gibbs :
    productMinimizer ρs M = gibbs (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) β
      fun θ => ∑ ℓ, (θ ℓ).1 * analysis Φ P (residualLp Φ P f ρs) (θ ℓ).2 := by
  have hs : Measurable (analysis Φ P (residualLp Φ P f ρs)) :=
    measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |analysis Φ P (residualLp Φ P f ρs) z| ≤ ‖residualLp Φ P f ρs‖ :=
    abs_analysis_le Φ P _
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  have hgibbs := eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin
  unfold productMinimizer
  conv_lhs => rw [hgibbs]
  exact pi_gibbs (gibbsRef lam β ν₀) β hexp

/-- **Theorem 14.1 (`thm:static-chaos-identity`), the exact decomposition.** For a probability
measure `μ` on `Θ^M` with `KL(μ‖μ_U^{⊗M}) < ∞`, `KL(μ‖ρ*^{⊗M}) < ∞` and
`𝓕^M(μ) − M ℱ(ρ*) = β KL(μ‖ρ*^{⊗M}) + (M/2) ∫ ‖F_{ρ_θ} − F_{ρ*}‖²_{L²(P)} μ(dθ)`. -/
@[blueprint "thm:static-chaos-identity"
  (statement := /-- Let $\rho^*$ be the minimizer of $\calF$ on $\calD$. For every
    $\mu\in\calP(\Theta^M)$ with $\KL(\mu\|\mu_U^{\otimes M})<\infty$,
    $\KL(\mu\|\rho^{*\otimes M})<\infty$ and
    \[
      \calF^M(\mu)-M\calF(\rho^*)=\beta\,\KL(\mu\|\rho^{*\otimes M})
      +\frac M2\int_{\Theta^M}\|F_{\rho_\theta}-F_{\rho^*}\|_{L^2(P_X)}^2\,\mu(\dd\theta).
    \]
    (Chain rule for $\rho^{*\otimes M}=\widehat{(\mu_U^{\otimes M})}_{W^*_M}$, the identity
    $\calF(\rho^*)=L(\rho^*)-\int as^*\dd\rho^*-\beta\log Z_*$ and the expansion
    $L(\rho_\theta)-L(\rho^*)=\int as^*\dd(\rho_\theta-\rho^*)
    +\frac12\|F_{\rho_\theta}-F_{\rho^*}\|^2$.) -/)]
theorem particleFreeEnergy_sub_eq (μ : Measure (Fin M → ℝ × Z)) [IsProbabilityMeasure μ]
    (hμ : klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv μ (productMinimizer ρs M) ≠ ⊤ ∧
      particleFreeEnergy Φ P f lam β ν₀ M μ - M * freeEnergy Φ P f lam β ν₀ ρs =
        β * (klDiv μ (productMinimizer ρs M)).toReal +
          M / 2 * ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2 ∂μ := by
  /-- Step 0: notation `s* = S* r_{ρ*}`, `W(θ) = a s*(z)`, `W_M(θ) = ∑_ℓ W(θ_ℓ)`. -/
  set s : Z → ℝ := analysis Φ P (residualLp Φ P f ρs) with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |s z| ≤ ‖residualLp Φ P f ρs‖ := abs_analysis_le Φ P _
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  have hgibbs : ρs = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2 :=
    eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin
  have hpi : productMinimizer ρs M = gibbs (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) β
      fun θ => ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 :=
    productMinimizer_eq_gibbs Φ P f ν₀ hlam hβ ρs hρs hmin
  have hprod : ∀ θ : Fin M → ℝ × Z, Real.exp (-(∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) / β) =
      ∏ ℓ, Real.exp (-((θ ℓ).1 * s (θ ℓ).2) / β) := by
    intro θ
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  have hexpM : Integrable (fun θ : Fin M → ℝ × Z => Real.exp (-(∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) / β))
      (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) := by
    simp_rw [hprod]
    exact Integrable.fintype_prod fun _ => hexp
  /-- Step 1: `Z_{W_M} = Z_*^M`. -/
  have hZM : ∫ θ, Real.exp (-(∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) / β)
      ∂(Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) =
      (∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀) ^ M := by
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_pow (fun θ : ℝ × Z => Real.exp (-(θ.1 * s θ.2) / β)),
      Fintype.card_fin]
  /-- Step 2: the chain rule `KL(μ‖ρ*^{⊗M}) = KL(μ‖μ_U^{⊗M}) + (1/β) ∫ W_M dμ + M log Z_*`. -/
  have hac : μ ≪ Measure.pi fun _ : Fin M => gibbsRef lam β ν₀ := (klDiv_ne_top_iff.mp hμ).1
  have hWM : Integrable (fun θ : Fin M → ℝ × Z => ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) μ :=
    integrable_sum_fst_mul_of_klDiv_ne_top ν₀ hlam hβ μ hμ hs hC
  have hne : klDiv μ (productMinimizer ρs M) ≠ ⊤ := by
    rw [hpi]
    exact (klDiv_gibbs_ne_top_iff_klDiv_ne_top hac hWM hexpM).mpr hμ
  have hK : (klDiv μ (productMinimizer ρs M)).toReal =
      (klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀)).toReal +
        1 / β * ∫ θ, ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 ∂μ +
        M * Real.log (∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀) := by
    rw [hpi, toReal_klDiv_gibbs_of_isProbabilityMeasure hac hWM hexpM hμ, hZM, Real.log_pow]
  /-- Step 3: `ℱ(ρ*) = L(ρ*) − ∫ W dρ* − β log Z_*`. -/
  have hF : freeEnergy Φ P f lam β ν₀ ρs = populationRisk Φ P f ρs - ∫ θ, θ.1 * s θ.2 ∂ρs -
      β * Real.log (∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀) := by
    obtain ⟨-, h⟩ := freeEnergy_eq_sub_add_klDiv_gibbs ν₀ Φ P f hlam hβ hs hC ρs hρs
    rw [h, ← hgibbs, klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero]
  /-- Step 4: the pointwise expansion
  `M L(ρ_θ) − W_M(θ) − M (L(ρ*) − ∫ W dρ*) = (M/2) ‖F_{ρ_θ} − F_{ρ*}‖²`. -/
  have hfst_s : Integrable (fun θ : ℝ × Z => θ.1) ρs :=
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  have hpt : ∀ θ : Fin M → ℝ × Z,
      M * particleRisk Φ P f θ - ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 -
        M * (populationRisk Φ P f ρs - ∫ θ, θ.1 * s θ.2 ∂ρs) =
      M / 2 * ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2 := by
    intro θ
    have h := populationRisk_sub_eq Φ P f ρs (particleMeasure θ) hfst_s
      (integrable_fst_particleMeasure θ)
    have hint : ∫ p, p.1 * s p.2 ∂particleMeasure θ = (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 :=
      integral_particleMeasure (measurable_fst.mul (hs.comp measurable_snd)).stronglyMeasurable θ
    have hM : (M : ℝ) * ((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) =
        ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp
      · have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
        field_simp
    rw [← hs_def, hint] at h
    unfold particleRisk
    linear_combination (M : ℝ) * h + hM
  /-- Step 5: integrate the pointwise identity against `μ`. -/
  have hL : Integrable (fun θ : Fin M → ℝ × Z => particleRisk Φ P f θ) μ :=
    integrable_particleRisk_of_klDiv_ne_top Φ P f ν₀ hlam hβ μ hμ
  have hint : ∫ θ, M / 2 * ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2 ∂μ =
      M * ∫ θ, particleRisk Φ P f θ ∂μ - ∫ θ, ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 ∂μ -
        M * (populationRisk Φ P f ρs - ∫ θ, θ.1 * s θ.2 ∂ρs) := by
    have hint1 : Integrable (fun θ : Fin M → ℝ × Z =>
        M * particleRisk Φ P f θ - ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) μ := (hL.const_mul _).sub hWM
    have e1 : ∫ θ, (M * particleRisk Φ P f θ - ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) -
        M * (populationRisk Φ P f ρs - ∫ θ, θ.1 * s θ.2 ∂ρs) ∂μ =
        ∫ θ, (M * particleRisk Φ P f θ - ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) ∂μ -
          ∫ _, M * (populationRisk Φ P f ρs - ∫ θ, θ.1 * s θ.2 ∂ρs) ∂μ :=
      integral_sub hint1 (integrable_const _)
    have e2 : ∫ θ, (M * particleRisk Φ P f θ - ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2) ∂μ =
        ∫ θ, M * particleRisk Φ P f θ ∂μ - ∫ θ, ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 ∂μ :=
      integral_sub (hL.const_mul _) hWM
    rw [← integral_congr_ae (ae_of_all _ hpt), e1, e2, integral_const_mul, integral_const]
    simp
  rw [integral_const_mul] at hint
  refine ⟨hne, ?_⟩
  unfold particleFreeEnergy
  rw [hF]
  have hβ' : β ≠ 0 := hβ.ne'
  have hK' : β * (klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀)).toReal =
      β * (klDiv μ (productMinimizer ρs M)).toReal - ∫ θ, ∑ ℓ, (θ ℓ).1 * s (θ ℓ).2 ∂μ -
        β * M * Real.log (∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀) := by
    rw [hK]; field_simp; ring
  rw [hK']
  linear_combination (-1 : ℝ) * hint

end Identity

/-! ## The i.i.d. variance bound (Section 3) -/

section ProductBound

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] {M : ℕ}

/-- The finite-width network is jointly measurable in `(θ, x)`, as is its deviation from a
fixed realization `F_ρ`. -/
theorem measurable_realization_particleMeasure_sub (ρ : Measure (ℝ × Z)) [SFinite ρ] :
    Measurable fun q : (Fin M → ℝ × Z) × X =>
      (realization Φ (particleMeasure q.1) q.2 - realization Φ ρ q.2) ^ 2 :=
  ((measurable_realization_particleMeasure Φ).sub
    ((measurable_realization Φ ρ).comp measurable_snd)).pow_const 2

/-- **`lem:static-chaos-product-bound`.** For `M` i.i.d. particles of law `ρ` with
`∫ a² dρ < ∞`, `𝔼 ‖F_{ρ_θ} − F_ρ‖²_{L²(P)} ≤ (1/M) ∫ a² dρ`: for each `x`, `F_{ρ_θ}(x)` is the
mean of `M` i.i.d. copies of `a φ_z(x)`, whose variance is at most `∫ a² dρ`. -/
@[blueprint "lem:static-chaos-product-bound"
  (statement := /-- Let $\rho\in\calP(\Theta)$ with $\int a^2\dd\rho<\infty$ and $M\ge1$. Then
    \[
      \int_{\Theta^M}\|F_{\rho_\theta}-F_\rho\|_{L^2(P_X)}^2\,\rho^{\otimes M}(\dd\theta)
      =\frac1M\int_{\calX}\mathrm{Var}_\rho\bigl(a\varphi_z(x)\bigr)\,P_X(\dd x)
      \le\frac1M\int a^2\dd\rho .
    \]
    (For each $x$, $F_{\rho_\theta}(x)=\frac1M\sum_\ell a_\ell\varphi_{z_\ell}(x)$ is a mean of
    i.i.d. variables of mean $F_\rho(x)$; Fubini is justified by $\int a^2\dd\rho<\infty$.) -/)]
theorem integral_norm_sub_sq_pi_le [NeZero M] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hsq : Integrable (fun p : ℝ × Z => p.1 ^ 2) ρ) :
    ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρ‖ ^ 2
      ∂(Measure.pi fun _ : Fin M => ρ) ≤ (1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρ := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hfst : Integrable (fun p : ℝ × Z => p.1) ρ := integrable_fst_of_integrable_sq ρ hsq
  /-- Step A: `‖F_{ρ_θ} − F_ρ‖² = ∫ (F_{ρ_θ}(x) − F_ρ(x))² P(dx)` for every `θ`. -/
  have hA : ∀ θ : Fin M → ℝ × Z,
      ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρ‖ ^ 2 =
        ∫ x, (realization Φ (particleMeasure θ) x - realization Φ ρ x) ^ 2 ∂P := by
    intro θ
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (realizationLp Φ P (particleMeasure θ)) (realizationLp Φ P ρ),
      coeFn_realizationLp Φ P (particleMeasure θ) (integrable_fst_particleMeasure θ),
      coeFn_realizationLp Φ P ρ hfst] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  simp_rw [hA]
  /-- Step B: the integrand is dominated by `2 (1/M) ∑_ℓ a_ℓ² + 2 (∫ |a| dρ)²`, so Fubini
  applies. -/
  have hB : Integrable (fun θ : Fin M → ℝ × Z =>
      2 * ((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2) + 2 * (∫ p, |p.1| ∂ρ) ^ 2)
      (Measure.pi fun _ : Fin M => ρ) :=
    (((integrable_finsetSum _ fun ℓ _ =>
      integrable_comp_eval (μ := fun _ : Fin M => ρ) (i := ℓ) hsq).const_mul _).const_mul 2).add
      (integrable_const _)
  have hint : Integrable (Function.uncurry fun (θ : Fin M → ℝ × Z) (x : X) =>
      (realization Φ (particleMeasure θ) x - realization Φ ρ x) ^ 2)
      ((Measure.pi fun _ : Fin M => ρ).prod P) := by
    refine (hB.comp_fst P).mono'
      (measurable_realization_particleMeasure_sub Φ ρ).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    change ‖(realization Φ (particleMeasure q.1) q.2 - realization Φ ρ q.2) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |realization Φ (particleMeasure q.1) q.2| ≤ (1 / M : ℝ) * ∑ ℓ, |(q.1 ℓ).1| := by
      rw [← integral_abs_fst_particleMeasure]
      exact abs_realization_le Φ _ (integrable_fst_particleMeasure _) _
    have h2 : |realization Φ ρ q.2| ≤ ∫ p, |p.1| ∂ρ := abs_realization_le Φ ρ hfst _
    have h3 := sq_avg_abs_le_avg_sq q.1
    have hu : realization Φ (particleMeasure q.1) q.2 ^ 2 ≤
        ((1 / M : ℝ) * ∑ ℓ, |(q.1 ℓ).1|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hv : realization Φ ρ q.2 ^ 2 ≤ (∫ p, |p.1| ∂ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg (realization Φ (particleMeasure q.1) q.2 + realization Φ ρ q.2)]
  /-- Step C: for each `x`, the variance of the mean of `M` i.i.d. copies of `a φ_z(x)` is
  `(1/M) Var_ρ(a φ_z(x)) ≤ (1/M) ∫ a² dρ`. -/
  have hC : ∀ x, ∫ θ, (realization Φ (particleMeasure θ) x - realization Φ ρ x) ^ 2
      ∂(Measure.pi fun _ : Fin M => ρ) ≤ (1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρ := by
    intro x
    set h : ℝ × Z → ℝ := fun p => p.1 * Φ p.2 x with hh_def
    have hhm : Measurable h := measurable_fst.mul ((Φ.measurable_swap x).comp measurable_snd)
    have hh2 : MemLp h 2 ρ := by
      refine (memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).mpr
        (hsq.mono' (hhm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hh_def]
      simp only [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Φ.sq_apply_le_one _ _)
    have hYm : AEMeasurable (∑ ℓ : Fin M, fun θ : Fin M → ℝ × Z => h (θ ℓ))
        (Measure.pi fun _ : Fin M => ρ) :=
      Finset.aemeasurable_sum _ fun ℓ _ => (hhm.comp (measurable_pi_apply ℓ)).aemeasurable
    have hvar : Var[∑ ℓ : Fin M, fun θ : Fin M → ℝ × Z => h (θ ℓ); Measure.pi fun _ => ρ] =
        M * Var[h; ρ] := by
      rw [variance_sum_pi fun _ => hh2]
      simp
    have hmean : ∫ θ, (∑ ℓ : Fin M, fun θ : Fin M → ℝ × Z => h (θ ℓ)) θ
        ∂(Measure.pi fun _ : Fin M => ρ) = M * realization Φ ρ x := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun ℓ _ =>
        integrable_comp_eval (μ := fun _ : Fin M => ρ) (i := ℓ) (hh2.integrable one_le_two)]
      simp_rw [integral_comp_eval (μ := fun _ : Fin M => ρ) hhm.aestronglyMeasurable]
      simp [realization, hh_def]
    have hGx : ∀ θ : Fin M → ℝ × Z,
        (realization Φ (particleMeasure θ) x - realization Φ ρ x) ^ 2 =
          (1 / M : ℝ) ^ 2 * ((∑ ℓ : Fin M, fun θ : Fin M → ℝ × Z => h (θ ℓ)) θ -
            M * realization Φ ρ x) ^ 2 := by
      intro θ
      simp only [Finset.sum_apply, realization_particleMeasure, hh_def]
      field_simp
    simp_rw [hGx]
    rw [integral_const_mul, ← hmean, ← variance_eq_integral hYm, hvar]
    have hv1 := variance_le_expectation_sq hh2.aestronglyMeasurable
    simp only [Pi.pow_apply] at hv1
    have hv2 : ∫ p, h p ^ 2 ∂ρ ≤ ∫ p, p.1 ^ 2 ∂ρ := by
      refine integral_mono hh2.integrable_sq hsq fun p => ?_
      rw [hh_def]
      simp only [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Φ.sq_apply_le_one _ _)
    calc (1 / M : ℝ) ^ 2 * (M * Var[h; ρ]) ≤ (1 / M : ℝ) ^ 2 * (M * ∫ p, p.1 ^ 2 ∂ρ) := by
          gcongr
          exact hv1.trans hv2
      _ = (1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρ := by field_simp
  /-- Step D: Fubini and integration of the pointwise bound over `x`. -/
  rw [integral_integral_swap hint]
  calc ∫ x, ∫ θ, (realization Φ (particleMeasure θ) x - realization Φ ρ x) ^ 2
        ∂(Measure.pi fun _ : Fin M => ρ) ∂P
      ≤ ∫ _, (1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρ ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun θ => sq_nonneg _)
          (integrable_const _) (ae_of_all _ hC)
    _ = (1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρ := by simp

end ProductBound

/-! ## Static chaos (Theorem 14.2) -/

section StaticChaos

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}
  (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hlam hβ hρs hmin

/-- `KL(ρ*^{⊗M}‖μ_U^{⊗M}) < ∞`: the product of the minimizer lies in the domain of `𝓕^M`. -/
@[blueprint "lem:product-minimizer-domain"
  (statement := /-- $\KL(\rho^{*\otimes M}\|\mu_U^{\otimes M})=M\,\KL(\rho^*\|\mu_U)<\infty$. -/)]
theorem klDiv_productMinimizer_ne_top :
    klDiv (productMinimizer ρs M) (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) ≠ ⊤ := by
  have hs : Measurable (analysis Φ P (residualLp Φ P f ρs)) :=
    measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |analysis Φ P (residualLp Φ P f ρs) z| ≤ ‖residualLp Φ P f ρs‖ :=
    abs_analysis_le Φ P _
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  have hpi := productMinimizer_eq_gibbs Φ P f ν₀ hlam hβ ρs hρs hmin (M := M)
  have hprod : ∀ θ : Fin M → ℝ × Z,
      Real.exp (-(∑ ℓ, (θ ℓ).1 * analysis Φ P (residualLp Φ P f ρs) (θ ℓ).2) / β) =
        ∏ ℓ, Real.exp (-((θ ℓ).1 * analysis Φ P (residualLp Φ P f ρs) (θ ℓ).2) / β) := by
    intro θ
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  have hexpM : Integrable (fun θ : Fin M → ℝ × Z =>
      Real.exp (-(∑ ℓ, (θ ℓ).1 * analysis Φ P (residualLp Φ P f ρs) (θ ℓ).2) / β))
      (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) := by
    simp_rw [hprod]
    exact Integrable.fintype_prod fun _ => hexp
  have hW : Integrable (fun θ : Fin M → ℝ × Z =>
      ∑ ℓ, (θ ℓ).1 * analysis Φ P (residualLp Φ P f ρs) (θ ℓ).2) (productMinimizer ρs M) :=
    integrable_finsetSum _ fun ℓ _ => integrable_comp_eval (μ := fun _ : Fin M => ρs) (i := ℓ)
      (integrable_fst_mul_of_bounded ρs (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
        hs hC)
  haveI : IsProbabilityMeasure (gibbs (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) β
      fun θ => ∑ ℓ, (θ ℓ).1 * analysis Φ P (residualLp Φ P f ρs) (θ ℓ).2) :=
    isProbabilityMeasure_gibbs hexpM
  rw [hpi] at hW ⊢
  refine (klDiv_gibbs_ne_top_iff_klDiv_ne_top (gibbs_absolutelyContinuous hexpM) hW hexpM).mp ?_
  rw [klDiv_self]
  exact ENNReal.zero_ne_top

/-- **Theorem 14.2 (`thm:static-chaos`), static chaos of the particle Gibbs measure.**
`β KL(π_M‖ρ*^{⊗M}) + (M/2) 𝔼_{π_M} ‖F_{ρ_θ} − F_{ρ*}‖² ≤ ½ ∫ a² dρ*`, uniformly in `M`. -/
@[blueprint "thm:static-chaos"
  (statement := /-- Let $\rho^*$ be the minimizer of $\calF$ on $\calD$ and $M\ge1$. Then
    \[
      \beta\,\KL(\pi_M\|\rho^{*\otimes M})
      +\frac M2\,\E_{\pi_M}\|F_{\rho_\theta}-F_{\rho^*}\|_{L^2(P_X)}^2
      \le\frac12\int a^2\dd\rho^* .
    \]
    (Theorem~\ref{thm:static-chaos-identity} at $\mu=\pi_M$ and at $\mu=\rho^{*\otimes M}$, the
    minimality of $\pi_M$ for $\calF^M$, and Lemma~\ref{lem:static-chaos-product-bound}.) -/)]
theorem static_chaos [NeZero M] :
    β * (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal +
      M / 2 * ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
        ∂particleGibbs Φ P f lam β ν₀ M ≤ 1 / 2 * ∫ p, p.1 ^ 2 ∂ρs := by
  haveI := isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  haveI : IsProbabilityMeasure (productMinimizer ρs M) := by
    unfold productMinimizer; infer_instance
  /-- Step 1: the identity at `μ = π_M` and at `μ = ρ*^{⊗M}`. -/
  obtain ⟨-, h1⟩ := particleFreeEnergy_sub_eq Φ P f ν₀ hlam hβ ρs hρs hmin
    (particleGibbs Φ P f lam β ν₀ M) (klDiv_particleGibbs_ne_top Φ P f ν₀ hβ)
  obtain ⟨-, h2⟩ := particleFreeEnergy_sub_eq Φ P f ν₀ hlam hβ ρs hρs hmin
    (productMinimizer ρs M) (klDiv_productMinimizer_ne_top Φ P f ν₀ hlam hβ ρs hρs hmin)
  rw [klDiv_self, ENNReal.toReal_zero, mul_zero, zero_add] at h2
  /-- Step 2: minimality of `π_M` and the i.i.d. variance bound. -/
  have h3 := particleFreeEnergy_particleGibbs_le Φ P f ν₀ hlam hβ (productMinimizer ρs M)
    (klDiv_productMinimizer_ne_top Φ P f ν₀ hlam hβ ρs hρs hmin)
  have h4 := integral_norm_sub_sq_pi_le Φ P (M := M) ρs
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).2
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h5 : (M : ℝ) / 2 * ((1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρs) = 1 / 2 * ∫ p, p.1 ^ 2 ∂ρs := by
    field_simp
  have hM0 : (0 : ℝ) ≤ M / 2 := by positivity
  calc β * (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal +
        M / 2 * ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
          ∂particleGibbs Φ P f lam β ν₀ M
      = particleFreeEnergy Φ P f lam β ν₀ M (particleGibbs Φ P f lam β ν₀ M) -
          M * freeEnergy Φ P f lam β ν₀ ρs := h1.symm
    _ ≤ particleFreeEnergy Φ P f lam β ν₀ M (productMinimizer ρs M) -
          M * freeEnergy Φ P f lam β ν₀ ρs := by linarith
    _ = M / 2 * ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
          ∂productMinimizer ρs M := h2
    _ ≤ M / 2 * ((1 / M : ℝ) * ∫ p, p.1 ^ 2 ∂ρs) := by
        unfold productMinimizer
        gcongr
    _ = 1 / 2 * ∫ p, p.1 ^ 2 ∂ρs := h5

/-- **`thm:static-chaos`, the two consequences.** `KL(π_M‖ρ*^{⊗M}) ≤ (∫ a² dρ*)/(2β)` and
`𝔼_{π_M} ‖F_{ρ_θ} − F_{ρ*}‖² ≤ (∫ a² dρ*)/M`. -/
@[blueprint "cor:static-chaos"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:static-chaos},
    $\KL(\pi_M\|\rho^{*\otimes M})\le\frac1{2\beta}\int a^2\dd\rho^*$ (independent of $M$) and
    $\E_{\pi_M}\|F_{\rho_\theta}-F_{\rho^*}\|^2\le\frac1M\int a^2\dd\rho^*$. -/)]
theorem static_chaos_consequences [NeZero M] :
    (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal ≤
        (∫ p, p.1 ^ 2 ∂ρs) / (2 * β) ∧
      ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
        ∂particleGibbs Φ P f lam β ν₀ M ≤ (∫ p, p.1 ^ 2 ∂ρs) / M := by
  have h := static_chaos Φ P f ν₀ hlam hβ ρs hρs hmin (M := M)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hk : 0 ≤ β * (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  have hi : 0 ≤ M / 2 * ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
      ∂particleGibbs Φ P f lam β ν₀ M :=
    mul_nonneg (by positivity) (integral_nonneg fun θ => sq_nonneg _)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hM]
    nlinarith

/-- **`thm:static-chaos` with the explicit constant** `A = min(‖f‖²/λ², ‖f‖²/(4λ)) + β/λ` of
`thm:m1-moments`. -/
@[blueprint "cor:static-chaos-explicit"
  (statement := /-- With $A:=\min\{\|f\|^2/\lambda^2,\|f\|^2/(4\lambda)\}+\beta/\lambda\ge
    \int a^2\dd\rho^*$ (Theorem~\ref{thm:m1-moments}),
    $\KL(\pi_M\|\rho^{*\otimes M})\le A/(2\beta)$ and
    $\E_{\pi_M}\|F_{\rho_\theta}-F_{\rho^*}\|^2\le A/M$. -/)]
theorem static_chaos_explicit [NeZero M] :
    (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal ≤
        (min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) ∧
      ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
        ∂particleGibbs Φ P f lam β ν₀ M ≤
        (min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / M := by
  obtain ⟨h1, h2⟩ := static_chaos_consequences Φ P f ν₀ hlam hβ ρs hρs hmin (M := M)
  have hA := (moments_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin).2.2
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

end StaticChaos

/-! ## The test-function bound (Proposition 14.4) -/

section TestFunction

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **Exponential moments of the amplitude under a linear Gibbs measure.** For bounded measurable
`s` and every `c`, `e^{c|a|} ∈ L¹(ρ_s)`, `ρ_s = gibbs μ_U β (a s(z))`: indeed
`e^{−a s/β} e^{c|a|} ≤ e^{(C/β + c)|a|}` and the `a`-marginal of `μ_U` is Gaussian. -/
@[blueprint "lem:gibbs-linear-exp-moment"
  (statement := /-- Let $s$ be measurable with $|s|\le C$ and $\rho_s=\hat\mu_{W_s}$,
    $W_s(\theta)=a\,s(z)$. Then $\int e^{c|a|}\dd\rho_s<\infty$ for every $c\in\R$, since
    $e^{-as(z)/\beta}e^{c|a|}\le e^{(C/\beta+c)|a|}$ and the $a$-marginal of $\mu_U$ is
    Gaussian. -/)]
theorem integrable_exp_mul_abs_fst_gibbs_linear (hβ : 0 < β) {s : Z → ℝ} (hs : Measurable s)
    {C : ℝ} (hC : ∀ z, |s z| ≤ C) (c : ℝ) :
    Integrable (fun θ : ℝ × Z => Real.exp (c * |θ.1|))
      (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) := by
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  rw [gibbs_eq_tilted hexp, integrable_tilted_iff hexp]
  simp only [smul_eq_mul]
  have hmeas : Measurable fun θ : ℝ × Z => θ.1 * s θ.2 :=
    measurable_fst.mul (hs.comp measurable_snd)
  refine (integrable_exp_mul_abs_fst_gibbsRef ν₀ lam β (C / β + c)).mono'
    ((hmeas.neg.div_const β).exp.aestronglyMeasurable.mul
      (measurable_fst.abs.const_mul c).exp.aestronglyMeasurable)
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h : -(θ.1 * s θ.2) ≤ |θ.1| * C :=
    calc -(θ.1 * s θ.2) ≤ |θ.1 * s θ.2| := neg_le_abs _
      _ = |θ.1| * |s θ.2| := abs_mul _ _
      _ ≤ |θ.1| * C := by gcongr; exact hC θ.2
  calc -(θ.1 * s θ.2) / β + c * |θ.1| ≤ |θ.1| * C / β + c * |θ.1| := by gcongr
    _ = (C / β + c) * |θ.1| := by ring

/-- The normalizing constant of a bounded linear amplitude potential is at least one:
`Z_s = ∫ e^{−a s(z)/β} dμ_U = ∫ e^{s²/(2λβ)} dν₀ ≥ 1`. -/
theorem one_le_integral_exp_neg_linear_gibbsRef (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    1 ≤ ∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀ := by
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun θ => (Real.exp_pos _).le)
    hexp.aestronglyMeasurable, lintegral_exp_neg_linear_gibbsRef ν₀ hlam hβ hs]
  have hle : ∀ z, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) := fun z =>
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hbound : ∫⁻ z, ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) ∂ν₀ ≤
      ENNReal.ofReal (Real.exp (C ^ 2 / (2 * lam * β))) := by
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) ∂ν₀
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (C ^ 2 / (2 * lam * β))) ∂ν₀ := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hsq : s z ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
          exact div_le_div_of_nonneg_right hsq (by positivity)
      _ = ENNReal.ofReal (Real.exp (C ^ 2 / (2 * lam * β))) := by simp
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) ∂ν₀ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂ν₀ := by simp
      _ ≤ _ := lintegral_mono hle
  have h2 := ENNReal.toReal_mono (hbound.trans_lt ENNReal.ofReal_lt_top).ne h1
  simpa using h2

/-- **The Gaussian exponential-moment bound for a linear Gibbs measure.** For bounded measurable
`s`, `|s| ≤ C`, and `c ≥ 0`,
`∫ e^{c|a|} dρ_s ≤ 2 exp((c + C/β)² (β/λ)/2)`. -/
@[blueprint "lem:gibbs-linear-exp-moment-bound"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-linear-exp-moment}, for
    $c\ge0$, $\int e^{c|a|}\dd\rho_s\le Z_s^{-1}\int e^{(c+C/\beta)|a|}\dd\mu_U
    \le2\exp\bigl(\tfrac{\beta}{2\lambda}(c+C/\beta)^2\bigr)$, using $Z_s\ge1$ and the Gaussian
    moment generating function. -/)]
theorem integral_exp_mul_abs_fst_gibbs_linear_le (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) {c : ℝ} (hc : 0 ≤ c) :
    ∫ θ, Real.exp (c * |θ.1|) ∂(gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) ≤
      2 * Real.exp ((c + C / β) ^ 2 * (β / lam) / 2) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  have hZ := one_le_integral_exp_neg_linear_gibbsRef ν₀ hlam hβ hs hC
  set t : ℝ := c + C / β with ht_def
  have ht : 0 ≤ t := by positivity
  set Zs : ℝ := ∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀ with hZs_def
  /-- Step 1: `∫ e^{c|a|} dρ_s = Z⁻¹ ∫ e^{−a s/β} e^{c|a|} dμ_U ≤ Z⁻¹ ∫ e^{t|a|} dμ_U`. -/
  rw [gibbs_eq_tilted hexp, integral_tilted]
  simp only [smul_eq_mul]
  have hmeas : Measurable fun θ : ℝ × Z => θ.1 * s θ.2 :=
    measurable_fst.mul (hs.comp measurable_snd)
  have hpt : ∀ θ : ℝ × Z, Real.exp (-(θ.1 * s θ.2) / β) / Zs * Real.exp (c * |θ.1|) ≤
      Real.exp (t * |θ.1|) := by
    intro θ
    have h : -(θ.1 * s θ.2) ≤ |θ.1| * C :=
      calc -(θ.1 * s θ.2) ≤ |θ.1 * s θ.2| := neg_le_abs _
        _ = |θ.1| * |s θ.2| := abs_mul _ _
        _ ≤ |θ.1| * C := by gcongr; exact hC θ.2
    have h1 : Real.exp (-(θ.1 * s θ.2) / β) / Zs ≤ Real.exp (-(θ.1 * s θ.2) / β) :=
      div_le_self (Real.exp_pos _).le hZ
    calc Real.exp (-(θ.1 * s θ.2) / β) / Zs * Real.exp (c * |θ.1|)
        ≤ Real.exp (-(θ.1 * s θ.2) / β) * Real.exp (c * |θ.1|) := by
          gcongr
      _ = Real.exp (-(θ.1 * s θ.2) / β + c * |θ.1|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t * |θ.1|) := by
          refine Real.exp_le_exp.mpr ?_
          calc -(θ.1 * s θ.2) / β + c * |θ.1| ≤ |θ.1| * C / β + c * |θ.1| := by gcongr
            _ = t * |θ.1| := by rw [ht_def]; ring
  have hint_t := integrable_exp_mul_abs_fst_gibbsRef ν₀ lam β t
  have hint_l : Integrable (fun θ : ℝ × Z => Real.exp (-(θ.1 * s θ.2) / β) / Zs *
      Real.exp (c * |θ.1|)) (gibbsRef lam β ν₀) :=
    hint_t.mono' (((hmeas.neg.div_const β).exp.div_const Zs).mul
      (measurable_fst.abs.const_mul c).exp).aestronglyMeasurable (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le
          (by linarith)) (Real.exp_pos _).le)]
        exact hpt θ)
  /-- Step 2: `∫ e^{t|a|} dμ_U ≤ ∫ (e^{ta} + e^{−ta}) dμ_U = 2 e^{t² (β/λ)/2}` (Gaussian moment
  generating function). -/
  have hv : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  have hmgf : ∀ u : ℝ, ∫ θ, Real.exp (u * θ.1) ∂gibbsRef lam β ν₀ =
      Real.exp ((β / lam) * u ^ 2 / 2) := by
    intro u
    rw [integral_fst_gibbsRef lam β ν₀ (integrable_exp_mul_gaussianReal u).aestronglyMeasurable]
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (β / lam).toNNReal)) u
    simp only [mgf, id, zero_mul, zero_add, hv] at this
    exact this
  have hint_p : Integrable (fun θ : ℝ × Z => Real.exp (t * θ.1)) (gibbsRef lam β ν₀) := by
    unfold gibbsRef; exact (integrable_exp_mul_gaussianReal t).comp_fst ν₀
  have hint_m : Integrable (fun θ : ℝ × Z => Real.exp (-t * θ.1)) (gibbsRef lam β ν₀) := by
    unfold gibbsRef; exact (integrable_exp_mul_gaussianReal (-t)).comp_fst ν₀
  have hgauss : ∫ θ, Real.exp (t * |θ.1|) ∂gibbsRef lam β ν₀ ≤
      2 * Real.exp (t ^ 2 * (β / lam) / 2) := by
    calc ∫ θ, Real.exp (t * |θ.1|) ∂gibbsRef lam β ν₀
        ≤ ∫ θ, Real.exp (t * θ.1) + Real.exp (-t * θ.1) ∂gibbsRef lam β ν₀ := by
          refine integral_mono hint_t (hint_p.add hint_m) fun θ => ?_
          have := Real.exp_abs_le (t * θ.1)
          rwa [abs_mul, abs_of_nonneg ht, ← neg_mul] at this
      _ = Real.exp ((β / lam) * t ^ 2 / 2) + Real.exp ((β / lam) * (-t) ^ 2 / 2) := by
          rw [integral_add hint_p hint_m, hmgf, hmgf]
      _ = 2 * Real.exp (t ^ 2 * (β / lam) / 2) := by rw [neg_sq, mul_comm (β / lam)]; ring
  exact (integral_mono hint_l hint_t hpt).trans hgauss

variable {M : ℕ} (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hlam hβ hρs hmin

/-- Exponential moments of the amplitude under the minimizer, explicitly:
`∫ e^{c|a|} dρ* ≤ 2 exp((c + ‖f‖/β)² (β/λ)/2)` for `c ≥ 0`. -/
theorem integral_exp_mul_abs_fst_le_of_isMinimizer {c : ℝ} (hc : 0 ≤ c) :
    ∫ θ, Real.exp (c * |θ.1|) ∂ρs ≤ 2 * Real.exp ((c + ‖f‖ / β) ^ 2 * (β / lam) / 2) := by
  have hs : Measurable (analysis Φ P (residualLp Φ P f ρs)) :=
    measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |analysis Φ P (residualLp Φ P f ρs) z| ≤ ‖f‖ :=
    (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin).2.1
  rw [eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin]
  exact integral_exp_mul_abs_fst_gibbs_linear_le ν₀ hlam hβ hs hC hc

/-- Exponential moments of the amplitude under the minimizer: `e^{c|a|} ∈ L¹(ρ*)` for all `c`. -/
theorem integrable_exp_mul_abs_fst_of_isMinimizer (c : ℝ) :
    Integrable (fun θ : ℝ × Z => Real.exp (c * |θ.1|)) ρs := by
  have hs : Measurable (analysis Φ P (residualLp Φ P f ρs)) :=
    measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |analysis Φ P (residualLp Φ P f ρs) z| ≤ ‖residualLp Φ P f ρs‖ :=
    abs_analysis_le Φ P _
  rw [eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin]
  exact integrable_exp_mul_abs_fst_gibbs_linear ν₀ hβ hs hC c

/-- **The centered moment `K_g`.** For bounded measurable `g`, `|g| ≤ C`, and
`Y(θ) = a g(z) − m`, `m = ∫ a g(z) dρ*`, the moment `K_g = ∫ Y² e^{|Y|} dρ*` is finite:
`Y² e^{|Y|} ≤ 2 e^{2|m|} e^{2C|a|}`. -/
@[blueprint "lem:test-function-moment"
  (statement := /-- Let $g$ be measurable with $|g|\le C$, $m:=\int ag(z)\dd\rho^*$ and
    $Y(\theta):=ag(z)-m$. Then $K_g:=\int Y^2e^{|Y|}\dd\rho^*<\infty$, since
    $|Y|\le C|a|+|m|$, $u^2\le2e^u$ and $\int e^{2C|a|}\dd\rho^*<\infty$. -/)]
theorem integrable_sq_mul_exp_abs_of_isMinimizer {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun p : ℝ × Z => (p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs) ^ 2 *
      Real.exp |p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs|) ρs := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  set m : ℝ := ∫ q, q.1 * g q.2 ∂ρs
  have hmeas : Measurable fun p : ℝ × Z => p.1 * g p.2 - m :=
    (measurable_fst.mul (hg.comp measurable_snd)).sub_const m
  refine ((integrable_exp_mul_abs_fst_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin
    (2 * C)).const_mul (2 * Real.exp (2 * |m|))).mono'
    ((hmeas.pow_const 2).mul hmeas.abs.exp).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hY : |p.1 * g p.2 - m| ≤ C * |p.1| + |m| := by
    calc |p.1 * g p.2 - m| ≤ |p.1 * g p.2| + |m| := abs_sub _ _
      _ = |p.1| * |g p.2| + |m| := by rw [abs_mul]
      _ ≤ |p.1| * C + |m| := by gcongr; exact hC _
      _ = C * |p.1| + |m| := by ring
  have h0 : 0 ≤ C * |p.1| + |m| := by positivity
  have hsq : (p.1 * g p.2 - m) ^ 2 ≤ 2 * Real.exp (C * |p.1| + |m|) := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hY 2).trans (Real.sq_le_two_mul_exp h0)
  have hex : Real.exp |p.1 * g p.2 - m| ≤ Real.exp (C * |p.1| + |m|) := Real.exp_le_exp.mpr hY
  calc (p.1 * g p.2 - m) ^ 2 * Real.exp |p.1 * g p.2 - m|
      ≤ 2 * Real.exp (C * |p.1| + |m|) * Real.exp (C * |p.1| + |m|) := by
        gcongr
    _ = 2 * Real.exp (2 * |m|) * Real.exp (2 * C * |p.1|) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **The explicit bound on the centered moment `K_g`.** For `|g| ≤ C`,
`K_g ≤ 4 exp(2 C (‖f‖/λ + √(2β/(πλ)))) exp((2C + ‖f‖/β)² (β/λ)/2)`: indeed
`|m| ≤ C ∫ |a| dρ* ≤ C (‖f‖/λ + √(2β/(πλ)))`, `Y² e^{|Y|} ≤ 2 e^{2|m|} e^{2C|a|}` and
`∫ e^{2C|a|} dρ* ≤ 2 exp((2C + ‖f‖/β)² (β/λ)/2)`. -/
@[blueprint "lem:test-function-moment-bound"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:test-function-moment},
    $K_g\le4\exp\bigl(2C(\|f\|/\lambda+\sqrt{2\beta/(\pi\lambda)})\bigr)
    \exp\bigl(\tfrac\beta{2\lambda}(2C+\|f\|/\beta)^2\bigr)$, a constant depending only on
    $C,\|f\|,\lambda,\beta$. -/)]
theorem integral_sq_mul_exp_abs_le_of_isMinimizer {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    ∫ p, (p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs) ^ 2 *
        Real.exp |p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs| ∂ρs ≤
      4 * Real.exp (2 * (C * (‖f‖ / lam + √(2 * β / (π * lam))))) *
        Real.exp ((2 * C + ‖f‖ / β) ^ 2 * (β / lam) / 2) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  set m : ℝ := ∫ q, q.1 * g q.2 ∂ρs with hm_def
  have hfst : Integrable (fun p : ℝ × Z => p.1) ρs :=
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  /-- Step 1: `|m| ≤ C ∫ |a| dρ* ≤ C (‖f‖/λ + √(2β/(πλ)))`. -/
  have hm : |m| ≤ C * (‖f‖ / lam + √(2 * β / (π * lam))) := by
    have h1 : |m| ≤ ∫ q, C * |q.1| ∂ρs := by
      refine (abs_integral_le_integral_abs).trans (integral_mono
        (integrable_fst_mul_of_bounded ρs hfst hg hC).abs (hfst.abs.const_mul C) fun q => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _) |>.trans (le_of_eq (mul_comm _ _))
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (moments_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin).1 hC0)
  /-- Step 2: the pointwise bound `Y² e^{|Y|} ≤ 2 e^{2|m|} e^{2C|a|}`. -/
  have hpt : ∀ p : ℝ × Z, (p.1 * g p.2 - m) ^ 2 * Real.exp |p.1 * g p.2 - m| ≤
      2 * Real.exp (2 * |m|) * Real.exp (2 * C * |p.1|) := by
    intro p
    have hY : |p.1 * g p.2 - m| ≤ C * |p.1| + |m| := by
      calc |p.1 * g p.2 - m| ≤ |p.1 * g p.2| + |m| := abs_sub _ _
        _ = |p.1| * |g p.2| + |m| := by rw [abs_mul]
        _ ≤ |p.1| * C + |m| := by gcongr; exact hC _
        _ = C * |p.1| + |m| := by ring
    refine (sq_mul_exp_abs_le_of_abs_le hY).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hexp2 := integrable_exp_mul_abs_fst_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin (2 * C)
  have hK := integrable_sq_mul_exp_abs_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin hg hC
  /-- Step 3: integrate and use the Gaussian exponential-moment bound. -/
  calc ∫ p, (p.1 * g p.2 - m) ^ 2 * Real.exp |p.1 * g p.2 - m| ∂ρs
      ≤ ∫ p, 2 * Real.exp (2 * |m|) * Real.exp (2 * C * |p.1|) ∂ρs :=
        integral_mono hK (hexp2.const_mul _) hpt
    _ = 2 * Real.exp (2 * |m|) * ∫ p, Real.exp (2 * C * |p.1|) ∂ρs := integral_const_mul _ _
    _ ≤ 2 * Real.exp (2 * (C * (‖f‖ / lam + √(2 * β / (π * lam))))) *
        (2 * Real.exp ((2 * C + ‖f‖ / β) ^ 2 * (β / lam) / 2)) := by
        refine mul_le_mul ?_ ?_ (integral_nonneg fun p => (Real.exp_pos _).le) (by positivity)
        · gcongr
        · exact integral_exp_mul_abs_fst_le_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin
            (by positivity)
    _ = 4 * Real.exp (2 * (C * (‖f‖ / lam + √(2 * β / (π * lam))))) *
        Real.exp ((2 * C + ‖f‖ / β) ^ 2 * (β / lam) / 2) := by ring

/-- **Proposition 14.4 (`prop:static-chaos-test-function`), the test-function bound.** For
bounded measurable `g : Z → ℝ`, with `m = ∫ a g(z) dρ*` (the coefficient-measure integral
`∫ g dΠρ*`) and `X̄(θ) = (1/M) ∑_ℓ a_ℓ g(z_ℓ) = ∫ g dΠρ_θ`,
`𝔼_{π_M} |X̄ − m| ≤ (KL(π_M‖ρ*^{⊗M}) + log 2 + K_g)/√M`, where `K_g = ∫ Y² e^{|Y|} dρ*`,
`Y = a g(z) − m`.  The proof is the Donsker–Varadhan inequality on `Θ^M` with
`h = √M |X̄ − m|` and the exponential moment `𝔼_{ρ*^{⊗M}} e^{h} ≤ 2 e^{K_g}` of the
centered i.i.d. sum. -/
@[blueprint "prop:static-chaos-test-function"
  (statement := /-- Let $g\colon Z\to\R$ be measurable with $|g|\le C$, $m:=\int ag(z)\dd\rho^*
    =\int g\dd\Pi\rho^*$,
    $\bar X(\theta):=\frac1M\sum_\ell a_\ell g(z_\ell)=\int g\dd\Pi\rho_\theta$
    and $K_g:=\int(ag(z)-m)^2e^{|ag(z)-m|}\dd\rho^*<\infty$. Then
    \[
      \E_{\pi_M}\Bigl|\int g\dd\Pi\rho_\theta-\int g\dd\Pi\rho^*\Bigr|
      \le\frac{\KL(\pi_M\|\rho^{*\otimes M})+\log2+K_g}{\sqrt M}
      \le\frac{C_g}{\sqrt M},\qquad C_g:=\frac{A}{2\beta}+\log2+K_g .
    \]
    (Donsker--Varadhan on $\Theta^M$ with $h=\sqrt M|\bar X-m|$: with $u=1/\sqrt M$ and
    $Y_\ell=a_\ell g(z_\ell)-m$ i.i.d. centered,
    $\E_{\rho^{*\otimes M}}e^{\pm u\sum_\ell Y_\ell}=(\E e^{\pm uY})^M\le(1+K_gu^2)^M\le e^{K_g}$,
    so $\log\E_{\rho^{*\otimes M}}e^h\le\log2+K_g$.) -/)]
theorem integral_abs_avg_sub_le_of_isMinimizer [NeZero M] {g : Z → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - ∫ q, q.1 * g q.2 ∂ρs|
        ∂particleGibbs Φ P f lam β ν₀ M ≤
      ((klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal + Real.log 2 +
        ∫ p, (p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs) ^ 2 *
          Real.exp |p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs| ∂ρs) / √M := by
  haveI := isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin M => ρs) := inferInstance
  /-- Step 0: notation. `Y(p) = a g(z) − m` is centered with `K = ∫ Y² e^{|Y|} dρ* < ∞`;
  `S(θ) = ∑_ℓ Y(θ_ℓ)`, `u = 1/√M`, `h(θ) = u |S(θ)| = √M |X̄(θ) − m|`. -/
  set m : ℝ := ∫ q, q.1 * g q.2 ∂ρs with hm_def
  set Y : ℝ × Z → ℝ := fun p => p.1 * g p.2 - m with hY_def
  have hYm : Measurable Y := (measurable_fst.mul (hg.comp measurable_snd)).sub_const m
  have hfst : Integrable (fun p : ℝ × Z => p.1) ρs :=
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  have hag : Integrable (fun p : ℝ × Z => p.1 * g p.2) ρs :=
    integrable_fst_mul_of_bounded ρs hfst hg hC
  have hY0 : ∫ p, Y p ∂ρs = 0 := by
    rw [hY_def]
    simp only
    rw [integral_sub hag (integrable_const m), integral_const]
    simp [hm_def]
  have hK : Integrable (fun p => Y p ^ 2 * Real.exp |Y p|) ρs :=
    integrable_sq_mul_exp_abs_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin hg hC
  set K : ℝ := ∫ p, Y p ^ 2 * Real.exp |Y p| ∂ρs with hK_def
  have hK0 : 0 ≤ K := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hsqrt : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsqrt1 : 1 ≤ √(M : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hM1
  set u : ℝ := 1 / √(M : ℝ) with hu_def
  have hu0 : 0 < u := by positivity
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_pos hu0, hu_def, div_le_one hsqrt]
    exact hsqrt1
  have hMu : (M : ℝ) * u ^ 2 = 1 := by
    rw [hu_def, div_pow, one_pow, Real.sq_sqrt hMpos.le]
    field_simp
  set S : (Fin M → ℝ × Z) → ℝ := fun θ => ∑ ℓ, Y (θ ℓ) with hS_def
  have hSm : Measurable S := Finset.measurable_sum _ fun ℓ _ => hYm.comp (measurable_pi_apply ℓ)
  /-- Step 1: `X̄(θ) − m = (1/M) S(θ)`. -/
  have hXbar : ∀ θ : Fin M → ℝ × Z,
      (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - m = (1 / M : ℝ) * S θ := by
    intro θ
    rw [hS_def]
    simp only [hY_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  /-- Step 2: the exponential moments of `± u S` under `ρ*^{⊗M}` are at most `e^{K}`. -/
  have hmgf : ∀ t : ℝ, |t| ≤ 1 →
      Integrable (fun θ : Fin M → ℝ × Z => Real.exp (t * S θ)) (Measure.pi fun _ : Fin M => ρs) ∧
      ∫ θ, Real.exp (t * S θ) ∂(Measure.pi fun _ : Fin M => ρs) ≤ Real.exp (M * (K * t ^ 2)) := by
    intro t ht
    obtain ⟨hint, hle⟩ := integral_exp_mul_le_one_add_sq_mul hYm hY0 hK ht
    refine ⟨?_, ?_⟩
    · have : (fun θ : Fin M → ℝ × Z => Real.exp (t * S θ)) =
          fun θ => ∏ ℓ, Real.exp (t * Y (θ ℓ)) := funext fun θ => exp_mul_sum_eq_prod t Y θ
      rw [this]
      exact Integrable.fintype_prod fun _ => hint
    · rw [hS_def]
      simp only
      rw [integral_exp_mul_sum_pi ρs t Y, Fintype.card_fin]
      calc (∫ a, Real.exp (t * Y a) ∂ρs) ^ M ≤ (1 + t ^ 2 * K) ^ M :=
            pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hle M
        _ ≤ Real.exp (t ^ 2 * K) ^ M := by
            gcongr
            linarith [Real.add_one_le_exp (t ^ 2 * K)]
        _ = Real.exp (M * (K * t ^ 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  /-- Step 3: `e^{u|S|} ≤ e^{uS} + e^{−uS}`, so `∫ e^{u|S|} dρ*^{⊗M} ≤ 2 e^{K}`. -/
  have hu' : |-u| ≤ 1 := by rwa [abs_neg]
  obtain ⟨hintp, hlep⟩ := hmgf u hu1
  obtain ⟨hintm, hlem⟩ := hmgf (-u) hu'
  have hpt : ∀ θ : Fin M → ℝ × Z,
      Real.exp (u * |S θ|) ≤ Real.exp (u * S θ) + Real.exp (-u * S θ) := by
    intro θ
    have := Real.exp_abs_le (u * S θ)
    rw [abs_mul, abs_of_pos hu0] at this
    rw [neg_mul]
    exact this
  have hhm : Measurable fun θ : Fin M → ℝ × Z => u * |S θ| := hSm.abs.const_mul u
  have hexph : Integrable (fun θ : Fin M → ℝ × Z => Real.exp (u * |S θ|))
      (Measure.pi fun _ : Fin M => ρs) :=
    (hintp.add hintm).mono' hhm.exp.aestronglyMeasurable (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt θ)
  have hZ : ∫ θ, Real.exp (u * |S θ|) ∂(Measure.pi fun _ : Fin M => ρs) ≤ 2 * Real.exp K := by
    calc ∫ θ, Real.exp (u * |S θ|) ∂(Measure.pi fun _ : Fin M => ρs)
        ≤ ∫ θ, Real.exp (u * S θ) + Real.exp (-u * S θ) ∂(Measure.pi fun _ : Fin M => ρs) :=
          integral_mono hexph (hintp.add hintm) hpt
      _ = ∫ θ, Real.exp (u * S θ) ∂(Measure.pi fun _ : Fin M => ρs) +
          ∫ θ, Real.exp (-u * S θ) ∂(Measure.pi fun _ : Fin M => ρs) := integral_add hintp hintm
      _ ≤ Real.exp (M * (K * u ^ 2)) + Real.exp (M * (K * (-u) ^ 2)) := add_le_add hlep hlem
      _ = 2 * Real.exp K := by
          rw [neg_sq, ← mul_assoc, mul_comm (M : ℝ) K, mul_assoc, hMu, mul_one]; ring
  /-- Step 4: Donsker–Varadhan on `Θ^M`: `∫ u|S| dπ_M ≤ KL(π_M‖ρ*^{⊗M}) + log 2 + K`. -/
  have hkl : klDiv (particleGibbs Φ P f lam β ν₀ M) (Measure.pi fun _ : Fin M => ρs) ≠ ⊤ :=
    (particleFreeEnergy_sub_eq Φ P f ν₀ hlam hβ ρs hρs hmin (particleGibbs Φ P f lam β ν₀ M)
      (klDiv_particleGibbs_ne_top Φ P f ν₀ hβ)).1
  have hh0 : ∀ θ : Fin M → ℝ × Z, 0 ≤ u * |S θ| := fun θ => by positivity
  have hhint : Integrable (fun θ : Fin M → ℝ × Z => u * |S θ|) (particleGibbs Φ P f lam β ν₀ M) :=
    integrable_of_klDiv_ne_top hkl hhm hh0 hexph
  have hdv := integral_le_toReal_klDiv_add_log_integral_exp hkl hhint hexph
  have hlog : Real.log (∫ θ, Real.exp (u * |S θ|) ∂(Measure.pi fun _ : Fin M => ρs)) ≤
      Real.log 2 + K := by
    calc Real.log (∫ θ, Real.exp (u * |S θ|) ∂(Measure.pi fun _ : Fin M => ρs))
        ≤ Real.log (2 * Real.exp K) := Real.log_le_log (integral_exp_pos hexph) hZ
      _ = Real.log 2 + K := by rw [Real.log_mul two_ne_zero (Real.exp_pos K).ne', Real.log_exp]
  /-- Step 5: `|X̄ − m| = u · (u |S|)` since `u² = 1/M`; conclude. -/
  have hfin : ∀ θ : Fin M → ℝ × Z,
      |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - m| = u * (u * |S θ|) := by
    intro θ
    rw [hXbar, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / M), ← mul_assoc]
    congr 1
    rw [hu_def, div_mul_div_comm, one_mul, Real.mul_self_sqrt hMpos.le]
  simp_rw [hfin]
  rw [integral_const_mul, div_eq_mul_inv, mul_comm, ← one_div, ← hu_def]
  unfold productMinimizer
  gcongr
  linarith

/-- **Proposition 14.4 with the explicit constant** `C_g = A/(2β) + log 2 + K_g`,
`A = min(‖f‖²/λ², ‖f‖²/(4λ)) + β/λ`. -/
@[blueprint "cor:static-chaos-test-function-explicit"
  (statement := /-- Under the hypotheses of Proposition~\ref{prop:static-chaos-test-function},
    with $A=\min\{\|f\|^2/\lambda^2,\|f\|^2/(4\lambda)\}+\beta/\lambda$,
    $\E_{\pi_M}|\bar X-m|\le C_g/\sqrt M$ with $C_g=A/(2\beta)+\log2+K_g$. -/)]
theorem integral_abs_avg_sub_le_of_isMinimizer_explicit [NeZero M] {g : Z → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - ∫ q, q.1 * g q.2 ∂ρs|
        ∂particleGibbs Φ P f lam β ν₀ M ≤
      ((min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) + Real.log 2 +
        ∫ p, (p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs) ^ 2 *
          Real.exp |p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs| ∂ρs) / √M := by
  refine (integral_abs_avg_sub_le_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin hg hC).trans ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have h := (static_chaos_explicit Φ P f ν₀ hlam hβ ρs hρs hmin (M := M)).1
  gcongr

/-- **Proposition 14.4 with a constant depending only on `C, ‖f‖, λ, β`:**
`𝔼_{π_M}|X̄ − m| ≤ C_g/√M` with
`C_g = A/(2β) + log 2 + 4 exp(2C(‖f‖/λ + √(2β/(πλ)))) exp((2C + ‖f‖/β)² (β/λ)/2)`. -/
@[blueprint "cor:static-chaos-test-function-constant"
  (statement := /-- Under the hypotheses of Proposition~\ref{prop:static-chaos-test-function},
    $\E_{\pi_M}|\bar X-m|\le C_g/\sqrt M$ with the explicit constant
    $C_g=\frac A{2\beta}+\log2+4\exp\bigl(2C(\|f\|/\lambda+\sqrt{2\beta/(\pi\lambda)})\bigr)
    \exp\bigl(\tfrac\beta{2\lambda}(2C+\|f\|/\beta)^2\bigr)$, which depends only on
    $C,\|f\|,\lambda,\beta$. -/)]
theorem integral_abs_avg_sub_le_of_isMinimizer_constant [NeZero M] {g : Z → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - ∫ q, q.1 * g q.2 ∂ρs|
        ∂particleGibbs Φ P f lam β ν₀ M ≤
      ((min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) + Real.log 2 +
        4 * Real.exp (2 * (C * (‖f‖ / lam + √(2 * β / (π * lam))))) *
          Real.exp ((2 * C + ‖f‖ / β) ^ 2 * (β / lam) / 2)) / √M := by
  refine (integral_abs_avg_sub_le_of_isMinimizer_explicit Φ P f ν₀ hlam hβ ρs hρs hmin hg
    hC).trans ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have h := integral_sq_mul_exp_abs_le_of_isMinimizer Φ P f ν₀ hlam hβ ρs hρs hmin hg hC
  gcongr

end TestFunction

/-! ## Exchangeability of the particle Gibbs measure (Section 4) -/

section Exchangeable

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) {M : ℕ}

/-- The empirical particle measure is invariant under permutations of the particles. -/
theorem particleMeasure_comp_perm (θ : Fin M → ℝ × Z) (σ : Equiv.Perm (Fin M)) :
    particleMeasure (θ ∘ σ) = particleMeasure θ := by
  unfold particleMeasure
  congr 1
  exact Equiv.sum_comp σ fun ℓ => Measure.dirac (θ ℓ)

/-- The particle risk is a symmetric function of the particles. -/
theorem particleRisk_comp_perm (f : X → ℝ) (θ : Fin M → ℝ × Z) (σ : Equiv.Perm (Fin M)) :
    particleRisk Φ P f (θ ∘ σ) = particleRisk Φ P f θ := by
  unfold particleRisk
  rw [particleMeasure_comp_perm]

variable [IsProbabilityMeasure P] (f : Lp ℝ 2 P) {lam β : ℝ} (ν₀ : Measure Z)
  [IsProbabilityMeasure ν₀]

/-- **`lem:particle-gibbs-exchangeable`.** The particle Gibbs measure is exchangeable: it is
invariant under every permutation `σ` of the particles, `(θ ↦ θ ∘ σ)_* π_M = π_M`, because
`μ_U^{⊗M}` is permutation invariant and `L(ρ_θ)` is symmetric. -/
@[blueprint "lem:particle-gibbs-exchangeable"
  (statement := /-- For every permutation $\sigma$ of $\{1,\dots,M\}$, the image of $\pi_M$ under
    $\theta\mapsto\theta\circ\sigma$ is $\pi_M$: $\mu_U^{\otimes M}$ is permutation invariant and
    $L(\rho_{\theta\circ\sigma})=L(\rho_\theta)$. In particular all one-particle marginals of
    $\pi_M$ coincide. -/)]
theorem particleGibbs_map_comp_perm (σ : Equiv.Perm (Fin M)) :
    (particleGibbs Φ P f lam β ν₀ M).map (fun θ => θ ∘ σ) = particleGibbs Φ P f lam β ν₀ M := by
  have hT : Measurable fun θ : Fin M → ℝ × Z => θ ∘ σ :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)
  have hpi : (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀).map (fun θ => θ ∘ σ) =
      Measure.pi fun _ : Fin M => gibbsRef lam β ν₀ :=
    Measure.pi_map_comp_perm (gibbsRef lam β ν₀) σ
  unfold particleGibbs gibbs
  rw [Measure.map_smul]
  have hD : Measurable fun θ : Fin M → ℝ × Z =>
      ENNReal.ofReal (Real.exp (-(M * particleRisk Φ P f θ) / β)) :=
    ((((measurable_particleRisk Φ P f).const_mul _).neg.div_const β).exp).ennreal_ofReal
  have hDσ : ∀ θ : Fin M → ℝ × Z,
      ENNReal.ofReal (Real.exp (-(M * particleRisk Φ P f (θ ∘ σ)) / β)) =
        ENNReal.ofReal (Real.exp (-(M * particleRisk Φ P f θ) / β)) := by
    intro θ
    rw [particleRisk_comp_perm]
  rw [Measure.map_withDensity_of_map_eq hT hpi hD hDσ]

/-- All one-particle marginals of the particle Gibbs measure coincide. -/
theorem particleGibbs_map_eval_eq [NeZero M] (ℓ : Fin M) :
    (particleGibbs Φ P f lam β ν₀ M).map (fun θ => θ ℓ) =
      (particleGibbs Φ P f lam β ν₀ M).map (fun θ => θ 0) := by
  set σ : Equiv.Perm (Fin M) := Equiv.swap 0 ℓ with hσ_def
  have hT : Measurable fun θ : Fin M → ℝ × Z => θ ∘ σ :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)
  have h : (fun θ : Fin M → ℝ × Z => θ ℓ) = (fun θ : Fin M → ℝ × Z => θ 0) ∘ fun θ => θ ∘ σ := by
    funext θ
    simp [hσ_def, Function.comp, Equiv.swap_apply_left]
  rw [h, ← Measure.map_map (measurable_pi_apply 0) hT, particleGibbs_map_comp_perm]

end Exchangeable

/-! ## The one-particle marginal (Corollary 14.3) -/

section Marginal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}
  (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hβ in
/-- **Corollary 14.3 (`lem:static-chaos-marginal`), the one-particle marginal.** For a standard
Borel hidden space `Z`, every one-particle marginal `π_M^{(ℓ)}` of `π_M` satisfies
`KL(π_M^{(ℓ)}‖ρ*) ≤ KL(π_M‖ρ*^{⊗M})/M` (superadditivity of the relative entropy and
exchangeability). -/
@[blueprint "lem:static-chaos-marginal"
  (statement := /-- Let $Z$ be standard Borel. For every $\ell$, the one-particle marginal
    $\pi_M^{(\ell)}$ of $\pi_M$ satisfies
    $M\,\KL(\pi_M^{(\ell)}\|\rho^*)=\sum_{\ell'}\KL(\pi_M^{(\ell')}\|\rho^*)
    \le\KL(\pi_M\|\rho^{*\otimes M})$, by exchangeability and the superadditivity
    $\KL(\mu\|\nu^{\otimes M})\ge\sum_\ell\KL(\mu^{(\ell)}\|\nu)$. -/)]
theorem klDiv_map_eval_particleGibbs_le [NeZero M] (ℓ : Fin M) :
    klDiv ((particleGibbs Φ P f lam β ν₀ M).map fun θ => θ ℓ) ρs ≤
      klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M) / M := by
  haveI := isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  haveI : Nonempty Z := nonempty_of_isProbabilityMeasure ν₀
  have hsum := sum_klDiv_map_eval_le_klDiv_pi ρs M (particleGibbs Φ P f lam β ν₀ M)
  simp_rw [particleGibbs_map_eval_eq Φ P f ν₀] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [particleGibbs_map_eval_eq Φ P f ν₀ ℓ]
  unfold productMinimizer
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast NeZero.ne M))
    (Or.inl (ENNReal.natCast_ne_top M)), mul_comm]
  exact hsum

include hlam hβ hρs hmin in
/-- **Corollary 14.3 with the explicit constant.** `KL(π_M^{(ℓ)}‖ρ*) ≤ A/(2βM)`,
`A = min(‖f‖²/λ², ‖f‖²/(4λ)) + β/λ`. -/
@[blueprint "cor:static-chaos-marginal-explicit"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:static-chaos} with $Z$ standard
    Borel, $\KL(\pi_M^{(\ell)}\|\rho^*)\le\frac{A}{2\beta M}$ for every $\ell$. -/)]
theorem toReal_klDiv_map_eval_particleGibbs_le [NeZero M] (ℓ : Fin M) :
    (klDiv ((particleGibbs Φ P f lam β ν₀ M).map fun θ => θ ℓ) ρs).toReal ≤
      (min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) / M := by
  haveI := isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hkl : klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M) ≠ ⊤ :=
    (particleFreeEnergy_sub_eq Φ P f ν₀ hlam hβ ρs hρs hmin _
      (klDiv_particleGibbs_ne_top Φ P f ν₀ hβ)).1
  have h1 := klDiv_map_eval_particleGibbs_le Φ P f ν₀ hβ ρs (lam := lam) (M := M) ℓ
  have h2 := (static_chaos_explicit Φ P f ν₀ hlam hβ ρs hρs hmin (M := M)).1
  have h3 : klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M) / M ≠ ⊤ :=
    ENNReal.div_ne_top hkl (by exact_mod_cast NeZero.ne M)
  calc (klDiv ((particleGibbs Φ P f lam β ν₀ M).map fun θ => θ ℓ) ρs).toReal
      ≤ (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M) / M).toReal :=
        ENNReal.toReal_mono h3 h1
    _ = (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal / M := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
    _ ≤ (min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) / M := by
        gcongr

end Marginal

/-! ## The third stage of the order of limits (Theorem 14.5) -/

section OrderOfLimits

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}
  (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')

omit [IsProbabilityMeasure P] in
/-- The test statistic `|X̄(θ) − m| = |(1/M) ∑_ℓ a_ℓ g(z_ℓ) − m|` is measurable in `θ`. -/
theorem measurable_abs_avg_sub {g : Z → ℝ} (hg : Measurable g) (m : ℝ) :
    Measurable fun θ : Fin M → ℝ × Z => |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - m| :=
  ((Finset.measurable_sum _ fun ℓ _ => (measurable_fst.comp (measurable_pi_apply ℓ)).mul
    (hg.comp (measurable_snd.comp (measurable_pi_apply ℓ)))).const_mul _).sub_const m |>.abs

omit [IsProbabilityMeasure P] [MeasurableSpace Z] in
/-- The bound `|X̄(θ) − m| ≤ C (1/M) ∑_ℓ |a_ℓ| + |m|`. -/
theorem abs_avg_sub_le {g : Z → ℝ} {C : ℝ} (hC : ∀ z, |g z| ≤ C) (m : ℝ) (θ : Fin M → ℝ × Z) :
    |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - m| ≤ C * ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1|) + |m| := by
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), mul_left_comm]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  gcongr with ℓ
  rw [abs_mul, mul_comm]
  gcongr
  exact hC _

include hlam hβ hρs hmin

/-- **Theorem 14.5 (`thm:static-chaos-order`), the third stage of the order of limits with
`t → ∞` first.** Let `(μ_t)` be ergodic to `π_M` (hypothesis (E)): `μ_t → π_M` in total
variation with uniformly bounded mean squared amplitude. Then for bounded measurable `g`,
`limsup_{t→∞} 𝔼_{μ_t} |∫ g dΠρ_θ − ∫ g dΠρ*| ≤ C_g/√M`, in the form: for every `ε > 0`,
eventually in `t`, `𝔼_{μ_t} |X̄ − m| ≤ C_g/√M + ε`, with `C_g = A/(2β) + log 2 + K_g` as in
Proposition 14.4.  (Truncate at level `T`, use total-variation convergence for the truncated
statistic and Chebyshev, `𝔼[h − h ∧ T] ≤ 𝔼 h²/T`, for the tail.) -/
@[blueprint "thm:static-chaos-order"
  (statement := /-- Assume (E): $\|\mu_t-\pi_M\|_{\TV}\to0$ and
    $\sup_t\int\frac1M\sum_\ell a_\ell^2\dd\mu_t\le Q<\infty$. Then for every bounded measurable
    $g$, with $\bar X(\theta)=\int g\dd\Pi\rho_\theta$, $m=\int g\dd\Pi\rho^*$ and $C_g$ as in
    Proposition~\ref{prop:static-chaos-test-function},
    \[
      \limsup_{t\to\infty}\E_{\mu_t}\bigl|\bar X-m\bigr|\le\frac{C_g}{\sqrt M},
    \]
    hence $\limsup_{M\to\infty}\limsup_{t\to\infty}\E\bigl|\int g\dd\Pi\rho^{M}_t
    -\int g\dd\Pi\rho^*\bigr|=0$. (Truncation: $h\wedge T$ converges by total variation,
    and $\E_{\mu_t}[h-h\wedge T]\le\E_{\mu_t}h^2/T\le(2C^2Q+2m^2)/T$ uniformly in $t$.) -/)]
theorem eventually_integral_abs_avg_sub_le_of_isErgodic [NeZero M]
    {μt : ℝ → Measure (Fin M → ℝ × Z)}
    (hμt : IsErgodicToParticleGibbs μt (particleGibbs Φ P f lam β ν₀ M))
    {g : Z → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - ∫ q, q.1 * g q.2 ∂ρs| ∂μt t ≤
      ((min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) + Real.log 2 +
        ∫ p, (p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs) ^ 2 *
          Real.exp |p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs| ∂ρs) / √M + ε := by
  obtain ⟨hprob, htv, Q, hQ⟩ := hμt
  haveI := isProbabilityMeasure_particleGibbs Φ P f ν₀ (lam := lam) (M := M) hβ
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  /-- Step 0: notation: `m`, the statistic `h(θ) = |X̄(θ) − m|`, its bound `C S(θ) + |m|` with
  `S(θ) = (1/M) ∑_ℓ |a_ℓ|`, the bound `B` of Proposition 14.4 and the second-moment bound
  `Q₂ = 2 C² Q + 2 m²` of `h`. -/
  set m : ℝ := ∫ q, q.1 * g q.2 ∂ρs with hm_def
  set h : (Fin M → ℝ × Z) → ℝ := fun θ => |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - m|
    with hh_def
  have hhm : Measurable h := measurable_abs_avg_sub hg m
  have hh0 : ∀ θ, 0 ≤ h θ := fun θ => abs_nonneg _
  have hhb : ∀ θ, h θ ≤ C * ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1|) + |m| := fun θ => abs_avg_sub_le hC m θ
  have hhsq : ∀ θ, h θ ^ 2 ≤ 2 * C ^ 2 * ((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2) + 2 * m ^ 2 := by
    intro θ
    have h1 := hhb θ
    have h2 := sq_avg_abs_le_avg_sq θ
    have h3 : 0 ≤ (1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1| := by positivity
    have h4 : h θ ^ 2 ≤ (C * ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1|) + |m|) ^ 2 :=
      pow_le_pow_left₀ (hh0 θ) h1 2
    nlinarith [sq_nonneg (C * ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1|) - |m|), sq_abs m,
      mul_nonneg hC0 hC0]
  set B : ℝ := ((min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) + Real.log 2 +
    ∫ p, (p.1 * g p.2 - m) ^ 2 * Real.exp |p.1 * g p.2 - m| ∂ρs) / √M with hB_def
  have hB : ∫ θ, h θ ∂particleGibbs Φ P f lam β ν₀ M ≤ B :=
    integral_abs_avg_sub_le_of_isMinimizer_explicit Φ P f ν₀ hlam hβ ρs hρs hmin hg hC
  have hQ0 : 0 ≤ Q := le_trans (integral_nonneg fun θ => by positivity) (hQ 0).2
  set Q₂ : ℝ := 2 * C ^ 2 * Q + 2 * m ^ 2 with hQ₂_def
  have hQ₂0 : 0 ≤ Q₂ := by positivity
  /-- Step 1: the truncation level `T` with `Q₂/T ≤ ε/2`. -/
  set T : ℝ := (2 * Q₂ + 1) / ε with hT_def
  have hT : 0 < T := div_pos (by linarith) hε
  have hTail : Q₂ / T ≤ ε / 2 := by
    rw [hT_def, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  /-- Step 2: integrability of `h`, `h²` and `h ∧ T` under each `μ_t` and under `π_M`. -/
  have hsumabs : ∀ θ : Fin M → ℝ × Z, ∑ ℓ, |(θ ℓ).1| ≤ M + ∑ ℓ, (θ ℓ).1 ^ 2 := by
    intro θ
    calc ∑ ℓ, |(θ ℓ).1| ≤ ∑ ℓ, (1 + (θ ℓ).1 ^ 2) :=
          Finset.sum_le_sum fun ℓ _ => by
            nlinarith [sq_abs (θ ℓ).1, abs_nonneg (θ ℓ).1, sq_nonneg (|(θ ℓ).1| - 1)]
      _ = M + ∑ ℓ, (θ ℓ).1 ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  have hM0 : (0 : ℝ) ≤ 1 / M := by positivity
  have hQi : ∀ t, Integrable (fun θ : Fin M → ℝ × Z => ∑ ℓ, (θ ℓ).1 ^ 2) (μt t) :=
    fun t => (hQ t).1
  have hint_t : ∀ t, Integrable h (μt t) := by
    intro t
    haveI := hprob t
    have hdom : Integrable (fun θ : Fin M → ℝ × Z =>
        C * ((1 / M : ℝ) * (M + ∑ ℓ, (θ ℓ).1 ^ 2)) + |m|) (μt t) :=
      (Integrable.const_mul (Integrable.const_mul ((integrable_const _).add (hQi t)) (1 / M : ℝ))
        C).add (integrable_const _)
    refine hdom.mono' hhm.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 θ)]
    refine (hhb θ).trans (add_le_add ?_ le_rfl)
    gcongr
    exact hsumabs θ
  have hint_t2 : ∀ t, Integrable (fun θ => h θ ^ 2) (μt t) := by
    intro t
    haveI := hprob t
    have hdom : Integrable (fun θ : Fin M → ℝ × Z =>
        2 * C ^ 2 * ((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2) + 2 * m ^ 2) (μt t) :=
      (Integrable.const_mul (Integrable.const_mul (hQi t) (1 / M : ℝ)) (2 * C ^ 2)).add
        (integrable_const _)
    refine hdom.mono' (hhm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hhsq θ
  have hminT : ∀ θ, |min (h θ) T| ≤ T := fun θ => by
    rw [abs_of_nonneg (le_min (hh0 θ) hT.le)]
    exact min_le_right _ _
  have hint_T : ∀ t, Integrable (fun θ => min (h θ) T) (μt t) := fun t => by
    haveI := hprob t
    exact Integrable.of_bound (hhm.min measurable_const).aestronglyMeasurable T
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hminT θ)
  have hint_Tπ : Integrable (fun θ => min (h θ) T) (particleGibbs Φ P f lam β ν₀ M) :=
    Integrable.of_bound (hhm.min measurable_const).aestronglyMeasurable T
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hminT θ)
  have hint_π : Integrable h (particleGibbs Φ P f lam β ν₀ M) := by
    have hkl := klDiv_particleGibbs_ne_top Φ P f ν₀ (lam := lam) (M := M) hβ
    have hsum : Integrable (fun θ : Fin M → ℝ × Z => ∑ ℓ, |(θ ℓ).1|)
        (particleGibbs Φ P f lam β ν₀ M) :=
      integrable_finsetSum _ fun ℓ _ =>
        (integrable_eval_fst_of_klDiv_ne_top ν₀ hlam hβ _ hkl ℓ).abs
    have hdom : Integrable (fun θ : Fin M → ℝ × Z =>
        C * ((1 / M : ℝ) * ∑ ℓ, |(θ ℓ).1|) + |m|) (particleGibbs Φ P f lam β ν₀ M) :=
      (Integrable.const_mul (Integrable.const_mul hsum (1 / M : ℝ)) C).add (integrable_const _)
    refine hdom.mono' hhm.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 θ)]
    exact hhb θ
  /-- Step 3: the tail bound `∫ h dμ_t ≤ ∫ h ∧ T dμ_t + Q₂/T` (Chebyshev: `h − h ∧ T ≤ h²/T`). -/
  have hcut : ∀ θ, h θ - min (h θ) T ≤ h θ ^ 2 / T := by
    intro θ
    rcases le_total (h θ) T with hle | hle
    · rw [min_eq_left hle, sub_self]
      positivity
    · rw [min_eq_right hle, le_div_iff₀ hT]
      nlinarith [sq_nonneg (h θ - T), hh0 θ]
  have hstep3 : ∀ t, ∫ θ, h θ ∂μt t ≤ ∫ θ, min (h θ) T ∂μt t + Q₂ / T := by
    intro t
    haveI := hprob t
    have h1 : ∫ θ, h θ ∂μt t - ∫ θ, min (h θ) T ∂μt t = ∫ θ, (h θ - min (h θ) T) ∂μt t :=
      (integral_sub (hint_t t) (hint_T t)).symm
    have h2 : ∫ θ, (h θ - min (h θ) T) ∂μt t ≤ ∫ θ, h θ ^ 2 / T ∂μt t :=
      integral_mono ((hint_t t).sub (hint_T t)) ((hint_t2 t).div_const T) hcut
    have h3 : ∫ θ, h θ ^ 2 ∂μt t ≤ Q₂ := by
      have hdom : Integrable (fun θ : Fin M → ℝ × Z =>
          2 * C ^ 2 * ((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2) + 2 * m ^ 2) (μt t) :=
        (Integrable.const_mul (Integrable.const_mul (hQi t) (1 / M : ℝ)) (2 * C ^ 2)).add
          (integrable_const _)
      calc ∫ θ, h θ ^ 2 ∂μt t
          ≤ ∫ θ, (2 * C ^ 2 * ((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2) + 2 * m ^ 2) ∂μt t :=
            integral_mono (hint_t2 t) hdom hhsq
        _ = 2 * C ^ 2 * ∫ θ, (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2 ∂μt t + 2 * m ^ 2 := by
            rw [integral_add (Integrable.const_mul (Integrable.const_mul (hQi t) (1 / M : ℝ))
              (2 * C ^ 2)) (integrable_const _), integral_const_mul, integral_const]
            simp
        _ ≤ 2 * C ^ 2 * Q + 2 * m ^ 2 := by gcongr; exact (hQ t).2
    rw [integral_div] at h2
    have h4 : (∫ θ, h θ ^ 2 ∂μt t) / T ≤ Q₂ / T := div_le_div_of_nonneg_right h3 hT.le
    linarith
  /-- Step 4: total-variation convergence for the truncated statistic, and `∫ h ∧ T dπ_M ≤ B`. -/
  have hstep4 : ∀ t, ∫ θ, min (h θ) T ∂μt t ≤
      B + 2 * T * tvDist (μt t) (particleGibbs Φ P f lam β ν₀ M) := by
    intro t
    haveI := hprob t
    have h1 := abs_integral_sub_integral_le_tvDist (μ := μt t)
      (ν := particleGibbs Φ P f lam β ν₀ M) (hhm.min measurable_const) hminT
    have h2 : ∫ θ, min (h θ) T ∂particleGibbs Φ P f lam β ν₀ M ≤ B :=
      (integral_mono hint_Tπ hint_π fun θ => min_le_left _ _).trans hB
    linarith [(abs_le.mp h1).2]
  /-- Step 5: eventually `2 T ‖μ_t − π_M‖_TV ≤ ε/2`. -/
  have hev : ∀ᶠ t in atTop,
      tvDist (μt t) (particleGibbs Φ P f lam β ν₀ M) < ε / (4 * T) :=
    htv.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with t ht
  have h5 : 2 * T * tvDist (μt t) (particleGibbs Φ P f lam β ν₀ M) ≤ ε / 2 := by
    calc 2 * T * tvDist (μt t) (particleGibbs Φ P f lam β ν₀ M) ≤ 2 * T * (ε / (4 * T)) := by
          gcongr
      _ = ε / 2 := by field_simp; ring
  calc ∫ θ, h θ ∂μt t ≤ ∫ θ, min (h θ) T ∂μt t + Q₂ / T := hstep3 t
    _ ≤ B + 2 * T * tvDist (μt t) (particleGibbs Φ P f lam β ν₀ M) + Q₂ / T := by
        linarith [hstep4 t]
    _ ≤ B + ε / 2 + ε / 2 := by linarith
    _ = B + ε := by ring

end OrderOfLimits

end LeanTends2Ridgelet
