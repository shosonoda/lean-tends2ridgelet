import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature

/-!
# Particle measures: realization, hidden marginal, conditional mean amplitude

Section 2 (Notation) of the paper.  A particle is `θ = (a, z) ∈ Θ := ℝ × Z`, and a network is
a probability measure `ρ` on `Θ`.  This module defines

* the realization `F_ρ(x) = ∫ a φ_z(x) ρ(da dz)` (`realization`),
* the hidden marginal `ν_ρ = (Prod.snd)_* ρ` (`hiddenMarginal`),
* the conditional mean amplitude `m_ρ(z) = 𝔼_ρ[a ∣ z]` (`condMeanAmp`, through Mathlib's
  disintegration `Measure.condKernel` of `ρ` viewed on `Z × ℝ`),
* the coefficient measure `Πρ(dz) = ∫_ℝ a ρ(da dz)`, a signed measure on `Z` (`coeffMeasure`,
  the push-forward under `Prod.snd` of the vector measure `a ρ`),
* the empirical measure of finitely many particles (`particleMeasure`), with integration
  against it (`integral_particleMeasure`) and its coefficient measure
  (`coeffMeasure_particleMeasure_apply`);
* the integrability of the integrand `a φ_z(x)` and the bound `|F_ρ(x)| ≤ ∫ |a| dρ` for
  `a ∈ L¹(ρ)` (`integrable_fst_mul_feature`, `abs_realization_le`), and the finiteness
  instances for the hidden marginal and the particle measure.

The identity `Πρ = m_ρ ν_ρ` (disintegration) is a theorem of a later phase.  The vector-measure
API of `OperatorRidgelet.ToMathlib.VectorMeasureWithDensity` and `VectorMeasureMapDensity`
(integration against `μ.withDensityᵥ γ` and its push-forward) applies to `coeffMeasure`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The realization `F_ρ(x) = ∫ a φ_z(x) ρ(da dz)` of the particle measure `ρ` on `ℝ × Z`.
By the convention of the Bochner integral it is `0` at points where the integrand is not
integrable; the paper assumes `∫ |a| dρ < ∞`. -/
@[blueprint "def:realization"
  (statement := /-- For $\rho\in\calP(\Theta)$, $\Theta=\R\times Z$, with $\int|a|\dd\rho<\infty$
    the \emph{realization} is
    $F_\rho(x):=\int_\Theta a\,\varphi_z(x)\,\rho(\dd a\dd z)$, so that
    $|F_\rho(x)|\le\int|a|\dd\rho$. -/)]
noncomputable def realization (Φ : Feature X Z) (ρ : Measure (ℝ × Z)) : X → ℝ :=
  fun x => ∫ θ, θ.1 * Φ θ.2 x ∂ρ

/-- The hidden marginal `ν_ρ(dz) = ∫_ℝ ρ(da dz)`, the push-forward of `ρ` under `(a, z) ↦ z`. -/
@[blueprint "def:hidden-marginal"
  (statement := /-- The \emph{hidden marginal} of $\rho\in\calP(\Theta)$ is
    $\nu_\rho(\dd z):=\int_{\R}\rho(\dd a\dd z)$, the image of $\rho$ under $(a,z)\mapsto z$. -/)]
noncomputable def hiddenMarginal (ρ : Measure (ℝ × Z)) : Measure Z :=
  ρ.map Prod.snd

/-- The conditional mean amplitude `m_ρ(z) = 𝔼_ρ[a ∣ z]`, defined through the disintegration
`ρ = ν_ρ ⊗ κ` (Mathlib's `Measure.condKernel` of `ρ` viewed as a measure on `Z × ℝ`):
`m_ρ(z) = ∫ a κ(z, da)`.  It is determined `ν_ρ`-almost everywhere. -/
@[blueprint "def:conditional-mean-amplitude"
  (statement := /-- The \emph{conditional mean amplitude} of $\rho\in\calP(\Theta)$ is
    $m_\rho(z):=\E_\rho[a\mid z]$, defined $\nu_\rho$-a.e. through the disintegration
    $\rho(\dd a\dd z)=\nu_\rho(\dd z)\,\kappa(z,\dd a)$ as
    $m_\rho(z)=\int_{\R} a\,\kappa(z,\dd a)$. -/)]
noncomputable def condMeanAmp (ρ : Measure (ℝ × Z)) [IsFiniteMeasure ρ] : Z → ℝ :=
  fun z => ∫ a, a ∂((ρ.map Prod.swap).condKernel z)

/-- The coefficient measure `Πρ(dz) = ∫_ℝ a ρ(da dz)`: the signed measure on `Z` obtained by
pushing forward the vector measure `a ρ(da dz)` (`ρ.withDensityᵥ (·.1)`) under `(a, z) ↦ z`.
By disintegration, `Πρ = m_ρ ν_ρ` (a later theorem). -/
@[blueprint "def:coefficient-measure"
  (statement := /-- The \emph{coefficient measure} of $\rho\in\calP(\Theta)$ with
    $\int|a|\dd\rho<\infty$ is the signed measure
    $\Pi\rho(\dd z):=\int_{\R} a\,\rho(\dd a\dd z)$ on $Z$, i.e.
    $\Pi\rho(A)=\int_{\R\times A}a\,\dd\rho$; by disintegration $\Pi\rho=m_\rho\,\nu_\rho$. -/)]
noncomputable def coeffMeasure (ρ : Measure (ℝ × Z)) : SignedMeasure Z :=
  (ρ.withDensityᵥ fun θ => θ.1).map Prod.snd

/-- The empirical measure `(1/M) ∑_ℓ δ_{θ_ℓ}` of `M` particles `θ_ℓ = (a_ℓ, z_ℓ)`; its
realization is the finite-width network `F_θ` of the paper. -/
@[blueprint "def:particle-measure"
  (statement := /-- For particles $\theta=(\theta_\ell)_{\ell=1}^M\in\Theta^M$ the
    \emph{empirical particle measure} is $\rho_\theta:=\frac1M\sum_{\ell=1}^M\delta_{\theta_\ell}
    \in\calP(\Theta)$. -/)]
noncomputable def particleMeasure {M : ℕ} (θ : Fin M → ℝ × Z) : Measure (ℝ × Z) :=
  (M : ℝ≥0∞)⁻¹ • ∑ ℓ, Measure.dirac (θ ℓ)

/-! ### Bounds on the realization -/

/-- The integrand `a φ_z(x)` of the realization is `ρ`-integrable as soon as `a ∈ L¹(ρ)`,
since `|a φ_z(x)| ≤ |a|`. -/
@[blueprint "lem:integrable-fst-mul-feature"
  (statement := /-- If $\int|a|\dd\rho<\infty$ then, for every $x\in\calX$,
    $\theta\mapsto a\,\varphi_z(x)$ is $\rho$-integrable, since $|a\varphi_z(x)|\le|a|$. -/)]
theorem integrable_fst_mul_feature (Φ : Feature X Z) (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) (x : X) :
    Integrable (fun θ : ℝ × Z => θ.1 * Φ θ.2 x) ρ :=
  hfst.abs.mono'
    (measurable_fst.mul ((Φ.measurable_swap x).comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Φ.abs_apply_le_one _ _))

/-- **Boundedness of the realization.** If `a ∈ L¹(ρ)` then `|F_ρ(x)| ≤ ∫ |a| dρ` for every
`x`. -/
@[blueprint "lem:realization-bound"
  (statement := /-- If $\int|a|\dd\rho<\infty$ then the realization
    $F_\rho(x)=\int_\Theta a\,\varphi_z(x)\,\rho(\dd\theta)$ is a well-defined bounded function
    with $|F_\rho(x)|\le\int|a|\dd\rho$ for every $x\in\calX$. -/)]
theorem abs_realization_le (Φ : Feature X Z) (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) (x : X) :
    |realization Φ ρ x| ≤ ∫ θ, |θ.1| ∂ρ := by
  unfold realization
  refine abs_integral_le_integral_abs.trans
    (integral_mono (integrable_fst_mul_feature Φ ρ hfst x).abs hfst.abs fun θ => ?_)
  simp only [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Φ.abs_apply_le_one _ _)

/-! ### The hidden marginal of a probability measure -/

/-- The hidden marginal of a probability measure is a probability measure. -/
instance isProbabilityMeasure_hiddenMarginal (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (hiddenMarginal ρ) :=
  Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

/-! ### Integration against the empirical particle measure -/

section ParticleMeasure

variable {M : ℕ}

/-- The empirical particle measure as a finite sum of point masses. -/
theorem particleMeasure_eq_sum (θ : Fin M → ℝ × Z) :
    particleMeasure θ = ∑ ℓ, (M : ℝ≥0∞)⁻¹ • Measure.dirac (θ ℓ) := by
  simp [particleMeasure, Finset.smul_sum]

/-- `(1/M) δ_{θ_ℓ}` integrates every strongly measurable function. -/
theorem integrable_inv_smul_dirac {f : ℝ × Z → ℝ} (hf : StronglyMeasurable f)
    (θ : Fin M → ℝ × Z) (ℓ : Fin M) :
    Integrable f ((M : ℝ≥0∞)⁻¹ • Measure.dirac (θ ℓ)) := by
  have hM : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fin.pos ℓ).ne'
  exact (integrable_dirac' hf enorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr hM)

/-- Every strongly measurable function is integrable against the empirical particle measure. -/
theorem integrable_particleMeasure {f : ℝ × Z → ℝ} (hf : StronglyMeasurable f)
    (θ : Fin M → ℝ × Z) : Integrable f (particleMeasure θ) := by
  rw [particleMeasure_eq_sum]
  exact integrable_finsetSum_measure.mpr fun ℓ _ => integrable_inv_smul_dirac hf θ ℓ

/-- Integration against the empirical particle measure is the average over the particles. -/
theorem integral_particleMeasure {f : ℝ × Z → ℝ} (hf : StronglyMeasurable f)
    (θ : Fin M → ℝ × Z) : ∫ p, f p ∂(particleMeasure θ) = (1 / M) * ∑ ℓ, f (θ ℓ) := by
  rw [particleMeasure_eq_sum,
    integral_finsetSum_measure fun ℓ _ => integrable_inv_smul_dirac hf θ ℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_smul_measure, integral_dirac' f _ hf, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, one_div]

/-- The empirical particle measure is finite. -/
instance isFiniteMeasure_particleMeasure (θ : Fin M → ℝ × Z) :
    IsFiniteMeasure (particleMeasure θ) := by
  rw [particleMeasure_eq_sum]
  refine ⟨?_⟩
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.mpr fun ℓ _ => ?_
  have hM : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fin.pos ℓ).ne'
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hM)) (measure_lt_top _ _)

/-- The hidden marginal of a finite particle measure is finite. -/
instance isFiniteMeasure_hiddenMarginal (ρ : Measure (ℝ × Z)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (hiddenMarginal ρ) := by
  unfold hiddenMarginal; infer_instance

open Classical in
/-- The coefficient measure of the empirical particle measure: `Πρ_θ(A) = (1/M) ∑_{z_ℓ ∈ A} a_ℓ`. -/
theorem coeffMeasure_particleMeasure_apply (θ : Fin M → ℝ × Z) {A : Set Z}
    (hA : MeasurableSet A) :
    coeffMeasure (particleMeasure θ) A = (1 / M) * ∑ ℓ, if (θ ℓ).2 ∈ A then (θ ℓ).1 else 0 := by
  unfold coeffMeasure
  have hf : StronglyMeasurable fun p : ℝ × Z => p.1 := measurable_fst.stronglyMeasurable
  rw [VectorMeasure.map_apply _ measurable_snd hA,
    withDensityᵥ_apply (integrable_particleMeasure hf θ) (measurable_snd hA),
    ← integral_indicator (measurable_snd hA),
    integral_particleMeasure (hf.indicator (measurable_snd hA)) θ]
  simp only [Set.indicator_apply, Set.mem_preimage]

end ParticleMeasure

end LeanTends2Ridgelet
