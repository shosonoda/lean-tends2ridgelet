import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FreeEnergy

/-!
# The Gibbs variational principle

Lemma `lem:gibbs-variational` of the paper (Section 2), relative to a σ-finite reference
measure `μ` on `Θ` (the paper takes `μ` = Lebesgue measure; the project applies it with
`μ = μ_U`, a probability measure).  For `β > 0`, a measurable potential `W` with
`Z_W = ∫ e^{-W/β} dμ ∈ (0, ∞)`, and a probability measure `ρ ≪ μ` with `W ∈ L¹(ρ)`:

* the Gibbs measure `μ̂_W = Z_W⁻¹ e^{-W/β} μ` (`gibbs μ β W`) is Mathlib's exponential tilt
  `μ.tilted (-W/β)`, hence a probability measure with density `e^{-W/β}/Z_W` (`lem:gibbs-eq-tilted`,
  `lem:gibbs-isProbabilityMeasure`);
* `KL(ρ‖μ̂_W) < ∞` if and only if the relative entropy `Ent_μ(ρ) = ∫ log(dρ/dμ) dρ` is finite,
  and then `∫ W dρ + β Ent_μ(ρ) = β KL(ρ‖μ̂_W) − β log Z_W` (`lem:gibbs-variational`);
* consequently `∫ W dρ + β Ent_μ(ρ) ≥ −β log Z_W`, with equality if and only if `ρ = μ̂_W`
  (`lem:gibbs-variational-min`).

Here `Ent_μ(ρ)` is the Bochner integral `∫ llr ρ μ dρ` of the log-likelihood ratio, the paper's
`Ent(ρ) = ∫ p log p dθ`; the value `Ent_μ(ρ) = +∞` of the paper corresponds to
`¬ Integrable (llr ρ μ) ρ`, where Mathlib's Bochner integral is `0`, so the identity is stated
under integrability and completed by the finiteness equivalence.  Mathlib's `klDiv ρ μ` is
`Ent_μ(ρ) + μ(Θ) − ρ(Θ)`, which agrees with `Ent_μ(ρ)` only when `μ` is a probability measure;
the versions in terms of `klDiv ρ μ` are stated separately for probability `μ`
(`lem:gibbs-variational-prob`), which is the form used for `μ = μ_U`.
-/

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace LeanTends2Ridgelet

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {β : ℝ} {W : Θ → ℝ}

/-! ### The Gibbs measure as an exponential tilt -/

/-- The Gibbs measure is the exponential tilt of `μ` by `-W/β`:
`gibbs μ β W = μ.tilted (fun θ => -W θ / β)`, whenever `e^{-W/β} ∈ L¹(μ)`. -/
@[blueprint "lem:gibbs-eq-tilted"
  (statement := /-- If $\int e^{-W/\beta}\dd\mu<\infty$ then
    $\hat\mu_W=Z_W^{-1}e^{-W/\beta}\mu$ is the exponential tilt of $\mu$ by $-W/\beta$
    (Mathlib's `Measure.tilted`), i.e. the measure with density
    $e^{-W/\beta}/\int e^{-W/\beta}\dd\mu$ with respect to $\mu$. -/)]
theorem gibbs_eq_tilted (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    gibbs μ β W = μ.tilted fun θ => -W θ / β := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [gibbs]
  have hZ : 0 < ∫ θ, Real.exp (-W θ / β) ∂μ := integral_exp_pos hexp
  have hZ' : ENNReal.ofReal (∫ θ, Real.exp (-W θ / β) ∂μ) =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-W θ / β)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun _ => (Real.exp_pos _).le)
  unfold gibbs Measure.tilted
  rw [← hZ', ← ENNReal.ofReal_inv_of_pos hZ, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext θ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_eq_div]

/-- The Gibbs measure has density `e^{-W/β} / Z_W` with respect to `μ`. -/
@[blueprint "lem:gibbs-eq-withDensity"
  (statement := /-- If $\int e^{-W/\beta}\dd\mu<\infty$ then
    $\hat\mu_W(\dd\theta)=\dfrac{e^{-W(\theta)/\beta}}{\int e^{-W/\beta}\dd\mu}\,
    \mu(\dd\theta)$. -/)]
theorem gibbs_eq_withDensity (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    gibbs μ β W = μ.withDensity fun θ =>
      ENNReal.ofReal (Real.exp (-W θ / β) / ∫ θ, Real.exp (-W θ / β) ∂μ) := by
  rw [gibbs_eq_tilted hexp]
  rfl

/-- **The Gibbs measure is a probability measure** when `μ ≠ 0` and `Z_W < ∞`. -/
@[blueprint "lem:gibbs-isProbabilityMeasure"
  (statement := /-- If $\mu\ne0$ and $Z_W=\int e^{-W/\beta}\dd\mu<\infty$ then
    $\hat\mu_W$ is a probability measure. -/)]
theorem isProbabilityMeasure_gibbs [NeZero μ]
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    IsProbabilityMeasure (gibbs μ β W) := by
  rw [gibbs_eq_tilted hexp]
  exact isProbabilityMeasure_tilted hexp

/-- `μ̂_W ≪ μ`. -/
@[blueprint "lem:gibbs-absolutelyContinuous"
  (statement := /-- If $Z_W<\infty$ then $\hat\mu_W\ll\mu$. -/)]
theorem gibbs_absolutelyContinuous (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    gibbs μ β W ≪ μ := by
  rw [gibbs_eq_tilted hexp]
  exact tilted_absolutelyContinuous _ _

/-- `μ ≪ μ̂_W`: the Gibbs measure is equivalent to the reference measure. -/
@[blueprint "lem:absolutelyContinuous-gibbs"
  (statement := /-- If $Z_W<\infty$ then $\mu\ll\hat\mu_W$, so $\hat\mu_W$ and $\mu$ are
    equivalent. -/)]
theorem absolutelyContinuous_gibbs (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    μ ≪ gibbs μ β W := by
  rw [gibbs_eq_tilted hexp]
  exact absolutelyContinuous_tilted hexp

/-! ### The variational identity relative to a σ-finite reference measure -/

section SigmaFinite

variable [SigmaFinite μ] {ρ : Measure Θ} [IsProbabilityMeasure ρ]

omit [SigmaFinite μ] in
/-- A probability measure absolutely continuous with respect to `μ` forces `μ ≠ 0`. -/
theorem neZero_of_absolutelyContinuous (hac : ρ ≪ μ) : NeZero μ := by
  refine ⟨fun h => ?_⟩
  rw [h, Measure.absolutelyContinuous_zero_iff] at hac
  exact (IsProbabilityMeasure.ne_zero ρ) hac

/-- **Finiteness.** For `ρ ≪ μ` with `W ∈ L¹(ρ)`, `KL(ρ‖μ̂_W) < ∞` if and only if the relative
entropy `Ent_μ(ρ) = ∫ log(dρ/dμ) dρ` is finite (`llr ρ μ ∈ L¹(ρ)`). -/
@[blueprint "lem:gibbs-variational-finite"
  (statement := /-- Let $\mu$ be $\sigma$-finite, $\beta>0$, $W$ measurable with $Z_W<\infty$,
    and let $\rho\in\calP(\Theta)$ with $\rho\ll\mu$ and $\int|W|\dd\rho<\infty$. Then
    $\KL(\rho\|\hat\mu_W)<\infty$ if and only if
    $\Ent_\mu(\rho)=\int\log\frac{\dd\rho}{\dd\mu}\dd\rho$ is finite, i.e.
    $\log\frac{\dd\rho}{\dd\mu}\in L^1(\rho)$. -/)]
theorem klDiv_gibbs_ne_top_iff (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    klDiv ρ (gibbs μ β W) ≠ ⊤ ↔ Integrable (llr ρ μ) ρ := by
  rw [gibbs_eq_tilted hexp, klDiv_ne_top_iff]
  have hac' : ρ ≪ μ.tilted fun θ => -W θ / β := hac.trans (absolutelyContinuous_tilted hexp)
  have hf : Integrable (fun θ => -W θ / β) ρ := hW.neg.div_const β
  constructor
  · rintro ⟨-, hint⟩
    rw [integrable_congr (llr_tilted_right hac hexp)] at hint
    have h2 := hint.sub (hf.neg.add (integrable_const
      (Real.log (∫ θ, Real.exp (-W θ / β) ∂μ))))
    refine h2.congr (ae_of_all _ fun θ => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  · intro hint
    exact ⟨hac', integrable_llr_tilted_right hac hf hint hexp⟩

/-- **The Gibbs variational identity**, in the form `KL(ρ‖μ̂_W) = Ent_μ(ρ) + (1/β) ∫ W dρ + log Z_W`
for `ρ ≪ μ` with `W ∈ L¹(ρ)` and finite relative entropy. -/
@[blueprint "lem:gibbs-variational-kl"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-variational-finite}, if
    $\Ent_\mu(\rho)$ is finite then
    $\KL(\rho\|\hat\mu_W)=\Ent_\mu(\rho)+\frac1\beta\int W\dd\rho+\log Z_W$. -/)]
theorem toReal_klDiv_gibbs (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) (hint : Integrable (llr ρ μ) ρ) :
    (klDiv ρ (gibbs μ β W)).toReal =
      ∫ θ, llr ρ μ θ ∂ρ + 1 / β * ∫ θ, W θ ∂ρ + Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) := by
  haveI : NeZero μ := neZero_of_absolutelyContinuous hac
  haveI : IsProbabilityMeasure (gibbs μ β W) := isProbabilityMeasure_gibbs hexp
  have hac' : ρ ≪ gibbs μ β W := hac.trans (absolutelyContinuous_gibbs hexp)
  have hf : Integrable (fun θ => -W θ / β) ρ := hW.neg.div_const β
  /-- `KL(ρ‖μ̂_W) = ∫ llr ρ μ̂_W dρ` for probability measures, and Mathlib's computation of the
  log-likelihood ratio with respect to a tilted measure. -/
  rw [toReal_klDiv_of_measure_eq hac' (by simp), gibbs_eq_tilted hexp,
    integral_llr_tilted_right hac hf hexp hint, integral_div, integral_neg]
  ring

/-- **Lemma `lem:gibbs-variational`.** For `ρ ≪ μ` with `W ∈ L¹(ρ)` and finite relative
entropy, `∫ W dρ + β Ent_μ(ρ) = β KL(ρ‖μ̂_W) − β log Z_W`. -/
@[blueprint "lem:gibbs-variational"
  (statement := /-- Let $\mu$ be a $\sigma$-finite measure on $\Theta$, $\beta>0$,
    $W\colon\Theta\to\R$ measurable with $Z_W:=\int_\Theta e^{-W/\beta}\dd\mu<\infty$, and
    $\hat\mu_W(\dd\theta):=Z_W^{-1}e^{-W(\theta)/\beta}\mu(\dd\theta)$. If $\rho\in\calP(\Theta)$,
    $\rho\ll\mu$, $\int|W|\dd\rho<\infty$ and $\Ent_\mu(\rho)=\int\log\frac{\dd\rho}{\dd\mu}\dd\rho$
    is finite, then
    \[
      \int W\dd\rho+\beta\,\Ent_\mu(\rho)=\beta\,\KL(\rho\|\hat\mu_W)-\beta\log Z_W .
    \]
    (The paper takes $\mu$ to be Lebesgue measure; the case $\Ent_\mu(\rho)=+\infty$ is
    Lemma~\ref{lem:gibbs-variational-finite}.) -/)]
theorem gibbs_variational (hβ : 0 < β) (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) (hint : Integrable (llr ρ μ) ρ) :
    ∫ θ, W θ ∂ρ + β * ∫ θ, llr ρ μ θ ∂ρ =
      β * (klDiv ρ (gibbs μ β W)).toReal - β * Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) := by
  rw [toReal_klDiv_gibbs hac hW hexp hint]
  field_simp
  ring

/-- **Minimality of the Gibbs measure.** `∫ W dρ + β Ent_μ(ρ) ≥ −β log Z_W`. -/
@[blueprint "lem:gibbs-variational-min"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-variational},
    $\int W\dd\rho+\beta\,\Ent_\mu(\rho)\ge-\beta\log Z_W$, with equality if and only if
    $\rho=\hat\mu_W$ (Lemma~\ref{lem:gibbs-variational-min-iff}). -/)]
theorem neg_mul_log_le_integral_add_mul_integral_llr (hβ : 0 < β) (hac : ρ ≪ μ)
    (hW : Integrable W ρ) (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ)
    (hint : Integrable (llr ρ μ) ρ) :
    -β * Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) ≤ ∫ θ, W θ ∂ρ + β * ∫ θ, llr ρ μ θ ∂ρ := by
  rw [gibbs_variational hβ hac hW hexp hint]
  have h0 : 0 ≤ (klDiv ρ (gibbs μ β W)).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **Uniqueness of the minimizer.** Equality in `lem:gibbs-variational-min` holds if and only
if `ρ = μ̂_W`. -/
@[blueprint "lem:gibbs-variational-min-iff"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-variational},
    $\int W\dd\rho+\beta\,\Ent_\mu(\rho)=-\beta\log Z_W$ if and only if $\rho=\hat\mu_W$. -/)]
theorem integral_add_mul_integral_llr_eq_iff (hβ : 0 < β) (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) (hint : Integrable (llr ρ μ) ρ) :
    ∫ θ, W θ ∂ρ + β * ∫ θ, llr ρ μ θ ∂ρ = -β * Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) ↔
      ρ = gibbs μ β W := by
  haveI : NeZero μ := neZero_of_absolutelyContinuous hac
  haveI : IsProbabilityMeasure (gibbs μ β W) := isProbabilityMeasure_gibbs hexp
  rw [gibbs_variational hβ hac hW hexp hint]
  constructor
  · intro h
    have h0 : (klDiv ρ (gibbs μ β W)).toReal = 0 := by
      have : β * (klDiv ρ (gibbs μ β W)).toReal = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hβ.ne'
    have hne : klDiv ρ (gibbs μ β W) ≠ ⊤ := (klDiv_gibbs_ne_top_iff hac hW hexp).mpr hint
    exact klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hne)
  · intro h
    rw [h, klDiv_self]
    simp

end SigmaFinite

/-! ### The variational identity relative to a probability reference measure -/

section Probability

variable [IsProbabilityMeasure μ] {ρ : Measure Θ} [IsProbabilityMeasure ρ]

/-- For a probability reference measure `μ` and `ρ ≪ μ`, `KL(ρ‖μ̂_W) < ∞ ↔ KL(ρ‖μ) < ∞`. -/
@[blueprint "lem:gibbs-variational-finite-prob"
  (statement := /-- Let $\mu\in\calP(\Theta)$, $\beta>0$, $W$ measurable with $Z_W<\infty$, and
    $\rho\in\calP(\Theta)$ with $\rho\ll\mu$ and $\int|W|\dd\rho<\infty$. Then
    $\KL(\rho\|\hat\mu_W)<\infty$ if and only if $\KL(\rho\|\mu)<\infty$. -/)]
theorem klDiv_gibbs_ne_top_iff_klDiv_ne_top (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) :
    klDiv ρ (gibbs μ β W) ≠ ⊤ ↔ klDiv ρ μ ≠ ⊤ := by
  rw [klDiv_gibbs_ne_top_iff hac hW hexp, klDiv_ne_top_iff]
  exact ⟨fun h => ⟨hac, h⟩, fun h => h.2⟩

/-- **Lemma `lem:gibbs-variational` for a probability reference measure.** For `ρ ≪ μ` with
`W ∈ L¹(ρ)` and `KL(ρ‖μ) < ∞`,
`KL(ρ‖μ̂_W) = KL(ρ‖μ) + (1/β) ∫ W dρ + log Z_W`. -/
@[blueprint "lem:gibbs-variational-prob"
  (statement := /-- Let $\mu\in\calP(\Theta)$, $\beta>0$, $W$ measurable with $Z_W<\infty$, and
    $\rho\in\calP(\Theta)$ with $\rho\ll\mu$, $\int|W|\dd\rho<\infty$ and $\KL(\rho\|\mu)<\infty$.
    Then $\KL(\rho\|\hat\mu_W)=\KL(\rho\|\mu)+\frac1\beta\int W\dd\rho+\log Z_W$, i.e.
    $\int W\dd\rho+\beta\KL(\rho\|\mu)=\beta\KL(\rho\|\hat\mu_W)-\beta\log Z_W$. -/)]
theorem toReal_klDiv_gibbs_of_isProbabilityMeasure (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) (hkl : klDiv ρ μ ≠ ⊤) :
    (klDiv ρ (gibbs μ β W)).toReal =
      (klDiv ρ μ).toReal + 1 / β * ∫ θ, W θ ∂ρ + Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) := by
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  exact toReal_klDiv_gibbs hac hW hexp (klDiv_ne_top_iff.mp hkl).2

/-- **Minimality for a probability reference measure.**
`∫ W dρ + β KL(ρ‖μ) ≥ −β log Z_W`, with equality if and only if `ρ = μ̂_W`. -/
@[blueprint "lem:gibbs-variational-min-prob"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-variational-prob},
    $\int W\dd\rho+\beta\KL(\rho\|\mu)\ge-\beta\log Z_W$, with equality if and only if
    $\rho=\hat\mu_W$. -/)]
theorem gibbs_variational_min_of_isProbabilityMeasure (hβ : 0 < β) (hac : ρ ≪ μ)
    (hW : Integrable W ρ) (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ)
    (hkl : klDiv ρ μ ≠ ⊤) :
    -β * Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) ≤ ∫ θ, W θ ∂ρ + β * (klDiv ρ μ).toReal ∧
      (∫ θ, W θ ∂ρ + β * (klDiv ρ μ).toReal =
        -β * Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) ↔ ρ = gibbs μ β W) := by
  have hint : Integrable (llr ρ μ) ρ := (klDiv_ne_top_iff.mp hkl).2
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  exact ⟨neg_mul_log_le_integral_add_mul_integral_llr hβ hac hW hexp hint,
    integral_add_mul_integral_llr_eq_iff hβ hac hW hexp hint⟩

end Probability

end LeanTends2Ridgelet
