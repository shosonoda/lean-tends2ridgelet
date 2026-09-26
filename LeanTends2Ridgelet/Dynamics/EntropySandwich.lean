import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Dynamics
import LeanTends2Ridgelet.Basic.Minimizer

/-!
# The entropy sandwich

Lemma `lem:entropy-sandwich` of the paper (Section 4): for `ρ ∈ 𝒟` and the minimizer `ρ*` of
the free energy,

* the proximal Gibbs measure `μ̂_ρ` is a probability measure in `𝒟`, and `KL(ρ‖μ̂_ρ) < ∞`;
* `β KL(ρ‖ρ*) ≤ ℱ(ρ) − ℱ(ρ*) ≤ β KL(ρ‖μ̂_ρ)`.

The left inequality is the strong convexity identity `lem:minimizer-strong-convexity`.  The
right one follows from the decomposition `ℱ(ρ') = L(ρ') − ∫ a s_ρ dρ' + β KL(ρ'‖μ̂_ρ) − β log Z_ρ`
(`lem:minimizer-decomposition` with `s = s_ρ`), valid for every `ρ' ∈ 𝒟`, and the convexity
`L(ρ') − ∫ a s_ρ dρ' ≥ L(ρ) − ∫ a s_ρ dρ` (`lem:minimizer-expansion`).
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- The analysis `s_ρ = S* r_ρ` of the residual is measurable. -/
theorem measurable_analysis_residualLp (ρ : Measure (ℝ × Z)) :
    Measurable (analysis Φ P (residualLp Φ P f ρ)) :=
  measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable

/-- The bound `|s_ρ| ≤ c_ρ = ‖r_ρ‖`. -/
theorem abs_analysis_residualLp_le (ρ : Measure (ℝ × Z)) (z : Z) :
    |analysis Φ P (residualLp Φ P f ρ) z| ≤ ‖residualLp Φ P f ρ‖ :=
  abs_analysis_le Φ P _ z

/-- The proximal Gibbs measure is a probability measure. -/
theorem isProbabilityMeasure_proximalGibbs (hβ : 0 < β) (ρ : Measure (ℝ × Z)) :
    IsProbabilityMeasure (proximalGibbs Φ P f lam β ν₀ ρ) :=
  isProbabilityMeasure_gibbs_linear ν₀ lam hβ (measurable_analysis_residualLp Φ P f ρ)
    (abs_analysis_residualLp_le Φ P f ρ)

/-- The proximal Gibbs measure lies in the domain: `KL(μ̂_ρ‖μ_U) < ∞`. -/
@[blueprint "lem:proximal-gibbs-domain"
  (statement := /-- For every $\rho$ with $\int|a|\dd\rho<\infty$ (in particular for
    $\rho\in\calD$), $\hat\mu_\rho\in\calD$. -/)]
theorem proximalGibbs_mem_domain (hβ : 0 < β) (ρ : Measure (ℝ × Z)) :
    proximalGibbs Φ P f lam β ν₀ ρ ∈ Domain lam β ν₀ :=
  ⟨isProbabilityMeasure_proximalGibbs Φ P f ν₀ hβ ρ,
    klDiv_gibbs_linear_ne_top ν₀ lam hβ (measurable_analysis_residualLp Φ P f ρ)
      (abs_analysis_residualLp_le Φ P f ρ)⟩

/-- **The decomposition of the free energy relative to the proximal Gibbs measure of `ρ`.**
For `ρ` with integrable amplitude and every `ρ' ∈ 𝒟`, `KL(ρ'‖μ̂_ρ) < ∞` and
`ℱ(ρ') = L(ρ') − ∫ a s_ρ dρ' + β KL(ρ'‖μ̂_ρ) − β log Z_ρ`. -/
@[blueprint "lem:proximal-decomposition"
  (statement := /-- For $\rho$ with $\int|a|\dd\rho<\infty$ and every $\rho'\in\calD$,
    $\KL(\rho'\|\hat\mu_\rho)<\infty$ and
    \[
      \calF(\rho')=G_\rho(\rho')+\beta\,\KL(\rho'\|\hat\mu_\rho)-\beta\log Z_\rho,\qquad
      G_\rho(\rho'):=L(\rho')-\int a\,s_\rho(z)\dd\rho' .
    \]
    (The chain rule
    $\KL(\rho'\|\mu_U)=\KL(\rho'\|\hat\mu_\rho)-\frac1\beta\int a\,s_\rho\dd\rho'
    +\log\frac{Z_U}{Z_\rho}$, legitimate since
    $\int|a s_\rho|\dd\rho'\le c_\rho\int|a|\dd\rho'<\infty$.) -/)]
theorem freeEnergy_eq_sub_add_klDiv_proximalGibbs (hlam : 0 < lam) (hβ : 0 < β)
    (ρ ρ' : Measure (ℝ × Z)) [IsProbabilityMeasure ρ'] (hρ' : klDiv ρ' (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ' (proximalGibbs Φ P f lam β ν₀ ρ) ≠ ⊤ ∧
      freeEnergy Φ P f lam β ν₀ ρ' =
        populationRisk Φ P f ρ' - ∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ' +
        β * (klDiv ρ' (proximalGibbs Φ P f lam β ν₀ ρ)).toReal -
        β * Real.log (∫ θ, Real.exp (-(θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2) / β)
          ∂gibbsRef lam β ν₀) :=
  freeEnergy_eq_sub_add_klDiv_gibbs ν₀ Φ P f hlam hβ (measurable_analysis_residualLp Φ P f ρ)
    (abs_analysis_residualLp_le Φ P f ρ) ρ' hρ'

/-- **Lemma `lem:entropy-sandwich`.** For `ρ ∈ 𝒟` and the minimizer `ρ*` of the free energy,
`KL(ρ‖μ̂_ρ) < ∞` and `β KL(ρ‖ρ*) ≤ ℱ(ρ) − ℱ(ρ*) ≤ β KL(ρ‖μ̂_ρ)`. -/
@[blueprint "lem:entropy-sandwich"
  (statement := /-- Assume (A3), (A4), (A5), $f\in L^2(P_X)$, and let $\rho^*$ be the minimizer of
    $\calF$ on $\calD$. For $\rho\in\calD$, $\KL(\rho\|\hat\mu_\rho)<\infty$ and
    \[
      \beta\,\KL(\rho\|\rho^*)\ \le\ \calF(\rho)-\calF(\rho^*)\ \le\ \beta\,\KL(\rho\|\hat\mu_\rho).
    \] -/)
  (proof := /-- The left inequality is the strong convexity identity
    (Lemma~\ref{lem:minimizer-strong-convexity}). For the right one, write the decomposition of
    Lemma~\ref{lem:proximal-decomposition} for $\rho'=\rho$ and $\rho'=\rho^*$; by the expansion
    of Lemma~\ref{lem:minimizer-expansion} around $\rho$,
    $G_\rho(\rho^*)-G_\rho(\rho)=\frac12\|F_{\rho^*}-F_\rho\|^2\ge0$, so
    $\calF(\rho)-\calF(\rho^*)=\beta\KL(\rho\|\hat\mu_\rho)-\beta\KL(\rho^*\|\hat\mu_\rho)
    -\frac12\|F_{\rho^*}-F_\rho\|^2\le\beta\KL(\rho\|\hat\mu_\rho)$. -/)]
theorem entropy_sandwich (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z))
    [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ (proximalGibbs Φ P f lam β ν₀ ρ) ≠ ⊤ ∧
      β * (klDiv ρ ρs).toReal ≤ freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρs ∧
      freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρs ≤
        β * (klDiv ρ (proximalGibbs Φ P f lam β ν₀ ρ)).toReal := by
  /-- Step 1: the left inequality is the strong convexity identity. -/
  obtain ⟨-, -, hleft⟩ := freeEnergy_sub_eq Φ P f ν₀ hlam hβ ρs hρs hmin ρ hρ
  /-- Step 2: the decomposition relative to `μ̂_ρ` at `ρ` and at `ρ*`. -/
  obtain ⟨hK, hF⟩ := freeEnergy_eq_sub_add_klDiv_proximalGibbs Φ P f ν₀ hlam hβ ρ ρ hρ
  obtain ⟨-, hFs⟩ := freeEnergy_eq_sub_add_klDiv_proximalGibbs Φ P f ν₀ hlam hβ ρ ρs hρs
  /-- Step 3: the convexity of `L` around `ρ`: `G_ρ(ρ*) ≥ G_ρ(ρ)`. -/
  have hexp := populationRisk_sub_eq Φ P f ρ ρs
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρs).1
  have hsq : 0 ≤ 1 / 2 * ‖realizationLp Φ P ρs - realizationLp Φ P ρ‖ ^ 2 := by positivity
  have hKs : 0 ≤ β * (klDiv ρs (proximalGibbs Φ P f lam β ν₀ ρ)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  exact ⟨hK, hleft, by linarith⟩

end LeanTends2Ridgelet
