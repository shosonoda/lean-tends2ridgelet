import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.DonskerVaradhan

/-!
# Tightness of the sublevel sets of the Kullback–Leibler divergence

For probability measures `ρ, μ` with `KL(ρ‖μ) < ∞`, a measurable set `A` and `t ≥ 0`, the
Donsker–Varadhan inequality with the test function `g = t 1_A` gives

`t ρ(A) ≤ KL(ρ‖μ) + log (1 + (e^t − 1) μ(A))`

(`mul_measureReal_le_toReal_klDiv_add_log`).  With `t = log(1 + 1/μ(A))` this is the bound
`ρ(A) ≤ [KL(ρ‖μ) + log 2] / log(1 + 1/μ(A))` of the paper.  Consequently, if `{μ}` is tight
(for instance on a Polish space), then every sublevel set `{ρ : KL(ρ‖μ) ≤ C}` of the relative
entropy is tight (`isTightMeasureSet_of_klDiv_le`): a compact `K` with `μ(Kᶜ) ≤ e^{−t}`,
`t = (C + log 2)/ε`, has `ρ(Kᶜ) ≤ ε` for every `ρ` in the sublevel set.

This material belongs upstream (Mathlib, `Mathlib/InformationTheory/KullbackLeibler` and
`Mathlib/MeasureTheory/Measure/Tight`).
-/

open MeasureTheory Real
open scoped ENNReal NNReal

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α} {ρ μ : Measure α}

/-- The Donsker–Varadhan inequality for the test function `t 1_A`:
`t ρ(A) ≤ KL(ρ‖μ) + log (1 + (e^t − 1) μ(A))`. -/
@[blueprint "lem:kl-set-bound"
  (statement := /-- Let $\rho,\mu$ be probability measures with $\KL(\rho\|\mu)<\infty$, let $A$
    be measurable and $t\ge0$. Then
    $t\,\rho(A)\le\KL(\rho\|\mu)+\log\bigl(1+(e^t-1)\mu(A)\bigr)$.
    (Donsker--Varadhan with $g=t\,\mathbf 1_A$, for which $\int e^g\dd\mu=1+(e^t-1)\mu(A)$.)
    With $t=\log(1+1/\mu(A))$ this is $\rho(A)\le[\KL(\rho\|\mu)+\log2]/\log(1+1/\mu(A))$. -/)]
theorem mul_measureReal_le_toReal_klDiv_add_log [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hkl : klDiv ρ μ ≠ ⊤) {A : Set α} (hA : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    t * ρ.real A ≤ (klDiv ρ μ).toReal + Real.log (1 + (Real.exp t - 1) * μ.real A) := by
  /-- Step 1: the bounded Donsker–Varadhan inequality for `g = t 1_A`, `|g| ≤ t`. -/
  have hgm : Measurable (A.indicator fun _ => t) := measurable_const.indicator hA
  have h := integral_le_toReal_klDiv_add_log_integral_exp_of_bound hkl hgm t fun x => by
    by_cases hx : x ∈ A <;> simp [hx, ht, abs_of_nonneg ht]
  /-- Step 2: `∫ g dρ = t ρ(A)` and `e^g = 1 + (e^t − 1) 1_A`, so
  `∫ e^g dμ = 1 + (e^t − 1) μ(A)`. -/
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm] at h
  have hexp : ∀ x, Real.exp (A.indicator (fun _ => t) x) =
      1 + (Real.exp t - 1) * A.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [hexp] at h
  rw [integral_add (integrable_const _) (((integrable_const _).indicator hA).const_mul _),
    integral_const_mul, integral_indicator_const _ hA] at h
  simpa using h

/-- **Tightness of the sublevel sets of the relative entropy.** If the reference probability
measure `μ` is tight, then for every `C` the set of probability measures `ρ` with
`KL(ρ‖μ) ≤ C` is tight. -/
@[blueprint "lem:kl-sublevel-tight"
  (statement := /-- Let $\mu$ be a probability measure on a Hausdorff space such that $\{\mu\}$ is
    tight (e.g. any probability measure on a Polish space), and let $C\in\R$. Then the sublevel
    set $\{\rho\in\calP:\KL(\rho\|\mu)\le C\}$ is tight. Indeed, given $\eps>0$ let
    $t:=(\max(C,0)+\log2)/\eps$ and let $K$ be compact with $\mu(K^c)\le e^{-t}$; by
    Lemma~\ref{lem:kl-set-bound}, $t\rho(K^c)\le C+\log(1+(e^t-1)e^{-t})\le C+\log2$, so
    $\rho(K^c)\le\eps$. -/)]
theorem isTightMeasureSet_of_klDiv_le [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    [IsProbabilityMeasure μ] (hμ : IsTightMeasureSet {μ}) (C : ℝ) :
    IsTightMeasureSet
      {ρ : Measure α | IsProbabilityMeasure ρ ∧ klDiv ρ μ ≤ ENNReal.ofReal C} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ ⊢
  intro ε hε
  /-- Step 1: the case `ε = ∞` is trivial; otherwise `ε' = ε.toReal > 0`. -/
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  /-- Step 2: `t = (max C 0 + log 2)/ε'` and a compact `K` with `μ(Kᶜ) ≤ e^{−t}`. -/
  set M : ℝ := max C 0 + Real.log 2 with hM_def
  have hM : 0 < M := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := le_max_right C 0
    linarith
  set t : ℝ := M / ε.toReal with ht_def
  have ht : 0 < t := by positivity
  obtain ⟨K, hK, hKμ⟩ :=
    hμ (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hμK : μ.real Kᶜ ≤ Real.exp (-t) := by
    have := hKμ μ (Set.mem_singleton μ)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le this
  refine ⟨K, hK, fun ρ hρ => ?_⟩
  obtain ⟨hρ, hρkl⟩ := hρ
  /-- Step 3: for `ρ` in the sublevel set, `t ρ(Kᶜ) ≤ C + log 2`, hence `ρ(Kᶜ) ≤ ε'`. -/
  have hkl : klDiv ρ μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρkl
  have hklC : (klDiv ρ μ).toReal ≤ max C 0 :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hρkl.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hbound := mul_measureReal_le_toReal_klDiv_add_log hkl hK.isClosed.measurableSet.compl ht.le
  have hlog : Real.log (1 + (Real.exp t - 1) * μ.real Kᶜ) ≤ Real.log 2 := by
    refine Real.log_le_log (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (by linarith [Real.one_le_exp ht.le]) measureReal_nonneg)) ?_
    have h1 : (Real.exp t - 1) * μ.real Kᶜ ≤ (Real.exp t - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left hμK (by linarith [Real.one_le_exp ht.le])
    have h2 : (Real.exp t - 1) * Real.exp (-t) ≤ 1 := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [Real.exp_pos (-t)]
    linarith
  have hρK : ρ.real Kᶜ ≤ ε.toReal := by
    have h3 : t * ρ.real Kᶜ ≤ M := by linarith
    rw [ht_def, div_mul_eq_mul_div, div_le_iff₀ hε'] at h3
    exact le_of_mul_le_mul_left h3 hM
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ Kᶜ), ← ENNReal.ofReal_toReal hεtop]
  exact ENNReal.ofReal_le_ofReal hρK

/-- On a Polish space every probability measure is tight, so the sublevel sets of the relative
entropy with respect to a probability measure are tight. -/
@[blueprint "lem:kl-sublevel-tight-polish"
  (statement := /-- Let $\mu$ be a probability measure on a Polish space and $C\in\R$. Then
    $\{\rho\in\calP:\KL(\rho\|\mu)\le C\}$ is tight (Lemma~\ref{lem:kl-sublevel-tight}, since
    $\{\mu\}$ is tight on a Polish space). -/)]
theorem isTightMeasureSet_of_klDiv_le_of_polishSpace [TopologicalSpace α] [PolishSpace α]
    [BorelSpace α] [IsProbabilityMeasure μ] (C : ℝ) :
    IsTightMeasureSet
      {ρ : Measure α | IsProbabilityMeasure ρ ∧ klDiv ρ μ ≤ ENNReal.ofReal C} :=
  isTightMeasureSet_of_klDiv_le isTightMeasureSet_singleton C

end InformationTheory
