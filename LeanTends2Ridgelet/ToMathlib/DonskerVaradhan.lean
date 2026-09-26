import Mathlib
import Architect

/-!
# The Donsker–Varadhan inequality

For probability measures `ρ ≪ μ` with finite Kullback–Leibler divergence and a function `g`
with `∫ e^g dμ < ∞`, the Donsker–Varadhan (Gibbs variational) inequality reads
`∫ g dρ ≤ KL(ρ ‖ μ) + log ∫ e^g dμ`.

The proof is Gibbs' inequality `KL(ρ ‖ μ.tilted g) ≥ 0` for the exponentially tilted measure
`μ.tilted g = e^g μ / ∫ e^g dμ`, together with Mathlib's computation
`KL(ρ ‖ μ.tilted g) = KL(ρ ‖ μ) - ∫ g dρ + log ∫ e^g dμ` (`integral_llr_tilted_right`).

The Lebesgue-integral form for nonnegative `g` (`lintegral_ofReal_le_of_klDiv_ne_top`), obtained
by truncation `g ∧ n ↑ g` and monotone convergence, needs no integrability of `g` with respect
to `ρ`; it yields the integrability (`integrable_of_klDiv_ne_top`).

This material belongs upstream (Mathlib, `Mathlib/InformationTheory/KullbackLeibler`).
-/

open MeasureTheory Real
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α} {ρ μ : Measure α}

/-- The Donsker–Varadhan inequality, in terms of the log-likelihood ratio: for probability
measures `ρ ≪ μ` with `llr ρ μ` integrable, and `g` with `g ∈ L¹(ρ)` and `e^g ∈ L¹(μ)`,
`∫ g dρ ≤ ∫ llr ρ μ dρ + log ∫ e^g dμ`. -/
@[blueprint "lem:donsker-varadhan-llr"
  (statement := /-- Let $\rho \ll \mu$ be probability measures with
  $\log \frac{d\rho}{d\mu} \in L^1(\rho)$, and let $g \in L^1(\rho)$ with $e^g \in L^1(\mu)$.
  Then $\int g \, d\rho \le \int \log \frac{d\rho}{d\mu} \, d\rho + \log \int e^g \, d\mu$. -/)]
theorem integral_le_integral_llr_add_log_integral_exp
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hac : ρ ≪ μ)
    (hllr : Integrable (llr ρ μ) ρ) {g : α → ℝ} (hg : Integrable g ρ)
    (hexp : Integrable (fun x => Real.exp (g x)) μ) :
    ∫ x, g x ∂ρ ≤ ∫ x, llr ρ μ x ∂ρ + Real.log (∫ x, Real.exp (g x) ∂μ) := by
  /-- Step 1: the tilted measure `μ.tilted g` is a probability measure and `ρ ≪ μ.tilted g`. -/
  haveI : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted hexp
  have hac' : ρ ≪ μ.tilted g := hac.trans (absolutelyContinuous_tilted hexp)
  have hint' : Integrable (llr ρ (μ.tilted g)) ρ := integrable_llr_tilted_right hac hg hllr hexp
  /-- Step 2: Gibbs' inequality `0 ≤ ∫ llr ρ (μ.tilted g) dρ` for the two probability measures. -/
  have hgibbs := integral_llr_add_sub_measure_univ_nonneg hac' hint'
  simp only [probReal_univ, add_sub_cancel_right] at hgibbs
  /-- Step 3: `∫ llr ρ (μ.tilted g) dρ = ∫ llr ρ μ dρ - ∫ g dρ + log ∫ e^g dμ`. -/
  rw [integral_llr_tilted_right hac hg hexp hllr] at hgibbs
  linarith

/-- **Donsker–Varadhan inequality.** For probability measures `ρ μ` with
`klDiv ρ μ ≠ ⊤` and a function `g ∈ L¹(ρ)` with `e^g ∈ L¹(μ)`,
`∫ g dρ ≤ KL(ρ ‖ μ) + log ∫ e^g dμ`. -/
@[blueprint "lem:donsker-varadhan"
  (statement := /-- Let $\rho, \mu$ be probability measures with
  $\mathrm{KL}(\rho \| \mu) < \infty$,
  and let $g \in L^1(\rho)$ with $\int e^{g} \, d\mu < \infty$. Then
  $\int g \, d\rho \le \mathrm{KL}(\rho \| \mu) + \log \int e^{g} \, d\mu$. -/)]
theorem integral_le_toReal_klDiv_add_log_integral_exp
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hkl : klDiv ρ μ ≠ ⊤)
    {g : α → ℝ} (hg : Integrable g ρ) (hexp : Integrable (fun x => Real.exp (g x)) μ) :
    ∫ x, g x ∂ρ ≤ (klDiv ρ μ).toReal + Real.log (∫ x, Real.exp (g x) ∂μ) := by
  /-- Step 1: finiteness of the divergence gives `ρ ≪ μ` and integrability of `llr ρ μ`. -/
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  /-- Step 2: `KL(ρ ‖ μ) = ∫ llr ρ μ dρ` for probability measures, and apply the llr version. -/
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  exact integral_le_integral_llr_add_log_integral_exp hac hllr hg hexp

/-- The Donsker–Varadhan inequality for nonnegative measurable `g` with the exponential moment
written as a Lebesgue integral: if `∫⁻ e^g dμ < ∞` then
`∫ g dρ ≤ KL(ρ ‖ μ) + log (∫⁻ e^g dμ).toReal`. No integrability of `g` with respect to `ρ` is
required: if `g ∉ L¹(ρ)` the left-hand side is `0` and the right-hand side is nonnegative. -/
@[blueprint "lem:donsker-varadhan-lintegral"
  (statement := /-- Let $\rho, \mu$ be probability measures with
  $\mathrm{KL}(\rho \| \mu) < \infty$,
  and let $g \ge 0$ be measurable with $\int e^{g} \, d\mu < \infty$ (Lebesgue integral). Then
  $\int g \, d\rho \le \mathrm{KL}(\rho \| \mu) + \log \int e^{g} \, d\mu$, where the left-hand
  side is the Bochner integral (equal to $0$ if $g \notin L^1(\rho)$). -/)]
theorem integral_le_toReal_klDiv_add_log_toReal_lintegral_exp
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hkl : klDiv ρ μ ≠ ⊤)
    {g : α → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ ≠ ⊤) :
    ∫ x, g x ∂ρ ≤ (klDiv ρ μ).toReal
      + Real.log (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ).toReal := by
  have hkl0 : 0 ≤ (klDiv ρ μ).toReal := ENNReal.toReal_nonneg
  /-- Step 1: `e^g ∈ L¹(μ)`, since `e^g` is measurable with finite Lebesgue integral. -/
  have hexp : Integrable (fun x => Real.exp (g x)) μ := by
    refine ⟨(hgm.exp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    exact hfin.lt_top
  /-- Step 2: the Bochner integral of `e^g` is the Lebesgue integral. -/
  have hint : ∫ x, Real.exp (g x) ∂μ = (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
      (hgm.exp).aestronglyMeasurable
  rw [← hint]
  /-- Step 3: if `g ∈ L¹(ρ)`, apply the Donsker–Varadhan inequality. -/
  by_cases hgi : Integrable g ρ
  · exact integral_le_toReal_klDiv_add_log_integral_exp hkl hgi hexp
  /-- Step 4: otherwise the left-hand side is `0`, and `∫ e^g dμ ≥ ∫ 1 dμ = 1` gives
  `log ∫ e^g dμ ≥ 0`. -/
  rw [integral_undef hgi]
  have h1 : (1 : ℝ) ≤ ∫ x, Real.exp (g x) ∂μ := by
    calc (1 : ℝ) = ∫ _x, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ x, Real.exp (g x) ∂μ :=
        integral_mono (integrable_const _) hexp fun x => Real.one_le_exp (hg0 x)
  linarith [Real.log_nonneg h1]

/-- The Donsker–Varadhan inequality for bounded measurable `g`: all integrability hypotheses
are automatic. -/
@[blueprint "lem:donsker-varadhan-bounded"
  (statement := /-- Let $\rho, \mu$ be probability measures with
  $\mathrm{KL}(\rho \| \mu) < \infty$,
  and let $g$ be measurable with $|g| \le C$. Then
  $\int g \, d\rho \le \mathrm{KL}(\rho \| \mu) + \log \int e^{g} \, d\mu$. -/)]
theorem integral_le_toReal_klDiv_add_log_integral_exp_of_bound
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hkl : klDiv ρ μ ≠ ⊤)
    {g : α → ℝ} (hgm : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    ∫ x, g x ∂ρ ≤ (klDiv ρ μ).toReal + Real.log (∫ x, Real.exp (g x) ∂μ) := by
  /-- Step 1: `g ∈ L¹(ρ)` and `e^g ∈ L¹(μ)` (bounded by `C` and `e^C`). -/
  have hg : Integrable g ρ :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  have hexp : Integrable (fun x => Real.exp (g x)) μ :=
    Integrable.of_bound (hgm.exp).aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))
  exact integral_le_toReal_klDiv_add_log_integral_exp hkl hg hexp

/-! ### The Lebesgue-integral form, by truncation -/

/-- The Donsker–Varadhan inequality in Lebesgue-integral form: for nonnegative measurable `g`
with `e^g ∈ L¹(μ)`, `∫⁻ g dρ ≤ KL(ρ‖μ) + log ∫ e^g dμ` (in `ℝ≥0∞`).  No integrability of `g`
with respect to `ρ` is assumed: it is a consequence. -/
@[blueprint "lem:donsker-varadhan-lintegral-le"
  (statement := /-- Let $\rho,\mu$ be probability measures with $\KL(\rho\|\mu)<\infty$ and let
    $g\ge0$ be measurable with $\int e^g\dd\mu<\infty$. Then
    $\int g\dd\rho\le\KL(\rho\|\mu)+\log\int e^g\dd\mu$ in $[0,\infty]$, where the left-hand
    side is the Lebesgue integral of $g$; in particular $g\in L^1(\rho)$. The proof applies the
    bounded Donsker--Varadhan inequality to $g\wedge n$ and lets $n\to\infty$ by monotone
    convergence. -/)]
theorem lintegral_ofReal_le_of_klDiv_ne_top [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hkl : klDiv ρ μ ≠ ⊤) {g : α → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hexp : Integrable (fun x => Real.exp (g x)) μ) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂ρ ≤
      ENNReal.ofReal ((klDiv ρ μ).toReal + Real.log (∫ x, Real.exp (g x) ∂μ)) := by
  /-- Step 1: the truncations `gₙ = min g n` are bounded by `n`, so the bounded
  Donsker–Varadhan inequality gives `∫ gₙ dρ ≤ KL + log ∫ e^{gₙ} dμ ≤ KL + log ∫ e^g dμ`. -/
  have hgn : ∀ n : ℕ, Measurable fun x => min (g x) (n : ℝ) := fun n =>
    hgm.min measurable_const
  have hbound : ∀ n : ℕ, ∫ x, min (g x) (n : ℝ) ∂ρ ≤
      (klDiv ρ μ).toReal + Real.log (∫ x, Real.exp (g x) ∂μ) := by
    intro n
    have h1 := integral_le_toReal_klDiv_add_log_integral_exp_of_bound hkl (hgn n) n fun x => by
      rw [abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg n))]
      exact min_le_right _ _
    refine h1.trans ((add_le_add_iff_left _).mpr ?_)
    have hexpn : Integrable (fun x => Real.exp (min (g x) (n : ℝ))) μ :=
      Integrable.of_bound ((hgn n).exp).aestronglyMeasurable (Real.exp n) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (min_le_right _ _))
    refine Real.log_le_log (integral_exp_pos hexpn) ?_
    exact integral_mono hexpn hexp fun x => Real.exp_le_exp.mpr (min_le_left _ _)
  /-- Step 2: `⨆ n, min (g x) n = g x`, so by monotone convergence
  `∫⁻ g dρ = ⨆ n, ∫⁻ gₙ dρ = ⨆ n, ofReal (∫ gₙ dρ)`. -/
  have hsup : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (min (g x) (n : ℝ)) = ENNReal.ofReal (g x) := by
    intro x
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (g x)
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  have hmono : Monotone fun (n : ℕ) (x : α) => ENNReal.ofReal (min (g x) (n : ℝ)) :=
    fun n m hnm x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnm))
  calc ∫⁻ x, ENNReal.ofReal (g x) ∂ρ
      = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (min (g x) (n : ℝ)) ∂ρ := by simp_rw [hsup]
    _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (g x) (n : ℝ)) ∂ρ :=
        lintegral_iSup (fun n => (hgn n).ennreal_ofReal) hmono
    _ ≤ ENNReal.ofReal ((klDiv ρ μ).toReal + Real.log (∫ x, Real.exp (g x) ∂μ)) := by
        refine iSup_le fun n => ?_
        have hint : Integrable (fun x => min (g x) (n : ℝ)) ρ :=
          Integrable.of_bound (hgn n).aestronglyMeasurable n (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg n))]
            exact min_le_right _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x => le_min (hg0 x) (Nat.cast_nonneg n))]
        exact ENNReal.ofReal_le_ofReal (hbound n)

/-- A nonnegative measurable `g` with `e^g ∈ L¹(μ)` is `ρ`-integrable whenever
`KL(ρ‖μ) < ∞`. -/
@[blueprint "lem:integrable-of-klDiv-ne-top"
  (statement := /-- Let $\rho,\mu$ be probability measures with $\KL(\rho\|\mu)<\infty$ and let
    $g\ge0$ be measurable with $\int e^g\dd\mu<\infty$. Then $g\in L^1(\rho)$. -/)]
theorem integrable_of_klDiv_ne_top [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hkl : klDiv ρ μ ≠ ⊤) {g : α → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hexp : Integrable (fun x => Real.exp (g x)) μ) : Integrable g ρ := by
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
  exact (lintegral_ofReal_le_of_klDiv_ne_top hkl hgm hg0 hexp).trans_lt ENNReal.ofReal_lt_top

end InformationTheory
