import Mathlib
import Architect
import LeanTends2Ridgelet.RegularizationLimit.Convergence
import LeanTends2Ridgelet.SampleThreshold.Main

/-!
# The order of the limits: stages (1) and (2)

`thm:order-of-limits` of the paper combines three stages: the regularization limit
`λ → 0`, `κ = λ/β → 0` (`thm:m4-strong`), the sample limit `N → ∞` at fixed `(λ, β)`
(`cor:m3-convergence` (d)) and the reachability of the empirical minimizer by the dynamics
(`hyp:HM2`, `hyp:HM2prime`, Phase D). This module proves the first two stages, for a bounded
measurable test function `g` (the paper takes `g ∈ C_b(Z)`):

* stage (1), `thm:order-of-limits-stage1`: there are `λ₀, κ₀ > 0` such that every minimizer
  `ρ*` for `(λ, β)` with `λ ≤ λ₀`, `λ/β ≤ κ₀` satisfies
  `|∫ g dΠρ* − ∫ g u₀† dν₀| ≤ ε`. It is the `ε`–`δ` form of the sequential statement
  `thm:m4-strong` (c), obtained by contradiction: a violating family along `λ₀ = κ₀ = 1/(k+1)`
  is a schedule in the sense of `def:m4-schedule` along which `Πρ_k^* ⇀ u₀† ν₀` fails;
* stage (2), `thm:order-of-limits-stage2`: at fixed `(λ, β)`, under the complexity bound
  `\Rad_N(Φ) ≤ C √((m+1)/N)`, there is `N₁` such that for `N ≥ N₁`, with probability at least
  `1 − δ`, `|∫ g dΠρ_N^* − ∫ g dΠρ*| ≤ 2 ‖g‖_∞ ‖Πρ_N^* − Πρ*‖_TV ≤ ε`, where the total
  variation is bounded by the explicit rate `coeffRate` of `cor:m3-convergence` (d), (e), which
  is `O(β^{−1/2} N^{−1/4})`;
* the two stages combined, `thm:order-of-limits-two-stages`: on the event of stage (2),
  `|∫ g dΠρ_N^* − ∫ g u₀† dν₀| ≤ 2ε/3`.

Stage (3) (the dynamics) is in `RegularizationLimit/OrderOfLimitsStage3`.  The rate `coeffRate`
is defined in `Setting/RegularizationLimit`; the lemmas on the signed integral are in
`ToMathlib/SignedMeasureIntegral`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The signed integral and `signedTV` -/

/-- `‖γ‖_ℳ = 2 ‖γ‖_TV`. -/
theorem massNorm_eq_two_mul_signedTV {α : Type*} [MeasurableSpace α] (γ : SignedMeasure α) :
    SignedMeasure.massNorm γ = 2 * signedTV γ := by
  unfold SignedMeasure.massNorm signedTV
  ring

/-- `|∫ g dγ₁ − ∫ g dγ₂| ≤ 2 C ‖γ₁ − γ₂‖_TV` for a measurable `g` with `|g| ≤ C`. -/
theorem abs_signedIntegral_sub_le_signedTV {α : Type*} [MeasurableSpace α]
    (γ₁ γ₂ : SignedMeasure α) {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |SignedMeasure.integral γ₁ g - SignedMeasure.integral γ₂ g| ≤ 2 * C * signedTV (γ₁ - γ₂) := by
  rw [← SignedMeasure.integral_sub_measure γ₁ γ₂ (integrable_of_abs_le hg hC)
    (integrable_of_abs_le hg hC)]
  refine (SignedMeasure.abs_integral_le_massNorm _ hC).trans (le_of_eq ?_)
  rw [massNorm_eq_two_mul_signedTV]
  ring

/-! ### Stage (1): the regularization limit -/

section StageOne

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **`thm:order-of-limits` (1), the regularization stage.** For a bounded measurable `g` and
`ε > 0` there are `λ₀, κ₀ > 0` such that every minimizer `ρ*` of the free energy for `(λ, β)`
with `λ ≤ λ₀` and `λ/β ≤ κ₀` satisfies `|∫ g dΠρ* − ∫ g u₀† dν₀| ≤ ε`. (The paper states the
bound with `ε/3`; apply the theorem to `ε/3`.) -/
@[blueprint "thm:order-of-limits-stage1"
  (statement := /-- Assume (R). Let $g$ be bounded measurable (e.g.\ $g\in C_b(Z)$) and
    $\eps>0$. There are $\lambda_0=\lambda_0(\eps,g)>0$ and $\kappa_0=\kappa_0(\eps,g)>0$ such
    that every $(\lambda,\beta)$ with $\lambda\le\lambda_0$ and $\kappa=\lambda/\beta\le\kappa_0$
    satisfies
    $\bigl|\int g\dd\Pi\rho^*_{\lambda,\beta}-\int g\,u_0^\dagger\dd\nu_0\bigr|\le\eps$
    (the paper writes $\eps/3$). (If the claim were false, there would be minimizers
    $\rho_k^*$ for $(\lambda_k,\beta_k)$ with $\lambda_k,\kappa_k\le1/(k+1)$ violating the
    bound; this contradicts $\Pi\rho_k^*\rightharpoonup u_0^\dagger\nu_0$
    (Theorem~\ref{thm:m4-strong-integral}) along that schedule.) -/)]
theorem order_of_limits_stage_one (hf : Representable Φ P ν₀ f) {g : Z → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ κ₀ : ℝ, 0 < lam₀ ∧ 0 < κ₀ ∧ ∀ lam β : ℝ, 0 < lam → 0 < β → lam ≤ lam₀ →
      lam / β ≤ κ₀ → ∀ ρs : Measure (ℝ × Z), IsProbabilityMeasure ρs →
        klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤ →
        (∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ') →
        |SignedMeasure.integral (coeffMeasure ρs) g -
          ∫ z, g z * canonicalRidgelet Φ P ν₀ f z ∂ν₀| ≤ ε := by
  by_contra hcon
  push Not at hcon
  /-- Step 1: a violating minimizer for `λ₀ = κ₀ = 1/(k+1)`, for every `k`. -/
  have hk : ∀ k : ℕ, ∃ lam β : ℝ, 0 < lam ∧ 0 < β ∧ lam ≤ 1 / ((k : ℝ) + 1) ∧
      lam / β ≤ 1 / ((k : ℝ) + 1) ∧ ∃ ρs : Measure (ℝ × Z), IsProbabilityMeasure ρs ∧
        klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤ ∧
        (∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ') ∧
        ε < |SignedMeasure.integral (coeffMeasure ρs) g -
          ∫ z, g z * canonicalRidgelet Φ P ν₀ f z ∂ν₀| := fun k =>
    hcon (1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) (by positivity) (by positivity)
  choose lamS βS hlamS hβS hle hκ ρS hprob hkl hmin hbad using hk
  haveI : ∀ k, IsProbabilityMeasure (ρS k) := hprob
  /-- Step 2: the violating family is a schedule in the sense of `def:m4-schedule`. -/
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : MinimizerSchedule Φ P f ν₀ lamS βS ρS :=
    { lam_pos := hlamS
      β_pos := hβS
      lam_tendsto := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun k => (hlamS k).le) hle
      κ_tendsto := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun k => (div_pos (hlamS k) (hβS k)).le) hκ
      kl := hkl
      min := hmin
      rep := hf }
  /-- Step 3: along the schedule the integrals converge, contradicting the violation. -/
  have := tendsto_integral_coeffMeasure Φ P f ν₀ hs hg hC
  rw [Metric.tendsto_nhds] at this
  obtain ⟨k, hk⟩ := (this ε hε).exists
  rw [Real.dist_eq] at hk
  exact absurd (hbad k) (not_lt.2 hk.le)

end StageOne

/-! ### Stage (2): the sample limit at fixed `(λ, β)` -/

/-- The rate `coeffRate` tends to `0` as `N → ∞`. -/
theorem tendsto_coeffRate (C Ymax lam β : ℝ) (m : ℕ) (δ : ℝ) :
    Tendsto (coeffRate C Ymax lam β m δ) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => rateConst C (momentBound lam β Ymax) Ymax m (δ / 2) / √(N : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
  have h2 : Tendsto (fun N : ℕ => residualRateConst C (momentBound lam β Ymax) Ymax m δ / √(N : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
  have := (((h1.const_mul 2).sqrt.add h2).const_mul (1 / (2 * lam))).add
    ((h1.div_const (2 * β)).sqrt.const_mul (Ymax / lam))
  have h0 : (1 / (2 * lam) * (√(2 * 0) + 0) + Ymax / lam * √(0 / (2 * β)) : ℝ) = 0 := by simp
  rw [← h0]
  exact this

section StageTwo

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  {ρN : ∀ N : ℕ, (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : ∀ N, EmpiricalMinimizers Φ lam β ν₀ (ρN N)) [Nonempty Z]

include hS hE

/-- On the event `E'_δ`, the total variation of `Πρ_N^* − Πρ*` is bounded by the explicit rate
`coeffRate` (`cor:m3-convergence` (d), (e)). -/
theorem signedTV_coeffMeasure_sub_le_coeffRate {C : ℝ} {m : ℕ} {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {ω : Fin N → X × ℝ}
    (hω : ω ∈ convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs) :
    signedTV (coeffMeasure (ρN N ω) - coeffMeasure ρs) ≤ coeffRate C Ymax lam β m δ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hYm := hS.nonneg
  have h1 := deviationBound_le_rateConst_div_sqrt Φ Q hS.momentBound_pos.le hYm hN hRad
    (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  have h2 := residualBound_le_residualRateConst_div_sqrt Φ Q hS.momentBound_pos.le hYm hN hRad
    hδ0 hδ1
  refine (signedTV_coeffMeasure_sub_le_of_mem_convEvent hS (hE N) hω).trans ?_
  unfold coeffRate
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (by linarith)) h2)
    (by positivity)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  exact div_le_div_of_nonneg_right h1 (by positivity)

variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- **`thm:order-of-limits` (2), the sample stage.** At fixed `(λ, β)`, under the complexity
bound `\Rad_N(Φ) ≤ C √((m+1)/N)`, for a bounded measurable `g`, `ε > 0` and `δ ∈ (0, 1)` there is
`N₁` such that for all `N ≥ N₁`, with probability at least `1 − δ`,
`‖Πρ_N^* − Πρ*‖_TV ≤ r_N` and
`|∫ g dΠρ_N^* − ∫ g dΠρ*| ≤ 2 ‖g‖_∞ ‖Πρ_N^* − Πρ*‖_TV ≤ 2 ‖g‖_∞ r_N ≤ ε`. (The paper states the
bound with `ε/3`; apply the theorem to `ε/3`.) -/
@[blueprint "thm:order-of-limits-stage2"
  (statement := /-- In the setting of Theorem~\ref{thm:m3} with the complexity bound
    $\Rad_N(\Phi)\le C\sqrt{(m+1)/N}$, for fixed $(\lambda,\beta)$, a bounded measurable $g$,
    $\eps>0$ and $\delta\in(0,1)$ there is $N_1=N_1(\eps,\delta,g;\lambda,\beta)$ such that for
    $N\ge N_1$, with probability at least $1-\delta$,
    $\bigl|\int g\dd\Pi\rho_N^*-\int g\dd\Pi\rho^*_{\lambda,\beta}\bigr|
    \le2\|g\|_\infty\|\Pi\rho_N^*-\Pi\rho^*_{\lambda,\beta}\|_\TV\le2\|g\|_\infty r_N\le\eps$
    (the paper writes $\eps/3$). (Corollary~\ref{cor:m3-convergence-coefficient} on the event
    $E'_\delta$ of Lemma~\ref{lem:m3-convergence-event}, the rate
    Corollary~\ref{cor:m3-convergence-rate}, and $r_N\to0$.) -/)]
theorem order_of_limits_stage_two {C : ℝ} {m : ℕ}
    (hRad : ∀ N : ℕ, expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {g : Z → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ z, |g z| ≤ Cg)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → 1 - δ ≤ (sampleLaw N Q).real {ω |
      signedTV (coeffMeasure (ρN N ω) - coeffMeasure ρs) ≤ coeffRate C Ymax lam β m δ N ∧
      |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          SignedMeasure.integral (coeffMeasure ρs) g| ≤
        2 * Cg * signedTV (coeffMeasure (ρN N ω) - coeffMeasure ρs) ∧
      |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          SignedMeasure.integral (coeffMeasure ρs) g| ≤ ε} := by
  /-- Step 1: `2 ‖g‖_∞ r_N ≤ ε` for `N ≥ N₀`. -/
  have hr := (tendsto_coeffRate C Ymax lam β m δ).const_mul (2 * Cg)
  rw [mul_zero] at hr
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hr.eventually_le_const hε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  haveI : NeZero N := ⟨hN1.ne'⟩
  /-- Step 2: on the event `E'_δ` (probability `≥ 1 − δ`), the three bounds. -/
  refine (convEvent_prob hS hcont hN1 hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  have htv := signedTV_coeffMeasure_sub_le_coeffRate hS hE (hRad N) hδ0 hδ1 hω
  have hint := abs_signedIntegral_sub_le_signedTV (coeffMeasure (ρN N ω)) (coeffMeasure ρs) hg hCg
  refine ⟨htv, hint, hint.trans ?_⟩
  calc 2 * Cg * signedTV (coeffMeasure (ρN N ω) - coeffMeasure ρs)
      ≤ 2 * Cg * coeffRate C Ymax lam β m δ N := mul_le_mul_of_nonneg_left htv (by positivity)
    _ ≤ ε := hN₀ N ((le_max_left _ _).trans hN)

end StageTwo

/-! ### The two stages combined -/

section TwoStages

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] (Ymax : ℝ)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (f : X → ℝ) (f' : Lp ℝ 2 Q.fst) [Nonempty Z]
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- **`thm:order-of-limits`, stages (1) and (2) combined.** Assume (R) for `f' ∈ L²(P_X)` and
the complexity bound. For a bounded measurable `g`, `ε > 0` and `δ ∈ (0, 1)` there are
`λ₀, κ₀ > 0` such that for every `(λ, β)` with `λ ≤ λ₀`, `λ/β ≤ κ₀`, every population minimizer
`ρ*` and every family of empirical minimizers `ρ_N^*` there is `N₁` such that for `N ≥ N₁`, with
probability at least `1 − δ`, `|∫ g dΠρ_N^* − ∫ g u₀† dν₀| ≤ 2ε/3`. -/
@[blueprint "thm:order-of-limits-two-stages"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3} ((A1)--(A5), i.i.d.\ sample,
    $|Y|\le\Ymax$, $f=\E[Y\mid X]$), (R), the convention \eqref{eq:convention-V1} and
    $\Rad_N(\Phi)\le C\sqrt{(m+1)/N}$. Let $g$ be bounded measurable, $\eps>0$ and
    $\delta\in(0,1)$. Then there are $\lambda_0,\kappa_0>0$ such that for every $(\lambda,\beta)$
    with $\lambda\le\lambda_0$, $\lambda/\beta\le\kappa_0$ there is
    $N_1=N_1(\eps,\delta,g;\lambda,\beta)$ such that for $N\ge N_1$, with probability at least
    $1-\delta$,
    \[
      \Bigl|\int g\dd\Pi\rho_N^*-\int g\,u_0^\dagger\dd\nu_0\Bigr|
      \le\underbrace{2\|g\|_\infty\|\Pi\rho_N^*-\Pi\rho^*\|_\TV}_{\le\eps/3}
      +\underbrace{\Bigl|\int g\dd(\Pi\rho^*-u_0^\dagger\nu_0)\Bigr|}_{\le\eps/3}\le\frac{2\eps}3 .
    \]
    (Stages (1) and (2) of Theorem~\ref{thm:order-of-limits} and the triangle inequality; the
    third stage, the reachability $e^{(g)}_{M,t}$, is the subject of the dynamics.) -/)]
theorem order_of_limits_two_stages (hf : Representable Φ Q.fst ν₀ f') {C : ℝ} {m : ℕ}
    (hRad : ∀ N : ℕ, expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {g : Z → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ z, |g z| ≤ Cg)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ lam₀ κ₀ : ℝ, 0 < lam₀ ∧ 0 < κ₀ ∧ ∀ lam β : ℝ, lam ≤ lam₀ → lam / β ≤ κ₀ →
      ∀ {ρs : Measure (ℝ × Z)}, PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs →
      ∀ {ρN : ∀ N : ℕ, (Fin N → X × ℝ) → Measure (ℝ × Z)},
        (∀ N, EmpiricalMinimizers Φ lam β ν₀ (ρN N)) →
      ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → 1 - δ ≤ (sampleLaw N Q).real {ω |
        |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀| ≤ 2 * ε / 3} := by
  obtain ⟨lam₀, κ₀, hlam₀, hκ₀, h1⟩ := order_of_limits_stage_one Φ Q.fst f' ν₀ hf hg hCg
    (by positivity : 0 < ε / 3)
  refine ⟨lam₀, κ₀, hlam₀, hκ₀, fun lam β hlam hκ ρs hS ρN hE => ?_⟩
  haveI := hS.prob
  /-- Stage (1) at `(λ, β)`. -/
  have hstage1 := h1 lam β hS.lam_pos hS.β_pos hlam hκ ρs hS.prob hS.kl hS.min
  /-- Stage (2) at `(λ, β)`. -/
  obtain ⟨N₁, hN₁⟩ := order_of_limits_stage_two hS hE hcont hRad hg hCg0 hCg
    (by positivity : 0 < ε / 3) hδ0 hδ1
  refine ⟨N₁, fun N hN => (hN₁ N hN).trans (measureReal_mono fun ω hω => ?_)⟩
  obtain ⟨-, -, hω⟩ := hω
  calc |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
        ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀|
      = |(SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          SignedMeasure.integral (coeffMeasure ρs) g) +
          (SignedMeasure.integral (coeffMeasure ρs) g -
            ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀)| := by congr 1; ring
    _ ≤ |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          SignedMeasure.integral (coeffMeasure ρs) g| +
          |SignedMeasure.integral (coeffMeasure ρs) g -
            ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀| := abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hω hstage1
    _ = 2 * ε / 3 := by ring

end TwoStages

end LeanTends2Ridgelet
