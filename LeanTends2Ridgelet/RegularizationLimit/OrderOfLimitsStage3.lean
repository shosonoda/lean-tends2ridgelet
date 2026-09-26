import Mathlib
import Architect
import LeanTends2Ridgelet.RegularizationLimit.OrderOfLimits
import LeanTends2Ridgelet.RegularizationLimit.TVReduction
import LeanTends2Ridgelet.Dynamics.StaticChaos

/-!
# The order of the limits: stage (3) under the ergodicity hypothesis (E)

The third stage of `thm:order-of-limits` in the order of `hyp:HM2` ("`t → ∞` at fixed `M`,
then `M → ∞`"), discharged in expectation by the static chaos of the finite-particle Gibbs
measure (`thm:static-chaos-order`, `Dynamics/StaticChaos`) under the ergodicity hypothesis (E)
(`IsErgodicToParticleGibbs`), and its combination with stages (1) and (2) of
`RegularizationLimit/OrderOfLimits` (`cor:order-of-limits-static` of the paper).

* `sampleParticleGibbs` (`Setting/Particle`): the `M`-particle Gibbs measure `π_M` of the
  *empirical* problem for a fixed sample `ω` (the empirical free energy is the free energy of
  the empirical feature `Φ.sample x` for the uniform measure on `Fin N` with target `y`,
  `lem:empirical-gibbs`); `sampleParticleGibbs_eq` rewrites it with the `L²` target `toLpFin y`;
* `staticChaosConst` (`Setting/Particle`): the constant `C^N_g = A_N/(2β) + log 2 + K^N_g` of
  `thm:static-chaos-order` bounded uniformly in the sample, with `‖f‖ → Ymax`
  (`A_N ≤ Ymax²/λ² + β/λ`, `lem:empirical-gibbs`(c));
* `thm:order-of-limits-stage3` (`order_of_limits_stage_three`): for a fixed sample with labels
  in `[−Ymax, Ymax]`, an empirical minimizer `ρ_N^*` and a family of laws `(μ_t)` ergodic to
  `π_M`, for every bounded measurable `g` and `ε > 0`, eventually in `t`,
  `𝔼_{μ_t} |∫ g dΠρ_θ − ∫ g dΠρ_N^*| ≤ C^N_g/√M + ε`;
* `cor:order-of-limits-static` (`order_of_limits_three_stages`): under the hypotheses of
  `thm:order-of-limits-two-stages` and (E) for every sample and every `M`, there are
  `λ₀, κ₀ > 0` such that for `λ ≤ λ₀`, `λ/β ≤ κ₀` there is `N₁` such that for `N ≥ N₁`, with
  probability at least `1 − δ` over the sample, for every `M ≥ 1` and `ε' > 0`, eventually
  in `t`, `𝔼_{μ_t} |∫ g dΠρ_θ − ∫ g u₀† dν₀| ≤ 2ε/3 + C^N_g/√M + ε'`
  (the paper's `eq:stage-m2-static-M`, `limsup_t ≤ C^N_g/√M + 2ε/3`);
* `cor:order-of-limits-static-limsup` (`order_of_limits_three_stages_eps`): the reading
  `limsup_M limsup_t ≤ 2ε/3 < ε` in `ε`-form: there is a sample-independent `M₀` such that on
  the same event, for `M ≥ M₀`, eventually in `t`, `𝔼_{μ_t} |…| ≤ ε`.

The dynamics itself (the `M`-particle empirical noisy gradient descent) is not formalized;
the statements quantify over any family of laws satisfying (E), as the paper's theorem does.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The coefficient-measure integral -/

/-- **The integral against the coefficient measure.** For `∫ |a| dρ < ∞` and a bounded
measurable `g`, `∫ g dΠρ = ∫ a g(z) ρ(da dz)`. -/
@[blueprint "lem:coefficient-measure-integral"
  (statement := /-- If $\int|a|\dd\rho<\infty$ and $g$ is bounded measurable, then
    $\int_Zg\dd\Pi\rho=\int_\Theta a\,g(z)\,\rho(\dd a\dd z)$. -/)]
theorem signedIntegral_coeffMeasure (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    SignedMeasure.integral (coeffMeasure ρ) g = ∫ q, q.1 * g q.2 ∂ρ := by
  unfold coeffMeasure
  rw [SignedMeasure.integral_map _ measurable_snd hg
      (Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable C
        (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC _)),
    SignedMeasure.integral_withDensityᵥ (g := fun θ : ℝ × Z => g θ.2) hfst
      (hg.comp measurable_snd).aestronglyMeasurable
      ((integrable_fst_mul_of_bounded ρ hfst hg hC).congr (ae_of_all _ fun θ => mul_comm _ _))]
  exact integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)

/-! ### The empirical particle Gibbs measure and the uniform constant -/

/-- The empirical particle Gibbs measure is the particle Gibbs measure with the `L²` target
`toLpFin y`. -/
theorem sampleParticleGibbs_eq (Φ : Feature X Z) {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ)
    (lam β : ℝ) (ν₀ : Measure Z) (M : ℕ) :
    sampleParticleGibbs Φ ω lam β ν₀ M =
      particleGibbs (Φ.sample fun i => (ω i).1) (uniformFin N)
        (toLpFin fun i => (ω i).2 : Fin N → ℝ) lam β ν₀ M := by
  unfold sampleParticleGibbs
  rw [coeFn_toLpFin]

/-! ### Stage (3): the dynamics at fixed `(λ, β, N, M)`, `t → ∞` -/

section StageThree

variable (Φ : Feature X Z) {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN] (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

include hlam hβ hρN hminN

/-- **`thm:order-of-limits` (3) under (E) (`thm:static-chaos-order` in the empirical version).**
Fix the sample `ω` with `|y_i| ≤ Ymax`, `(λ, β)` and `M ≥ 1`, let `ρ_N^*` be a minimizer of the
empirical free energy and `(μ_t)` a family of laws on `Θ^M` ergodic to the empirical particle
Gibbs measure `π_M` (hypothesis (E)). Then for every bounded measurable `g` with `|g| ≤ C` and
`ε > 0`, eventually in `t`,
`𝔼_{μ_t} |∫ g dΠρ_θ − ∫ g dΠρ_N^*| ≤ C_g(Ymax, λ, β)/√M + ε`, where the constant depends on
the sample only through `Ymax`. -/
@[blueprint "thm:order-of-limits-stage3"
  (statement := /-- Fix the sample $(x_i,y_i)_{i=1}^N$ with $|y_i|\le\Ymax$, $(\lambda,\beta)$
    and $M\ge1$; let $\rho_N^*$ be the minimizer of $\calF_N$ and let $(\mu_t)_{t\ge0}$ be
    ergodic to the empirical $M$-particle Gibbs measure $\pi_M$ (Assumption~(E)). For every
    bounded measurable $g$ with $\|g\|_\infty\le C$ and every $\eps>0$ there is $t_\eps$ such
    that for $t\ge t_\eps$
    \[
      \E_{\mu_t}\,e^{(g)}_{M,t}=\E_{\mu_t}\Bigl|\int g\dd\Pi\rho_\theta-\int g\dd\Pi\rho_N^*\Bigr|
      \le\frac{C_g(\Ymax,\lambda,\beta)}{\sqrt M}+\eps ,
    \]
    with the constant of Definition~\ref{def:static-chaos-const-sample}, which depends on the
    sample only through $\Ymax$. (Theorem~\ref{thm:static-chaos-order} for the empirical
    feature, $\|y\|_N\le\Ymax$, and $\int g\dd\Pi\rho_N^*=\int a\,g(z)\dd\rho_N^*$.) -/)]
theorem order_of_limits_stage_three {Ymax : ℝ} (hy : ∀ i, |(ω i).2| ≤ Ymax) {M : ℕ} [NeZero M]
    {μt : ℝ → Measure (Fin M → ℝ × Z)}
    (hμt : IsErgodicToParticleGibbs μt (sampleParticleGibbs Φ ω lam β ν₀ M))
    {g : Z → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 -
        SignedMeasure.integral (coeffMeasure ρN) g| ∂μt t ≤
      staticChaosConst C Ymax lam β / √M + ε := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  set x : Fin N → X := fun i => (ω i).1
  set y : Fin N → ℝ := fun i => (ω i).2
  /-- Step 1: the dictionary: `ρ_N^*` minimizes the free energy of the empirical feature with
  target `y ∈ L²(uniform)`, and `‖y‖_N ≤ Ymax`. -/
  have hmin' : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy (Φ.sample x) (uniformFin N) (toLpFin y) lam β ν₀ ρN ≤
        freeEnergy (Φ.sample x) (uniformFin N) (toLpFin y) lam β ν₀ ρ' :=
    isMinimizer_sample_of_isEmpMinimizer Φ x y ν₀ ρN hminN
  have hy' : ‖toLpFin y‖ ≤ Ymax := norm_toLpFin_le hy
  have hYm : 0 ≤ Ymax := (norm_nonneg _).trans hy'
  rw [sampleParticleGibbs_eq] at hμt
  /-- Step 2: `thm:static-chaos-order` for the empirical feature. -/
  have hev := eventually_integral_abs_avg_sub_le_of_isErgodic (Φ.sample x) (uniformFin N)
    (toLpFin y) ν₀ hlam hβ ρN hρN hmin' hμt hg hC hε
  /-- Step 3: the constant is bounded uniformly in the sample. -/
  have hK := integral_sq_mul_exp_abs_le_of_isMinimizer (Φ.sample x) (uniformFin N) (toLpFin y) ν₀
    hlam hβ ρN hρN hmin' hg hC
  have hA : min (‖toLpFin y‖ ^ 2 / lam ^ 2) (‖toLpFin y‖ ^ 2 / (4 * lam)) ≤ Ymax ^ 2 / lam ^ 2 :=
    (min_le_left _ _).trans (by gcongr)
  have hK' : 4 * Real.exp (2 * (C * (‖toLpFin y‖ / lam + √(2 * β / (π * lam))))) *
      Real.exp ((2 * C + ‖toLpFin y‖ / β) ^ 2 * (β / lam) / 2) ≤
        4 * Real.exp (2 * (C * (Ymax / lam + √(2 * β / (π * lam))))) *
          Real.exp ((2 * C + Ymax / β) ^ 2 * (β / lam) / 2) := by
    gcongr
  have hM : (0 : ℝ) < √M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  rw [signedIntegral_coeffMeasure ρN (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρN hρN).1 hg hC]
  filter_upwards [hev] with t ht
  refine ht.trans (add_le_add ?_ le_rfl)
  unfold staticChaosConst
  refine div_le_div_of_nonneg_right (add_le_add (add_le_add ?_ le_rfl) (hK.trans hK')) hM.le
  exact div_le_div_of_nonneg_right (add_le_add hA le_rfl) (by positivity)

end StageThree

/-! ### The three stages combined -/

/-- The threshold `M₀(ε) = max{⌈(6 C_g/ε)²⌉, 1}` for which `C_g/√M ≤ ε/6` when `M ≥ M₀`. -/
theorem staticChaosConst_div_sqrt_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) {M : ℕ}
    (hM : max ⌈(6 * K / ε) ^ 2⌉₊ 1 ≤ M) : K / √M ≤ ε / 6 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hMpos : (0 : ℝ) < √M := Real.sqrt_pos.mpr (by linarith)
  have h1 : (6 * K / ε) ^ 2 ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hM)
  have h2 : 6 * K / ε ≤ √M := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * K / ε)]
    exact Real.sqrt_le_sqrt h1
  rw [div_le_iff₀ hMpos]
  rw [div_le_iff₀ hε] at h2
  linarith

section ThreeStages

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] (Ymax : ℝ)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (f : X → ℝ) (f' : Lp ℝ 2 Q.fst) [Nonempty Z]
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- Stage (2) with the event of `cor:m3-convergence` recorded: for `N ≥ N₁`, with probability
at least `1 − δ`, `ω ∈ E'_δ` (so that `|y_i| ≤ Ymax` for all `i`) and
`|∫ g dΠρ_N^* − ∫ g dΠρ*| ≤ ε`. -/
theorem order_of_limits_stage_two_convEvent {lam β : ℝ} {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
    {ρN : ∀ N : ℕ, (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : ∀ N, EmpiricalMinimizers Φ lam β ν₀ (ρN N)) {C : ℝ} {m : ℕ}
    (hRad : ∀ N : ℕ, expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {g : Z → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ z, |g z| ≤ Cg)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N, N₁ ≤ N → 1 - δ ≤ (sampleLaw N Q).real {ω |
      ω ∈ convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs ∧
      |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          SignedMeasure.integral (coeffMeasure ρs) g| ≤ ε} := by
  have hr := (tendsto_coeffRate C Ymax lam β m δ).const_mul (2 * Cg)
  rw [mul_zero] at hr
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hr.eventually_le_const hε)
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN => ?_⟩
  have hN1 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  haveI : NeZero N := ⟨hN1.ne'⟩
  refine (convEvent_prob hS hcont hN1 hδ0 hδ1).trans (measureReal_mono fun ω hω => ⟨hω, ?_⟩)
  have htv := signedTV_coeffMeasure_sub_le_coeffRate hS hE (hRad N) hδ0 hδ1 hω
  refine (abs_signedIntegral_sub_le_signedTV (coeffMeasure (ρN N ω)) (coeffMeasure ρs) hg
    hCg).trans ?_
  calc 2 * Cg * signedTV (coeffMeasure (ρN N ω) - coeffMeasure ρs)
      ≤ 2 * Cg * coeffRate C Ymax lam β m δ N := mul_le_mul_of_nonneg_left htv (by positivity)
    _ ≤ ε := hN₀ N ((le_max_left _ _).trans hN)

/-- **`cor:order-of-limits-static`: the three stages combined, in the order "`t → ∞` at fixed
`M`, then `M → ∞`", under (E).** Assume (R) for `f' ∈ L²(P_X)`, the complexity bound, and let
`g` be bounded measurable, `ε > 0`, `δ ∈ (0, 1)`. There are `λ₀, κ₀ > 0` such that for every
`(λ, β)` with `λ ≤ λ₀`, `λ/β ≤ κ₀`, every population minimizer `ρ*`, every family of empirical
minimizers `ρ_N^*` and every family of laws `μ_t^{M,N}(ω)` ergodic to the empirical particle
Gibbs measures, there is `N₁` such that for `N ≥ N₁`, with probability at least `1 − δ` over the
sample, for every `M ≥ 1` and `ε' > 0`, eventually in `t`,
`𝔼_{μ_t} |∫ g dΠρ_θ − ∫ g u₀† dν₀| ≤ 2ε/3 + C_g(Ymax, λ, β)/√M + ε'`, i.e.
`limsup_{t→∞} 𝔼 |∫ g dΠρ_t^{M,N} − ∫ g u₀† dν₀| ≤ C^N_g/√M + 2ε/3`. -/
@[blueprint "cor:order-of-limits-static"
  (statement := /-- Assume the hypotheses of Theorem~\ref{thm:order-of-limits-two-stages} and
    let, for every sample and every $M\ge1$, $(\mu^{M,N}_t)_{t\ge0}$ be a family of laws on
    $\Theta^M$ ergodic to the empirical $M$-particle Gibbs measure (Assumption~(E); for the
    $M$-particle empirical noisy gradient descent this is the ergodic theorem). Let $g$ be
    bounded measurable, $\eps>0$ and $\delta\in(0,1)$. Then for the $(\lambda,\beta)$ and $N_1$
    of Theorem~\ref{thm:order-of-limits-two-stages}, on the event of probability at least
    $1-\delta$ over the sample, for every $M\ge1$
    \[
      \limsup_{t\to\infty}\E\Bigl|\int g\dd\Pi\rho_t^{M,N}-\int g\,u_0^\dagger\dd\nu_0\Bigr|
      \le\frac{C^N_g}{\sqrt M}+\frac{2\eps}3 ,
    \]
    in the form: for every $\eps'>0$, eventually in $t$,
    $\E_{\mu_t}|\int g\dd\Pi\rho_\theta-\int g\,u_0^\dagger\dd\nu_0|
    \le\frac{2\eps}3+\frac{C_g(\Ymax,\lambda,\beta)}{\sqrt M}+\eps'$, with the constant of
    Definition~\ref{def:static-chaos-const-sample}. (The triangle inequality
    \eqref{eq:three-stages} at fixed $(M,t)$, integrated over $\mu_t$: the second and third
    terms are deterministic on the event of stage (2) and bounded by $\eps/3$ each, and the
    first is Theorem~\ref{thm:order-of-limits-stage3}.) -/)]
theorem order_of_limits_three_stages (hf : Representable Φ Q.fst ν₀ f') {C : ℝ} {m : ℕ}
    (hRad : ∀ N : ℕ, expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {g : Z → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ z, |g z| ≤ Cg)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ lam₀ κ₀ : ℝ, 0 < lam₀ ∧ 0 < κ₀ ∧ ∀ lam β : ℝ, lam ≤ lam₀ → lam / β ≤ κ₀ →
      ∀ {ρs : Measure (ℝ × Z)}, PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs →
      ∀ {ρN : ∀ N : ℕ, (Fin N → X × ℝ) → Measure (ℝ × Z)},
        (∀ N, EmpiricalMinimizers Φ lam β ν₀ (ρN N)) →
      ∀ {μt : ∀ N : ℕ, (Fin N → X × ℝ) → ∀ M : ℕ, ℝ → Measure (Fin M → ℝ × Z)},
        (∀ (N : ℕ) [NeZero N] (ω : Fin N → X × ℝ) (M : ℕ),
          IsErgodicToParticleGibbs (μt N ω M) (sampleParticleGibbs Φ ω lam β ν₀ M)) →
      ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → 1 - δ ≤ (sampleLaw N Q).real {ω |
        ∀ M : ℕ, 0 < M → ∀ ε' : ℝ, 0 < ε' → ∀ᶠ t in atTop,
          ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 -
              ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀| ∂μt N ω M t ≤
            2 * ε / 3 + staticChaosConst Cg Ymax lam β / √M + ε'} := by
  obtain ⟨lam₀, κ₀, hlam₀, hκ₀, h1⟩ := order_of_limits_stage_one Φ Q.fst f' ν₀ hf hg hCg
    (by positivity : 0 < ε / 3)
  refine ⟨lam₀, κ₀, hlam₀, hκ₀, fun lam β hlam hκ ρs hS ρN hE μt hμ => ?_⟩
  haveI := hS.prob
  /-- Stage (1) at `(λ, β)`. -/
  have hstage1 := h1 lam β hS.lam_pos hS.β_pos hlam hκ ρs hS.prob hS.kl hS.min
  /-- Stage (2) at `(λ, β)`, on the event `E'_δ`. -/
  obtain ⟨N₁, hN₁1, hN₁⟩ := order_of_limits_stage_two_convEvent Φ Q Ymax ν₀ f f' hcont hS hE hRad
    hg hCg0 hCg (by positivity : 0 < ε / 3) hδ0 hδ1
  refine ⟨N₁, fun N hN => (hN₁ N hN).trans (measureReal_mono fun ω hω => ?_)⟩
  obtain ⟨hωE, hω⟩ := hω
  haveI : NeZero N := ⟨(lt_of_lt_of_le one_pos (hN₁1.trans hN)).ne'⟩
  intro M hM ε' hε'
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI := hE N |>.prob ω
  /-- Stage (3) for the sample `ω` (labels bounded by `Ymax` on `E'_δ`). -/
  have hstage3 := order_of_limits_stage_three Φ ω ν₀ hS.lam_pos hS.β_pos (ρN N ω) ((hE N).kl ω)
    ((hE N).min ω) hωE.1.1 (hμ N ω M) hg hCg hε'
  filter_upwards [hstage3] with t ht
  haveI := (hμ N ω M).1 t
  /-- The triangle inequality `eq:three-stages`, integrated over `μ_t`. -/
  set mN : ℝ := SignedMeasure.integral (coeffMeasure (ρN N ω)) g
  set u : ℝ := ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀
  have hdet : |mN - u| ≤ 2 * ε / 3 := by
    calc |mN - u| = |(mN - SignedMeasure.integral (coeffMeasure ρs) g) +
          (SignedMeasure.integral (coeffMeasure ρs) g - u)| := by congr 1; ring
      _ ≤ |mN - SignedMeasure.integral (coeffMeasure ρs) g| +
          |SignedMeasure.integral (coeffMeasure ρs) g - u| := abs_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add hω hstage1
      _ = 2 * ε / 3 := by ring
  have hint : Integrable (fun θ : Fin M → ℝ × Z =>
      |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - mN|) (μt N ω M t) := by
    have hQ := (hμ N ω M).2.2
    obtain ⟨Q₀, hQ₀⟩ := hQ
    obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
    have hsumabs : ∀ θ : Fin M → ℝ × Z, ∑ ℓ, |(θ ℓ).1| ≤ M + ∑ ℓ, (θ ℓ).1 ^ 2 := by
      intro θ
      calc ∑ ℓ, |(θ ℓ).1| ≤ ∑ ℓ, (1 + (θ ℓ).1 ^ 2) :=
            Finset.sum_le_sum fun ℓ _ => by
              nlinarith [sq_abs (θ ℓ).1, abs_nonneg (θ ℓ).1, sq_nonneg (|(θ ℓ).1| - 1)]
        _ = M + ∑ ℓ, (θ ℓ).1 ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hdom : Integrable (fun θ : Fin M → ℝ × Z =>
        Cg * ((1 / M : ℝ) * (M + ∑ ℓ, (θ ℓ).1 ^ 2)) + |mN|) (μt N ω M t) :=
      (Integrable.const_mul (Integrable.const_mul ((integrable_const _).add (hQ₀ t).1)
        (1 / M : ℝ)) Cg).add (integrable_const _)
    refine hdom.mono' (measurable_abs_avg_sub hg mN).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_avg_sub_le hCg mN θ).trans (add_le_add ?_ le_rfl)
    gcongr
    exact hsumabs θ
  calc ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - u| ∂μt N ω M t
      ≤ ∫ θ, (|(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - mN| + |mN - u|) ∂μt N ω M t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun θ => abs_nonneg _)
          (hint.add (integrable_const _)) (ae_of_all _ fun θ => ?_)
        calc |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - u|
            = |((1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - mN) + (mN - u)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
    _ = (∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - mN| ∂μt N ω M t) + |mN - u| := by
        rw [integral_add hint (integrable_const _), integral_const, probReal_univ,
          one_smul]
    _ ≤ (staticChaosConst Cg Ymax lam β / √M + ε') + 2 * ε / 3 := add_le_add ht hdet
    _ = 2 * ε / 3 + staticChaosConst Cg Ymax lam β / √M + ε' := by ring

/-- **`cor:order-of-limits-static`, the `limsup_M limsup_t` reading in `ε`-form.** Under the
hypotheses of `order_of_limits_three_stages`, there are moreover a sample-independent
`M₀ = M₀(ε; Ymax, λ, β, g)` such that on the same event, for every `M ≥ M₀`, eventually in `t`,
`𝔼_{μ_t} |∫ g dΠρ_θ − ∫ g u₀† dν₀| ≤ ε`: this is
`limsup_{M→∞} limsup_{t→∞} 𝔼 |∫ g dΠρ_t^{M,N} − ∫ g u₀† dν₀| ≤ 2ε/3 < ε`. -/
@[blueprint "cor:order-of-limits-static-limsup"
  (statement := /-- Under the hypotheses of Corollary~\ref{cor:order-of-limits-static}, since
    $C_g(\Ymax,\lambda,\beta)$ does not depend on the sample, there is
    $M_0=M_0(\eps;\Ymax,\lambda,\beta,g)$ such that on the same event of probability at least
    $1-\delta$, for every $M\ge M_0$, eventually in $t$,
    $\E_{\mu_t}\bigl|\int g\dd\Pi\rho_\theta-\int g\,u_0^\dagger\dd\nu_0\bigr|\le\eps$; that
    is,
    \[
      \limsup_{M\to\infty}\limsup_{t\to\infty}\E\Bigl|\int g\dd\Pi\rho_t^{M,N}
      -\int g\,u_0^\dagger\dd\nu_0\Bigr|\le\frac{2\eps}3<\eps .
    \]
    ($M_0:=\max\{\lceil(6C_g/\eps)^2\rceil,1\}$ gives $C_g/\sqrt M\le\eps/6$; take
    $\eps'=\eps/6$.) -/)]
theorem order_of_limits_three_stages_eps (hf : Representable Φ Q.fst ν₀ f') {C : ℝ} {m : ℕ}
    (hRad : ∀ N : ℕ, expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {g : Z → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ z, |g z| ≤ Cg)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ lam₀ κ₀ : ℝ, 0 < lam₀ ∧ 0 < κ₀ ∧ ∀ lam β : ℝ, lam ≤ lam₀ → lam / β ≤ κ₀ →
      ∀ {ρs : Measure (ℝ × Z)}, PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs →
      ∀ {ρN : ∀ N : ℕ, (Fin N → X × ℝ) → Measure (ℝ × Z)},
        (∀ N, EmpiricalMinimizers Φ lam β ν₀ (ρN N)) →
      ∀ {μt : ∀ N : ℕ, (Fin N → X × ℝ) → ∀ M : ℕ, ℝ → Measure (Fin M → ℝ × Z)},
        (∀ (N : ℕ) [NeZero N] (ω : Fin N → X × ℝ) (M : ℕ),
          IsErgodicToParticleGibbs (μt N ω M) (sampleParticleGibbs Φ ω lam β ν₀ M)) →
      ∃ N₁ M₀ : ℕ, ∀ N, N₁ ≤ N → 1 - δ ≤ (sampleLaw N Q).real {ω |
        ∀ M : ℕ, M₀ ≤ M → ∀ᶠ t in atTop,
          ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 -
              ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀| ∂μt N ω M t ≤ ε} := by
  obtain ⟨lam₀, κ₀, hlam₀, hκ₀, h⟩ := order_of_limits_three_stages Φ Q Ymax ν₀ f f' hcont hf hRad
    hg hCg0 hCg hε hδ0 hδ1
  refine ⟨lam₀, κ₀, hlam₀, hκ₀, fun lam β hlam hκ ρs hS ρN hE μt hμ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := h lam β hlam hκ hS hE hμ
  set K := staticChaosConst Cg Ymax lam β with hK_def
  have hK0 : 0 ≤ K := staticChaosConst_nonneg hS.lam_pos hS.β_pos
  refine ⟨N₁, max ⌈(6 * K / ε) ^ 2⌉₊ 1, fun N hN => (hN₁ N hN).trans
    (measureReal_mono fun ω hω M hM => ?_)⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
  filter_upwards [hω M hM0 (ε / 6) (by positivity)] with t ht
  have := staticChaosConst_div_sqrt_le hK0 hε hM
  linarith

end ThreeStages

end LeanTends2Ridgelet
