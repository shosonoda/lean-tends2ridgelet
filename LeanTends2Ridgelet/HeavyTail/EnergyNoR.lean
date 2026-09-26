import Mathlib
import Architect
import LeanTends2Ridgelet.HeavyTail.Resolvent
import LeanTends2Ridgelet.RegularizationLimit.Energy

/-!
# Energy comparison without representability

Section 12.4 of the paper, `prop:energy-no-R` and the abstract part of `cor:L-uniform`, for
the minimizer `ρ*` of the free energy `ℱ = L + β KL(·‖μ_U)` over `𝒟` (`lem:minimizer`), with
hidden marginal `ν*`, conditional mean amplitude `m* = −s*/λ` and `κ = λ/β`, and the resolvent
quadratic form `Q^{ν₀}_λ(f) = ⟪f, (K_{ν₀} + λ)⁻¹ f⟫` (`Qlam`, `Setting/Resolvent`):

* `prop:energy-no-R` (a): for every `u ∈ L²(ν₀)`,
  `L(ρ*) + β KL(ρ*‖μ_U) ≤ ½‖S_{ν₀} u − f‖² + (λ/2)‖u‖²` (`energy_le_tikhonov_of_isMinimizer`):
  the first step of the proof of `thm:m4-energy` (a) with the Gaussian-conditional competitor
  `ρ_{ν₀,u}` (`competitor_freeEnergy_general`, `lem:kl-gaussian-conditional`) for an arbitrary
  `u`, whose risk is `½‖S_{ν₀} u − f‖²` instead of `0`;
* (b): the infimum over `u` is attained at `u = R_{λ,ν₀} f` with value `(λ/2) Q^{ν₀}_λ(f)`
  (`tikhonov_value_eq` of `HeavyTail/Resolvent`), so `L(ρ*) + β KL(ρ*‖μ_U) ≤ (λ/2) Q^{ν₀}_λ(f)`
  (`energy_le_Qlam_of_isMinimizer`);
* (c): the consequences `‖r*‖² ≤ λ Q`, `KL(ρ*‖μ_U) ≤ (κ/2) Q`, `KL(ν*‖ν₀) ≤ (κ/2) Q` and
  `‖m*‖²_{L²(ν*)} ≤ Q` (`energy_consequences_no_R`), from the chain rule `thm:m4-energy` (b),
  whose proof uses only the Gaussian conditional structure of `thm:m1` and not (R);
* (d): under (R), `Q^{ν₀}_λ(f) ≤ ‖u₀†‖²` and `thm:m4-energy` (a) is recovered
  (`energy_le_of_representable`);
* `cor:L-uniform`, abstract form: for a sequence of hidden laws `ν_L` whose kernel operators
  converge in operator norm to the kernel operator `K_∞ = K_{Φ',ν'}` of another feature/hidden-law
  pair on the same `L²(P_X)`, `limsup_L [L(ρ*_L) + β KL(ρ*_L‖μ_U^{(L)})] ≤ (λ/2) Q^{(∞)}_λ(f)`,
  `limsup_L KL(ν*_L‖ν_L) ≤ (κ/2) Q^{(∞)}_λ(f)` and `limsup_L ‖m*_L‖²_{L²(ν*_L)} ≤ Q^{(∞)}_λ(f)`
  (`limsup_energy_le`, `limsup_klDiv_hiddenMarginal_le`, `limsup_norm_sq_meanAmpLp_le`), by
  (a)–(c) and `thm:order-of-limits-L` (a).  The concrete bound `Q^{(∞)}_λ(f) ≤ ‖f‖²_{ℋ_∞}` for
  `f ∈ H¹(−1,1)` is a later module.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']

/-! ### A limsup lemma -/

/-- If `0 ≤ a_L ≤ q_L` and `q_L → q_∞`, then `limsup a_L ≤ q_∞`. -/
theorem limsup_le_of_le_of_tendsto {a q : ℕ → ℝ} {q₀ : ℝ} (ha : ∀ L, 0 ≤ a L)
    (hle : ∀ L, a L ≤ q L) (hq : Tendsto q atTop (𝓝 q₀)) : limsup a atTop ≤ q₀ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) ha) ?_
  filter_upwards [hq.eventually_le_const (by linarith : q₀ < q₀ + ε)] with L hL
  exact (hle L).trans hL

/-! ### The competitor with an arbitrary coefficient -/

section Competitor

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
include hlam hβ

/-- **The competitor with an arbitrary `u`.** For `u ∈ L²(ν₀)`, the competitor
`ρ̃_u = ρ_{ν₀,u}` lies in `𝒟`, has realization `S_{ν₀} u`, risk `½‖S_{ν₀} u − f‖²`,
`KL(ρ̃_u‖μ_U) = (κ/2)‖u‖²` and free energy `½‖S_{ν₀} u − f‖² + (λ/2)‖u‖²`
(`lem:competitor-free-energy` without `S_{ν₀} u = f`). -/
@[blueprint "lem:ht-competitor-general"
  (statement := /-- Let $u\in L^2(\nu_0)$ be arbitrary and
    $\tilde\rho_u:=\rho_{\nu_0,u}=\nu_0\otimes\calN(u,\beta/\lambda)$ the competitor of
    \eqref{eq:competitor}. Then $\tilde\rho_u\in\calD$, $F_{\tilde\rho_u}=S_{\nu_0}u$,
    $L(\tilde\rho_u)=\frac12\|S_{\nu_0}u-f\|^2$,
    $\KL(\tilde\rho_u\|\mu_U)=\frac\lambda{2\beta}\|u\|^2_{L^2(\nu_0)}$ and
    $\calF(\tilde\rho_u)=\frac12\|S_{\nu_0}u-f\|^2+\frac\lambda2\|u\|^2_{L^2(\nu_0)}$
    (Lemma~\ref{lem:kl-gaussian-conditional} with $\nu=\nu_0$). -/)]
theorem competitor_freeEnergy_general (u : Lp ℝ 2 ν₀) :
    klDiv (gaussianConditional lam β ν₀ (u : Z → ℝ)) (gibbsRef lam β ν₀) ≠ ⊤ ∧
      realizationLp Φ P (gaussianConditional lam β ν₀ (u : Z → ℝ)) = synthesis Φ P ν₀ u ∧
      populationRisk Φ P f (gaussianConditional lam β ν₀ (u : Z → ℝ)) =
        1 / 2 * ‖synthesis Φ P ν₀ u - f‖ ^ 2 ∧
      (klDiv (gaussianConditional lam β ν₀ (u : Z → ℝ)) (gibbsRef lam β ν₀)).toReal =
        lam / β / 2 * ‖u‖ ^ 2 ∧
      freeEnergy Φ P f lam β ν₀ (gaussianConditional lam β ν₀ (u : Z → ℝ)) =
        1 / 2 * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + lam / 2 * ‖u‖ ^ 2 := by
  have hu : Measurable (u : Z → ℝ) := (Lp.stronglyMeasurable u).measurable
  set ρ' := gaussianConditional lam β ν₀ (u : Z → ℝ) with hρ'
  haveI : IsProbabilityMeasure ρ' := isProbabilityMeasure_gaussianConditional ν₀ hu
  /-- Step 1: `KL(ρ̃_u‖μ_U) = (κ/2)‖u‖²`. -/
  obtain ⟨hkl, hklval⟩ := klDiv_gaussianConditional_gibbsRef hlam hβ ν₀ hu (Lp.memLp u)
    Measure.AbsolutelyContinuous.rfl (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
  rw [klDiv_self, ENNReal.toReal_zero, zero_add, ← norm_sq_eq_integral_sq] at hklval
  /-- Step 2: `F_{ρ̃_u} = S_{ν₀} u`, so `L(ρ̃_u) = ½‖S_{ν₀} u − f‖²`. -/
  have hfst := integrable_fst_gaussianConditional ν₀ hlam hβ hu (Lp.memLp u)
  have hF : realizationLp Φ P ρ' = synthesis Φ P ν₀ u := by
    refine Lp.ext ?_
    filter_upwards [coeFn_realizationLp Φ P ρ' hfst, coeFn_synthesis Φ P ν₀ u] with x h1 h2
    rw [h1, h2, realization_gaussianConditional ν₀ hlam hβ Φ hu (Lp.memLp u)]
  have hL : populationRisk Φ P f ρ' = 1 / 2 * ‖synthesis Φ P ν₀ u - f‖ ^ 2 := by
    rw [populationRisk_eq Φ P f ρ' hfst]
    unfold residualLp
    rw [hF]
  refine ⟨hkl, hF, hL, hklval, ?_⟩
  unfold freeEnergy
  rw [hL, hklval]
  field_simp

end Competitor

/-! ### `prop:energy-no-R` -/

section EnergyNoR

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z))
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hmin

/-- **`prop:energy-no-R` (a), \eqref{eq:energy-no-R}.** For every `u ∈ L²(ν₀)`,
`L(ρ*) + β KL(ρ*‖μ_U) ≤ ½‖S_{ν₀} u − f‖² + (λ/2)‖u‖²` (minimality of `ρ*` against the
competitor `ρ̃_u`). -/
@[blueprint "prop:energy-no-R-a"
  (statement := /-- Assume (A1), (A3), (A4), (A5) and $f\in L^2(P_X)$. Let $\rho^*$ be the
    minimizer of $\calF$ (Lemma~\ref{lem:minimizer}). For every $u\in L^2(\nu_0)$,
    \[
      L(\rho^*)+\beta\,\KL(\rho^*\|\mu_U)\le\frac12\|S_{\nu_0}u-f\|^2_{L^2(P_X)}
      +\frac\lambda2\|u\|^2_{L^2(\nu_0)} .
    \]
    (In the proof of Theorem~\ref{thm:m4-energy-comparison}, take the competitor
    $\tilde\rho_u=\nu_0\otimes\calN(u,\beta/\lambda)$ for an arbitrary $u$:
    $L(\tilde\rho_u)=\frac12\|S_{\nu_0}u-f\|^2$ and
    $\KL(\tilde\rho_u\|\mu_U)=\frac\lambda{2\beta}\|u\|^2$, Lemma~\ref{lem:ht-competitor-general};
    minimality $\calF(\rho^*)\le\calF(\tilde\rho_u)$.) -/)]
theorem energy_le_tikhonov_of_isMinimizer (u : Lp ℝ 2 ν₀) :
    populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
      1 / 2 * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + lam / 2 * ‖u‖ ^ 2 := by
  obtain ⟨hkl, -, -, -, hF⟩ := competitor_freeEnergy_general Φ P f ν₀ hlam hβ u
  have hu : Measurable (u : Z → ℝ) := (Lp.stronglyMeasurable u).measurable
  haveI := isProbabilityMeasure_gaussianConditional ν₀ (lam := lam) (β := β) hu
  have hle := hmin _ ⟨inferInstance, hkl⟩
  rw [hF] at hle
  exact hle

/-- **`prop:energy-no-R` (b), \eqref{eq:energy-no-R-consequences}, first bound.** The infimum
over `u` is attained at `u = R_{λ,ν₀} f`, so `L(ρ*) + β KL(ρ*‖μ_U) ≤ (λ/2) Q^{ν₀}_λ(f)`. -/
@[blueprint "prop:energy-no-R-energy"
  (statement := /-- Under the hypotheses of Proposition~\ref{prop:energy-no-R-a}, the infimum of
    the right-hand side of \eqref{eq:energy-no-R} over $u\in L^2(\nu_0)$ is attained at
    $u=\Rlam{\nu_0}f$ with value $\frac\lambda2Q^{\nu_0}_\lambda(f)$
    (Proposition~\ref{prop:energy-no-R-b}), and therefore
    $L(\rho^*)+\beta\,\KL(\rho^*\|\mu_U)\le\frac\lambda2Q^{\nu_0}_\lambda(f)$. -/)]
theorem energy_le_Qlam_of_isMinimizer :
    populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
      lam / 2 * Qlam Φ P ν₀ lam f := by
  rw [← tikhonov_value_eq Φ P ν₀ hlam f]
  exact energy_le_tikhonov_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin _

/-- **`prop:energy-no-R` (d).** Under (R), `Q^{ν₀}_λ(f) ≤ ‖u₀†‖²` and `thm:m4-energy` (a) is
recovered: `L(ρ*) + β KL(ρ*‖μ_U) ≤ (λ/2)‖u₀†‖²`. -/
@[blueprint "prop:energy-no-R-d"
  (statement := /-- Under (R), $Q^{\nu_0}_\lambda(f)\le\|u_0^\dagger\|^2_{L^2(\nu_0)}$
    (Lemma~\ref{lem:range-sqrt-le}), and Theorem~\ref{thm:m4-energy-comparison}(a) is recovered:
    $L(\rho^*)+\beta\,\KL(\rho^*\|\mu_U)\le\frac\lambda2Q^{\nu_0}_\lambda(f)
    \le\frac\lambda2\|u_0^\dagger\|^2_{L^2(\nu_0)}$. -/)]
theorem energy_le_of_representable (hf : Representable Φ P ν₀ f) :
    Qlam Φ P ν₀ lam f ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 ∧
      populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
        lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have hQ := Qlam_le_norm_canonicalRidgelet_sq Φ P ν₀ hlam f hf
  refine ⟨hQ, (energy_le_Qlam_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin).trans ?_⟩
  gcongr

variable [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
include hρ

/-- **`prop:energy-no-R` (c), \eqref{eq:energy-no-R-consequences}.** `‖r*‖² ≤ λ Q^{ν₀}_λ(f)`,
`KL(ρ*‖μ_U) ≤ (κ/2) Q^{ν₀}_λ(f)`, `KL(ν*‖ν₀) ≤ (κ/2) Q^{ν₀}_λ(f)` and
`‖m*‖²_{L²(ν*)} ≤ Q^{ν₀}_λ(f)`, from the chain rule `thm:m4-energy` (b). -/
@[blueprint "prop:energy-no-R-c"
  (statement := /-- Under the hypotheses of Proposition~\ref{prop:energy-no-R-a}, with $\nu^*$
    the hidden marginal of $\rho^*$, $m^*$ its conditional mean amplitude and
    $\kappa=\lambda/\beta$,
    \[
      \|r^*\|^2_{L^2(P_X)}\le\lambda Q^{\nu_0}_\lambda(f),\qquad
      \KL(\rho^*\|\mu_U)\le\frac\kappa2Q^{\nu_0}_\lambda(f),\qquad
      \KL(\nu^*\|\nu_0)\le\frac\kappa2Q^{\nu_0}_\lambda(f),\qquad
      \|m^*\|^2_{L^2(\nu^*)}\le Q^{\nu_0}_\lambda(f),
    \]
    and $\|m^*\|^2_{L^2(\nu^*)}+\frac{2\beta}\lambda\KL(\nu^*\|\nu_0)+\frac2\lambda L(\rho^*)
    \le Q^{\nu_0}_\lambda(f)$. (The chain rule $\KL(\rho^*\|\mu_U)=\KL(\nu^*\|\nu_0)
    +\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}$ of Theorem~\ref{thm:m4-energy-chain}, whose proof uses
    only the Gaussian conditional structure of Theorem~\ref{thm:m1-decomposition} and not (R),
    substituted into Proposition~\ref{prop:energy-no-R-energy}.) -/)]
theorem energy_consequences_no_R :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f ∧
      (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤ lam / β / 2 * Qlam Φ P ν₀ lam f ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal ≤ lam / β / 2 * Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
        2 * β / lam * (klDiv (hiddenMarginal ρ) ν₀).toReal +
        2 / lam * populationRisk Φ P f ρ ≤ Qlam Φ P ν₀ lam f := by
  have h := energy_le_Qlam_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hK : 0 ≤ (klDiv ρ (gibbsRef lam β ν₀)).toReal := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ populationRisk Φ P f ρ := by rw [hL]; positivity
  have hchain := klDiv_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hM : 0 ≤ lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by positivity
  have hKν : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal := ENNReal.toReal_nonneg
  /-- The energy bound in the form `2 L(ρ*) + 2β KL(ν*‖ν₀) + λ‖m*‖² ≤ λ Q`. -/
  have hβK : β * (lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2) =
      lam / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by
    field_simp
  have hmain : 2 * populationRisk Φ P f ρ + 2 * β * (klDiv (hiddenMarginal ρ) ν₀).toReal +
      lam * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f := by
    rw [hchain, mul_add, hβK] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hβ.le hK]
  · have h2 : β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤ lam / 2 * Qlam Φ P ν₀ lam f := by
      linarith
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hlam.le (sq_nonneg ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖)]
  · have h3 : lam * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f := by
      nlinarith [mul_nonneg hβ.le hKν]
    exact le_of_mul_le_mul_left h3 hlam
  · have e : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
        2 * β / lam * (klDiv (hiddenMarginal ρ) ν₀).toReal + 2 / lam * populationRisk Φ P f ρ =
        (2 * populationRisk Φ P f ρ + 2 * β * (klDiv (hiddenMarginal ρ) ν₀).toReal +
          lam * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2) / lam := by
      field_simp
      ring
    rw [e, div_le_iff₀ hlam]
    linarith

end EnergyNoR

/-! ### `cor:L-uniform`, abstract form -/

section LUniform

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν']
  (ν : ℕ → Measure Z) [∀ L, IsProbabilityMeasure (ν L)] (ρ : ℕ → Measure (ℝ × Z))
  (hmin : ∀ L, ∀ ρ' ∈ Domain lam β (ν L),
    freeEnergy Φ P f lam β (ν L) (ρ L) ≤ freeEnergy Φ P f lam β (ν L) ρ')
  (hK : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖) atTop (𝓝 0))
include hlam hβ hmin hK

/-- **`cor:L-uniform`, abstract form, the energy.** For hidden laws `ν_L` with
`‖K_{ν_L} − K_∞‖ → 0`, where `K_∞ = K_{Φ',ν'}` is the kernel operator of another
feature/hidden-law pair on the same `L²(P_X)`, and minimizers `ρ*_L` of the free energies
`ℱ^{(L)}` (reference hidden law `ν_L`),
`limsup_L [L(ρ*_L) + β KL(ρ*_L‖μ_U^{(L)})] ≤ (λ/2) Q^{(∞)}_λ(f)` with
`Q^{(∞)}_λ(f) = ⟪f, (K_∞ + λ)⁻¹ f⟫`. -/
@[blueprint "cor:L-uniform-energy"
  (statement := /-- Let $(\nu_L)_L$ be hidden laws on $Z$ whose kernel operators converge in
    operator norm, $\|K_{\nu_L}-K_\infty\|\to0$, to the kernel operator $K_\infty=K_{\varphi',\nu'}$
    of another feature/hidden-law pair on the same $L^2(P_X)$; let $(\lambda,\beta)$ be fixed,
    $f\in L^2(P_X)$, and $\rho^*_L$ the minimizer of the free energy with reference hidden law
    $\nu_L$. Then
    \[
      \limsup_{L\to\infty}\Bigl[L(\rho^*_L)+\beta\,\KL(\rho^*_L\|\mu_U^{(L)})\Bigr]
      \le\frac\lambda2Q^{(\infty)}_\lambda(f),\qquad
      Q^{(\infty)}_\lambda(f):=\langle f,(K_\infty+\lambda)^{-1}f\rangle .
    \]
    In the setting of Corollary~\ref{cor:L-uniform}, $\nu_L=\tilde\nu_0^{(L)}$,
    $K_\infty=K^{(\infty)}$ and $Q^{(\infty)}_\lambda(f)\le\|f\|^2_{\calH_\infty}$ for
    $f\in H^1(-1,1)$. (Proposition~\ref{prop:energy-no-R-energy} for each $L$ and
    Theorem~\ref{thm:order-of-limits-L-a-limit}.) -/)]
theorem limsup_energy_le :
    limsup (fun L => populationRisk Φ P f (ρ L) + β * (klDiv (ρ L) (gibbsRef lam β (ν L))).toReal)
      atTop ≤ lam / 2 * Qlam Φ' P ν' lam f := by
  refine limsup_le_of_le_of_tendsto (q := fun L => lam / 2 * Qlam Φ P (ν L) lam f) ?_ ?_ ?_
  · intro L
    have h1 : 0 ≤ populationRisk Φ P f (ρ L) :=
      mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
    have h2 : 0 ≤ (klDiv (ρ L) (gibbsRef lam β (ν L))).toReal := ENNReal.toReal_nonneg
    positivity
  · exact fun L => energy_le_Qlam_of_isMinimizer Φ P f (ν L) hlam hβ (ρ L) (hmin L)
  · exact (tendsto_Qlam_of_tendsto_norm_kernelOp_sub Φ P Φ' ν' ν hlam hK f).const_mul _

variable [∀ L, IsProbabilityMeasure (ρ L)] (hρ : ∀ L, klDiv (ρ L) (gibbsRef lam β (ν L)) ≠ ⊤)
include hρ

/-- **`cor:L-uniform`, abstract form, the hidden marginals.**
`limsup_L KL(ν*_L‖ν_L) ≤ (κ/2) Q^{(∞)}_λ(f)`. -/
@[blueprint "cor:L-uniform-kl"
  (statement := /-- Under the hypotheses of Corollary~\ref{cor:L-uniform-energy}, with $\nu^*_L$
    the hidden marginal of $\rho^*_L$ and $\kappa=\lambda/\beta$,
    $\limsup_{L}\KL(\nu^*_L\|\nu_L)\le\frac\kappa2Q^{(\infty)}_\lambda(f)$
    (Proposition~\ref{prop:energy-no-R-c}). -/)]
theorem limsup_klDiv_hiddenMarginal_le :
    limsup (fun L => (klDiv (hiddenMarginal (ρ L)) (ν L)).toReal) atTop ≤
      lam / β / 2 * Qlam Φ' P ν' lam f := by
  refine limsup_le_of_le_of_tendsto (q := fun L => lam / β / 2 * Qlam Φ P (ν L) lam f)
    (fun L => ENNReal.toReal_nonneg) ?_ ?_
  · exact fun L =>
      (energy_consequences_no_R Φ P f (ν L) hlam hβ (ρ L) (hmin L) (hρ L)).2.2.1
  · exact (tendsto_Qlam_of_tendsto_norm_kernelOp_sub Φ P Φ' ν' ν hlam hK f).const_mul _

/-- **`cor:L-uniform`, abstract form, the amplitudes.**
`limsup_L ‖m*_L‖²_{L²(ν*_L)} ≤ Q^{(∞)}_λ(f)`. -/
@[blueprint "cor:L-uniform-amplitude"
  (statement := /-- Under the hypotheses of Corollary~\ref{cor:L-uniform-energy}, with $m^*_L$
    the conditional mean amplitude of $\rho^*_L$,
    $\limsup_{L}\|m^*_L\|^2_{L^2(\nu^*_L)}\le Q^{(\infty)}_\lambda(f)$
    (Proposition~\ref{prop:energy-no-R-c}); the right-hand sides of the three bounds do not
    depend on $L$. -/)]
theorem limsup_norm_sq_meanAmpLp_le :
    limsup (fun L => ‖meanAmpLp Φ P f lam (hiddenMarginal (ρ L)) (ρ L)‖ ^ 2) atTop ≤
      Qlam Φ' P ν' lam f := by
  refine limsup_le_of_le_of_tendsto (q := fun L => Qlam Φ P (ν L) lam f)
    (fun L => sq_nonneg _) ?_ ?_
  · exact fun L =>
      (energy_consequences_no_R Φ P f (ν L) hlam hβ (ρ L) (hmin L) (hρ L)).2.2.2.1
  · exact tendsto_Qlam_of_tendsto_norm_kernelOp_sub Φ P Φ' ν' ν hlam hK f

end LUniform

end LeanTends2Ridgelet
