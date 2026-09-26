import Mathlib
import Architect
import LeanTends2Ridgelet.Basic.Minimizer
import LeanTends2Ridgelet.ToMathlib.KLTight
import LeanTends2Ridgelet.ToMathlib.KLLowerSemicontinuous

/-!
# Existence of the minimizer of the free energy (direct method)

Lemma `lem:minimizer` (2), existence, of the paper (Section 2): for a feature map
`Φ : Feature X Z` that is continuous in the hidden parameter, a probability measure `P` on the
inputs, a target `f ∈ L²(P)`, `λ, β > 0` and a reference hidden law `ν₀` on a Polish space `Z`,
the free energy `ℱ = L + β KL(·‖μ_U)` has a minimizer on `𝒟 = {ρ : KL(ρ‖μ_U) < ∞}`
(`exists_freeEnergy_minimizer`).

The proof is the direct method of the calculus of variations, as in the paper:

* a minimizing sequence `ρₙ ∈ 𝒟` has `sup KL(ρₙ‖μ_U) ≤ C` since `ℱ ≥ β KL`;
* the sublevel sets of `KL(·‖μ_U)` are tight (`ToMathlib/KLTight`), so by Prokhorov's theorem
  a subsequence converges weakly to some `ρlim`, and `KL(ρlim‖μ_U) ≤ liminf KL(ρₙ‖μ_U)` by lower
  semicontinuity (`ToMathlib/KLLowerSemicontinuous`), so `ρlim ∈ 𝒟`;
* the second moments `∫ a² dρₙ` are uniformly bounded (`lem:moment`), so the realizations
  converge pointwise, `F_{ρₙ}(x) → F_{ρlim}(x)` (`tendsto_realization_of_tendsto`: truncate the
  amplitude by the continuous clamp `a ↦ max (−T) (min T a)`, whose error is at most
  `∫ a² dρ / T`), and are uniformly bounded, so `L(ρₙ) → L(ρlim)` by dominated convergence
  (`tendsto_populationRisk_of_tendsto`);
* hence `ℱ(ρlim) ≤ liminf ℱ(ρₙ) = inf ℱ`.

The topological assumptions on `Z` are `[TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]`
(so that `Θ = ℝ × Z` is Polish, which is where Prokhorov's theorem and the tightness of `μ_U`
are used) and the continuity of `z ↦ φ_z(x)` for every `x`; the paper's `Z = ℝ^{m+1}` with
`φ_{(w,b)}(x) = tanh(wᵀx − b)` satisfies both.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
  BoundedContinuousFunction
open scoped ENNReal NNReal

namespace LeanTends2Ridgelet

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Continuity of the realization and of the risk along weakly convergent sequences -/

section Continuity

/-- The error of clamping an amplitude to `[−T, T]` is at most `a²/T`. -/
@[blueprint "lem:clamp-error"
  (statement := /-- For $T>0$ and $a\in\R$, $|a-\max(-T,\min(T,a))|\le a^2/T$. -/)]
theorem abs_sub_clamp_le_sq_div {T : ℝ} (hT : 0 < T) (a : ℝ) :
    |a - max (-T) (min T a)| ≤ a ^ 2 / T := by
  rw [le_div_iff₀ hT]
  rcases le_or_gt a T with h1 | h1
  · rcases le_or_gt (-T) a with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero, zero_mul]
      positivity
    · rw [min_eq_right h1, max_eq_left h2.le, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (a + T), sq_nonneg a, sq_nonneg T]
  · rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (a - T), sq_nonneg a, sq_nonneg T]

variable [TopologicalSpace Z] [OpensMeasurableSpace Z]

/-- **Pointwise convergence of the realization.** If `ρₙ → ρ` weakly (as probability measures
on `Θ = ℝ × Z`), the feature is continuous in the hidden parameter and the second amplitude
moments are uniformly bounded, then `F_{ρₙ}(x) → F_ρ(x)` for every `x`. -/
@[blueprint "lem:realization-tendsto-weak"
  (statement := /-- Let $Z$ be a topological space with its Borel $\sigma$-algebra, let
    $z\mapsto\varphi_z(x)$ be continuous for every $x$, and let $\rho_n\to\rho$ weakly in
    $\calP(\Theta)$ with $\sup_n\int a^2\dd\rho_n\le C$ and $\int a^2\dd\rho\le C$. Then
    $F_{\rho_n}(x)\to F_\rho(x)$ for every $x\in\calX$. Proof: for $T>0$ the function
    $\theta\mapsto\max(-T,\min(T,a))\,\varphi_z(x)$ is bounded and continuous, and replacing
    $a$ by its clamped value changes $F_\rho(x)$ by at most $\int a^2\dd\rho/T\le C/T$
    (Lemma~\ref{lem:clamp-error}). -/)]
theorem tendsto_realization_of_tendsto (Φ : Feature X Z)
    (hcont : ∀ x, Continuous fun z => Φ z x)
    {ρs : ℕ → ProbabilityMeasure (ℝ × Z)} {ρ : ProbabilityMeasure (ℝ × Z)}
    (hρ : Tendsto ρs atTop (𝓝 ρ)) {C : ℝ}
    (hsq : ∀ n, Integrable (fun θ : ℝ × Z => θ.1 ^ 2) (ρs n : Measure (ℝ × Z)))
    (hsq' : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) (ρ : Measure (ℝ × Z)))
    (hC : ∀ n, ∫ θ, θ.1 ^ 2 ∂(ρs n : Measure (ℝ × Z)) ≤ C)
    (hC' : ∫ θ, θ.1 ^ 2 ∂(ρ : Measure (ℝ × Z)) ≤ C) (x : X) :
    Tendsto (fun n => realization Φ (ρs n) x) atTop (𝓝 (realization Φ ρ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  /-- Step 1: the truncation level `T = 4 max(C,1)/ε` and the bounded continuous test function
  `h_T(θ) = max (−T) (min T a) φ_z(x)`. -/
  set C₁ : ℝ := max C 1 with hC₁_def
  have hC₁ : 0 < C₁ := lt_max_of_lt_right one_pos
  set T : ℝ := 4 * C₁ / ε with hT_def
  have hT : 0 < T := by positivity
  have hclamp : ∀ a : ℝ, |max (-T) (min T a)| ≤ T := fun a => by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let hT' : (ℝ × Z) →ᵇ ℝ := ofNormedAddCommGroup (fun θ => max (-T) (min T θ.1) * Φ θ.2 x)
    ((continuous_const.max (continuous_const.min continuous_fst)).mul
      ((hcont x).comp continuous_snd)) T fun θ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |max (-T) (min T θ.1)| * |Φ θ.2 x| ≤ T * 1 := by
            gcongr
            · exact hclamp _
            · exact Φ.abs_apply_le_one _ _
        _ = T := mul_one T
  have hT'_apply : ∀ θ, hT' θ = max (-T) (min T θ.1) * Φ θ.2 x := fun θ => rfl
  /-- Step 2: for every probability measure `σ` with `∫ a² dσ ≤ C`,
  `|F_σ(x) − ∫ h_T dσ| ≤ ∫ a²/T dσ ≤ C₁/T = ε/4`. -/
  have key : ∀ (σ : Measure (ℝ × Z)) [IsProbabilityMeasure σ],
      Integrable (fun θ : ℝ × Z => θ.1 ^ 2) σ → ∫ θ, θ.1 ^ 2 ∂σ ≤ C →
      |realization Φ σ x - ∫ θ, hT' θ ∂σ| ≤ ε / 4 := by
    intro σ _ hσ hσC
    have hfst : Integrable (fun θ : ℝ × Z => θ.1) σ := integrable_fst_of_integrable_sq σ hσ
    have h1 : Integrable (fun θ : ℝ × Z => θ.1 * Φ θ.2 x) σ :=
      integrable_fst_mul_feature Φ σ hfst x
    have h2 : Integrable (fun θ : ℝ × Z => hT' θ) σ := hT'.integrable σ
    unfold realization
    rw [← integral_sub h1 h2]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ θ, |θ.1 * Φ θ.2 x - hT' θ| ∂σ ≤ ∫ θ, θ.1 ^ 2 / T ∂σ := by
          refine integral_mono (h1.sub h2).abs (hσ.div_const T) fun θ => ?_
          rw [hT'_apply, ← sub_mul, abs_mul]
          calc |θ.1 - max (-T) (min T θ.1)| * |Φ θ.2 x| ≤ θ.1 ^ 2 / T * 1 := by
                gcongr
                · exact abs_sub_clamp_le_sq_div hT _
                · exact Φ.abs_apply_le_one _ _
            _ = θ.1 ^ 2 / T := mul_one _
      _ = (∫ θ, θ.1 ^ 2 ∂σ) / T := integral_div _ _
      _ ≤ C₁ / T := by gcongr; exact hσC.trans (le_max_left _ _)
      _ = ε / 4 := by rw [hT_def]; field_simp
  /-- Step 3: weak convergence gives `|∫ h_T dρₙ − ∫ h_T dρ| < ε/2` for `n` large, and the
  triangle inequality concludes. -/
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ hT') (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  rw [Real.dist_eq] at hn' ⊢
  have ha := key (ρs n) (hsq n) (hC n)
  have hb := key ρ hsq' hC'
  rw [abs_sub_comm] at hb
  have hsplit : realization Φ (ρs n) x - realization Φ ρ x =
      (realization Φ (ρs n) x - ∫ θ, hT' θ ∂(ρs n : Measure (ℝ × Z))) +
        (∫ θ, hT' θ ∂(ρs n : Measure (ℝ × Z)) - ∫ θ, hT' θ ∂(ρ : Measure (ℝ × Z))) +
        (∫ θ, hT' θ ∂(ρ : Measure (ℝ × Z)) - realization Φ ρ x) := by ring
  rw [hsplit]
  linarith [abs_add_three (realization Φ (ρs n) x - ∫ θ, hT' θ ∂(ρs n : Measure (ℝ × Z)))
    (∫ θ, hT' θ ∂(ρs n : Measure (ℝ × Z)) - ∫ θ, hT' θ ∂(ρ : Measure (ℝ × Z)))
    (∫ θ, hT' θ ∂(ρ : Measure (ℝ × Z)) - realization Φ ρ x)]

/-- **Continuity of the population risk along weakly convergent sequences** with uniformly
bounded second amplitude moments: `L(ρₙ) → L(ρ)` (dominated convergence, since
`|F_{ρₙ}| ≤ √C`). -/
@[blueprint "lem:risk-tendsto-weak"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:realization-tendsto-weak}, for
    $P_X\in\calP(\calX)$ and $f\in L^2(P_X)$, $L(\rho_n)\to L(\rho)$. Proof:
    $F_{\rho_n}(x)\to F_\rho(x)$ pointwise and $|F_{\rho_n}|\le\sqrt C$, so
    $(F_{\rho_n}-f)^2\le2C+2f^2\in L^1(P_X)$ and dominated convergence applies. -/)]
theorem tendsto_populationRisk_of_tendsto (Φ : Feature X Z)
    (hcont : ∀ x, Continuous fun z => Φ z x) (P : Measure X) [IsProbabilityMeasure P]
    (f : Lp ℝ 2 P)
    {ρs : ℕ → ProbabilityMeasure (ℝ × Z)} {ρ : ProbabilityMeasure (ℝ × Z)}
    (hρ : Tendsto ρs atTop (𝓝 ρ)) {C : ℝ}
    (hsq : ∀ n, Integrable (fun θ : ℝ × Z => θ.1 ^ 2) (ρs n : Measure (ℝ × Z)))
    (hsq' : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) (ρ : Measure (ℝ × Z)))
    (hC : ∀ n, ∫ θ, θ.1 ^ 2 ∂(ρs n : Measure (ℝ × Z)) ≤ C)
    (hC' : ∫ θ, θ.1 ^ 2 ∂(ρ : Measure (ℝ × Z)) ≤ C) :
    Tendsto (fun n => populationRisk Φ P f (ρs n)) atTop (𝓝 (populationRisk Φ P f ρ)) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun θ => sq_nonneg _).trans hC'
  /-- Step 1: the uniform bound `F_σ(x)² ≤ ∫ a² dσ ≤ C`. -/
  have hbound : ∀ (σ : Measure (ℝ × Z)) [IsProbabilityMeasure σ],
      Integrable (fun θ : ℝ × Z => θ.1 ^ 2) σ → ∫ θ, θ.1 ^ 2 ∂σ ≤ C →
      ∀ x, realization Φ σ x ^ 2 ≤ C := by
    intro σ _ hσ hσC x
    have h1 := abs_realization_le Φ σ (integrable_fst_of_integrable_sq σ hσ) x
    have h2 := integral_abs_fst_le_sqrt σ hσ
    have h3 : |realization Φ σ x| ≤ √C := h1.trans (h2.trans (Real.sqrt_le_sqrt hσC))
    calc realization Φ σ x ^ 2 = |realization Φ σ x| ^ 2 := (sq_abs _).symm
      _ ≤ (√C) ^ 2 := by gcongr
      _ = C := Real.sq_sqrt hC0
  /-- Step 2: dominated convergence with the bound `2C + 2f²`. -/
  have hf2 : Integrable (fun x => (f : X → ℝ) x ^ 2) P := (Lp.memLp f).integrable_sq
  unfold populationRisk
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence (fun x => 2 * C + 2 * (f : X → ℝ) x ^ 2)
    (fun n => ((measurable_realization Φ _).aestronglyMeasurable.sub
      (Lp.aestronglyMeasurable f)).pow 2)
    ((integrable_const _).add (hf2.const_mul 2)) (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hbound (ρs n) (hsq n) (hC n) x
    nlinarith [sq_nonneg (realization Φ (ρs n) x + f x)]
  · exact ((tendsto_realization_of_tendsto Φ hcont hρ hsq hsq' hC hC' x).sub
      tendsto_const_nhds).pow 2

end Continuity

/-! ### Existence of the minimizer -/

section Existence

variable [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
  (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **`lem:minimizer` (2), existence.** The free energy has a minimizer on the domain
(direct method). -/
@[blueprint "lem:minimizer-existence"
  (statement := /-- Let $Z$ be a Polish space with its Borel $\sigma$-algebra, let
    $z\mapsto\varphi_z(x)$ be continuous for every $x$ (both hold under (A3)--(A5)), and let
    $f\in L^2(P_X)$. Then the free energy $\calF$ has a minimizer on $\calD$: there is
    $\rho^*\in\calD$ with $\calF(\rho^*)\le\calF(\rho)$ for all $\rho\in\calD$. (Direct method:
    tightness of the sublevel sets of $\KL(\cdot\|\mu_U)$, lower semicontinuity of $\KL$,
    Prokhorov, and continuity of $L$ along weakly convergent sequences with uniformly bounded
    second amplitude moments.) -/)]
theorem exists_freeEnergy_minimizer (hcont : ∀ x, Continuous fun z => Φ z x)
    (hlam : 0 < lam) (hβ : 0 < β) :
    ∃ ρ ∈ Domain lam β ν₀, ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ' := by
  /-- Step 1: the free energy is nonnegative, the domain contains `μ_U`; let `m` be the
  infimum of `ℱ` on `𝒟`. -/
  have hL0 : ∀ ρ : Measure (ℝ × Z), 0 ≤ populationRisk Φ P f ρ := fun ρ =>
    mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  have hF0 : ∀ ρ : Measure (ℝ × Z), 0 ≤ freeEnergy Φ P f lam β ν₀ ρ := fun ρ =>
    add_nonneg (hL0 ρ) (mul_nonneg hβ.le ENNReal.toReal_nonneg)
  set S : Set ℝ := freeEnergy Φ P f lam β ν₀ '' Domain lam β ν₀ with hS_def
  have hSne : S.Nonempty :=
    ⟨_, gibbsRef lam β ν₀, ⟨inferInstance, by rw [klDiv_self]; exact ENNReal.zero_ne_top⟩, rfl⟩
  have hS0 : ∀ y ∈ S, 0 ≤ y := by rintro _ ⟨ρ, -, rfl⟩; exact hF0 ρ
  have hSbdd : BddBelow S := ⟨0, hS0⟩
  set m : ℝ := sInf S with hm_def
  have hm0 : 0 ≤ m := Real.sInf_nonneg hS0
  have hm_le : ∀ ρ ∈ Domain lam β ν₀, m ≤ freeEnergy Φ P f lam β ν₀ ρ := fun ρ hρ =>
    csInf_le hSbdd ⟨ρ, hρ, rfl⟩
  /-- Step 2: a minimizing sequence `ρₙ ∈ 𝒟` with `ℱ(ρₙ) < m + 1/(n+1)`, so `ℱ(ρₙ) → m`. -/
  have hseq : ∀ n : ℕ, ∃ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf S < m + 1 / ((n : ℝ) + 1) := by
      rw [← hm_def]; linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    obtain ⟨_, ⟨ρ, hρ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne hlt
    exact ⟨ρ, hρ, hlt⟩
  choose ρs hρs hFρs using hseq
  haveI : ∀ n, IsProbabilityMeasure (ρs n) := fun n => (hρs n).1
  have hkl_ne : ∀ n, klDiv (ρs n) (gibbsRef lam β ν₀) ≠ ⊤ := fun n => (hρs n).2
  have hFlim : Tendsto (fun n => freeEnergy Φ P f lam β ν₀ (ρs n)) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => hm_le _ (hρs n)) (fun n => (hFρs n).le)
    simpa using (tendsto_const_nhds (x := m)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  /-- Step 3: the uniform bounds `KL(ρₙ‖μ_U) ≤ C := (m + 1)/β` (since `ℱ ≥ β KL`) and
  `∫ a² dρₙ ≤ C' := (4β/λ)(C + ½ log 2)` (`lem:moment`). -/
  set C : ℝ := (m + 1) / β with hC_def
  have hC0 : 0 ≤ C := div_nonneg (by linarith) hβ.le
  have hkl_toReal : ∀ n, (klDiv (ρs n) (gibbsRef lam β ν₀)).toReal ≤ C := by
    intro n
    rw [hC_def, le_div_iff₀ hβ]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 := hFρs n
    unfold freeEnergy at h2
    linarith [hL0 (ρs n)]
  have hkl_le : ∀ n, klDiv (ρs n) (gibbsRef lam β ν₀) ≤ ENNReal.ofReal C := fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (hkl_ne n) hC0).mpr (hkl_toReal n)
  set C' : ℝ := 4 * β / lam * (C + 1 / 2 * Real.log 2) with hC'_def
  have hsq_le : ∀ (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ],
      klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤ → (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤ C →
      ∫ θ, θ.1 ^ 2 ∂ρ ≤ C' := by
    intro ρ _ hρ hρC
    refine (integral_fst_sq_le_of_klDiv_ne_top_half hlam hβ ν₀ ρ hρ).trans ?_
    rw [hC'_def]
    gcongr
  /-- Step 4: tightness of `{ρₙ}` and Prokhorov's theorem: a subsequence `ρ_{φ n}` converges
  weakly to some `ρlim`. -/
  let ρP : ℕ → ProbabilityMeasure (ℝ × Z) := fun n => ⟨ρs n, (hρs n).1⟩
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (ℝ × Z)) : Measure (ℝ × Z)) | ν ∈ Set.range ρP} := by
    refine (isTightMeasureSet_of_klDiv_le_of_polishSpace (μ := gibbsRef lam β ν₀) C).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨(hρs n).1, hkl_le n⟩
  obtain ⟨ρlim, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    fun n => subset_closure (Set.mem_range_self (f := ρP) n)
  /-- Step 5: lower semicontinuity, `KL(ρlim‖μ_U) ≤ liminf KL(ρ_{φ n}‖μ_U) ≤ C`: `ρlim ∈ 𝒟`. -/
  have hlsc' := klDiv_le_liminf_of_tendsto hlim (gibbsRef lam β ν₀)
  have hlsc : klDiv (ρlim : Measure (ℝ × Z)) (gibbsRef lam β ν₀) ≤
      liminf (fun n => klDiv (ρs (φ n)) (gibbsRef lam β ν₀)) atTop := hlsc'
  have hklLim_le : klDiv (ρlim : Measure (ℝ × Z)) (gibbsRef lam β ν₀) ≤ ENNReal.ofReal C := by
    refine hlsc.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hkl_le (φ n))
  have hklLim : klDiv (ρlim : Measure (ℝ × Z)) (gibbsRef lam β ν₀) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hklLim_le
  have hklLim_toReal : (klDiv (ρlim : Measure (ℝ × Z)) (gibbsRef lam β ν₀)).toReal ≤ C :=
    ENNReal.toReal_le_of_le_ofReal hC0 hklLim_le
  /-- Step 6: continuity of the risk along the subsequence, `L(ρ_{φ n}) → L(ρlim)`. -/
  have hL' := tendsto_populationRisk_of_tendsto Φ hcont P f hlim (C := C')
    (fun n => integrable_fst_sq_of_klDiv_ne_top hlam hβ ν₀ (ρs (φ n)) (hkl_ne (φ n)))
    (integrable_fst_sq_of_klDiv_ne_top hlam hβ ν₀ ρlim hklLim)
    (fun n => hsq_le (ρs (φ n)) (hkl_ne (φ n)) (hkl_toReal (φ n)))
    (hsq_le ρlim hklLim hklLim_toReal)
  have hL : Tendsto (fun n => populationRisk Φ P f (ρs (φ n))) atTop
      (𝓝 (populationRisk Φ P f ρlim)) := hL'
  /-- Step 7: `KL(ρ_{φ n}‖μ_U) = (ℱ(ρ_{φ n}) − L(ρ_{φ n}))/β → k := (m − L(ρlim))/β`, and by
  lower semicontinuity `KL(ρlim‖μ_U) ≤ k`. -/
  have hFlim' : Tendsto (fun n => freeEnergy Φ P f lam β ν₀ (ρs (φ n))) atTop (𝓝 m) :=
    hFlim.comp hφ.tendsto_atTop
  set k : ℝ := (m - populationRisk Φ P f ρlim) / β with hk_def
  have hk : Tendsto (fun n => (klDiv (ρs (φ n)) (gibbsRef lam β ν₀)).toReal) atTop (𝓝 k) := by
    have : (fun n => (klDiv (ρs (φ n)) (gibbsRef lam β ν₀)).toReal) = fun n =>
        (freeEnergy Φ P f lam β ν₀ (ρs (φ n)) - populationRisk Φ P f (ρs (φ n))) / β := by
      funext n
      unfold freeEnergy
      field_simp
      ring
    rw [this]
    exact (hFlim'.sub hL).div_const β
  have hk0 : 0 ≤ k := ge_of_tendsto' hk fun n => ENNReal.toReal_nonneg
  have hklLim_le' : klDiv (ρlim : Measure (ℝ × Z)) (gibbsRef lam β ν₀) ≤ ENNReal.ofReal k := by
    refine hlsc.trans (le_of_eq (Tendsto.liminf_eq ?_))
    refine (ENNReal.tendsto_ofReal hk).congr fun n => ?_
    exact ENNReal.ofReal_toReal (hkl_ne (φ n))
  /-- Step 8: `ℱ(ρlim) = L(ρlim) + β KL(ρlim‖μ_U) ≤ L(ρlim) + β k = m ≤ ℱ(ρ')` for all `ρ' ∈ 𝒟`. -/
  refine ⟨ρlim, ⟨inferInstance, hklLim⟩, fun ρ' hρ' => ?_⟩
  refine le_trans ?_ (hm_le ρ' hρ')
  have h1 := ENNReal.toReal_le_of_le_ofReal hk0 hklLim_le'
  unfold freeEnergy
  calc populationRisk Φ P f ρlim + β * (klDiv (ρlim : Measure (ℝ × Z)) (gibbsRef lam β ν₀)).toReal
      ≤ populationRisk Φ P f ρlim + β * k := by gcongr
    _ = m := by rw [hk_def]; field_simp; ring

end Existence

end LeanTends2Ridgelet
