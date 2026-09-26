import Mathlib
import Architect
import LeanTends2Ridgelet.SampleThreshold.EmpiricalGibbs
import LeanTends2Ridgelet.SampleThreshold.UniformDeviation
import LeanTends2Ridgelet.Setting.SampleThreshold
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# The sample-size threshold (`thm:m3`, `cor:m3-threshold`, `cor:m3-convergence`)

Section 5 of the paper.  For the population Gibbs minimizer `ρ*` (of the free energy
`ℱ = L + β KL(·‖μ_U)` with target the regression function `f = 𝔼[Y ∣ X]`) and the empirical
Gibbs minimizer `ρ_N^*(ω)` (of `ℱ_N = L_N + β KL(·‖μ_U)` on the sample `ω`), with
`B = Ymax/λ + √(2β/(πλ))` and

  `Δ_N(δ) = 4B(B + Ymax) \Rad_N(Φ) + (B + Ymax)² √(log(2/δ)/(2N))`,

the main estimate `thm:m3` states that with probability at least `1 − δ`

  `½‖F_{ρ_N^*} − F_{ρ*}‖²_{L²(P_X)} + β KL(ρ_N^*‖ρ*) ≤ Δ_N(δ)` and
  `½‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖²_N + β KL(ρ*‖ρ_N^*) ≤ Δ_N(δ)`.

The proof only uses (i) that both minimizers lie in the deterministic class `𝒫_B`
(`lem:empirical-gibbs`(c)), (ii) the uniform deviation over `𝒫_B` (`lem:uniform-deviation`)
and (iii) minimality together with the quadratic expansions (`lem:quadratic-expansion`).
The corollaries give the sample-size threshold `N₀(ε, δ)` for `KL ≤ ε` (`cor:m3-threshold`)
and the convergence of the learned quantities (`cor:m3-convergence`): total variation of the
minimizers and of their hidden marginals (Pinsker), uniform convergence of the regularized
ridgelet transforms, of the realizations and of the coefficient measures.

Design decisions:

* the setting is bundled in the `Prop`-structures `PopulationMinimizer` (data law `Q`, bounded
  labels, regression function, the population minimizer) and `EmpiricalMinimizers` (an
  empirical minimizer for every sample); the bound `‖f‖_{L²(P_X)} ≤ Ymax` is derived from
  `|f| ≤ Ymax`;
* the good event `E_δ` (`goodEvent`) is the intersection of the event of
  `lem:uniform-deviation` with the full-measure set of samples with `|y_i| ≤ Ymax`; it is a
  measurable set (through the countable representation of the clipped deviation), which is what
  allows intersecting it with the event of `lem:GN` in `cor:m3-convergence`;
* the complexity bound `\Rad_N(Φ) ≤ C_P √((m+1)/N)` (`lem:tanh-complexity`) enters the rate
  statements as a hypothesis `hRad`, so that they apply to any feature class with such a bound;
* the total variation norm of a signed measure (coefficient measures) is
  `‖μ‖_TV = ½|μ|(Z)`, the convention of the paper (`signedTV`, `ToMathlib/Pinsker.lean`), which
  agrees with `tvDist` for differences of probability measures; the general lemmas on total
  variation (data processing `tvDist_map_le`, the Hahn-set bound `signedTV_le`) and the union
  bound `measureReal_inter_ge` live in `ToMathlib/Pinsker.lean`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

section Setting

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} {f : X → ℝ} {f' : Lp ℝ 2 Q.fst} {ρs : Measure (ℝ × Z)}

/-- The `L²(P_X)` norm of the regression function is at most `Ymax`. -/
theorem PopulationMinimizer.norm_le (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs) :
    ‖f'‖ ≤ Ymax := by
  rw [Lp.norm_def]
  apply ENNReal.toReal_le_of_le_ofReal hS.nonneg
  calc eLpNorm (f' : X → ℝ) 2 Q.fst
      ≤ Q.fst Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal Ymax :=
        eLpNorm_le_of_ae_bound (hS.ae_eq.mono fun x hx => by
          rw [hx, Real.norm_eq_abs]; exact hS.bound x)
    _ = ENNReal.ofReal Ymax := by simp

omit [IsProbabilityMeasure Q] in
/-- The moment bound `B` is positive. -/
theorem PopulationMinimizer.momentBound_pos
    (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs) : 0 < momentBound lam β Ymax := by
  have h1 : 0 ≤ Ymax / lam := div_nonneg hS.nonneg hS.lam_pos.le
  have h2 : 0 < √(2 * β / (π * lam)) :=
    Real.sqrt_pos.mpr (div_pos (by linarith [hS.β_pos]) (mul_pos Real.pi_pos hS.lam_pos))
  unfold momentBound
  linarith

/-- The population minimizer lies in `𝒫_B`, `B = Ymax/λ + √(2β/(πλ))`
(`lem:empirical-gibbs`(c)). -/
@[blueprint "lem:m3-population-mem-PB"
  (statement := /-- $\rho^*\in\calP_B$ (Lemma~\ref{lem:empirical-gibbs}(c)). -/)]
theorem PopulationMinimizer.mem_PB [IsProbabilityMeasure ν₀]
    (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs) : ρs ∈ PB (momentBound lam β Ymax) := by
  haveI := hS.prob
  exact ⟨inferInstance, (integrable_fst_of_klDiv_ne_top hS.lam_pos hS.β_pos ν₀ ρs hS.kl).1,
    (moments_of_isMinimizer_of_norm_le Φ Q.fst f' ν₀ hS.lam_pos hS.β_pos ρs hS.kl hS.min
      hS.norm_le).1⟩

variable {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}

/-- On a sample with `|y_i| ≤ Ymax`, the empirical minimizer lies in `𝒫_B`
(`lem:empirical-gibbs`(c)). -/
@[blueprint "lem:m3-empirical-mem-PB"
  (statement := /-- If $|y_i|\le\Ymax$ for all $i$ then $\rho_N^*(\omega)\in\calP_B$
    (Lemma~\ref{lem:empirical-gibbs}(c)). -/)]
theorem EmpiricalMinimizers.mem_PB [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
    (hE : EmpiricalMinimizers Φ lam β ν₀ ρN) {ω : Fin N → X × ℝ} (hω : ∀ k, |(ω k).2| ≤ Ymax) :
    ρN ω ∈ PB (momentBound lam β Ymax) := by
  haveI := hE.prob ω
  exact ⟨inferInstance, (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ (ρN ω) (hE.kl ω)).1,
    (moments_of_isEmpMinimizer Φ (fun i => (ω i).1) (fun i => (ω i).2) ν₀ hlam hβ (ρN ω)
      (hE.kl ω) (hE.min ω) hω).1⟩

end Setting

/-! ### The uniform deviations bound the deviation of every `ρ ∈ 𝒫_B` -/

section Deviation

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {Ymax B : ℝ}
  (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (hYm : 0 ≤ Ymax) {N : ℕ} {ω : Fin N → X × ℝ}
  (hω : ∀ k, |(ω k).2| ≤ Ymax)

include hY hYm hω

/-- For `ρ ∈ 𝒫_B`, `L̃(ρ) − L_N(ρ) ≤ G₊(ω)` (on samples with bounded labels). -/
theorem tildeRisk_sub_sampleRisk_le_uniformDevPlus {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) :
    tildeRisk Φ Q ρ - sampleRisk Φ ω ρ ≤ uniformDevPlus Φ Q B ω := by
  rw [uniformDevPlus_eq_cdevPlus Φ Q hY B ω hω, tildeRisk_eq_integral_lossClass Φ Q hY,
    sampleRisk_eq_sum_lossClass Φ ω hω]
  unfold cdevPlus
  exact le_ciSup (f := fun ρ : PB (Z := Z) B =>
    ∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k))
    ⟨(B + Ymax) ^ 2 / 2, by
      rintro _ ⟨ρ', rfl⟩; exact (le_abs_self _).trans (abs_devFun_le Φ hYm Q ω ρ'.2)⟩ ⟨ρ, hρ⟩

/-- For `ρ ∈ 𝒫_B`, `L_N(ρ) − L̃(ρ) ≤ G₋(ω)` (on samples with bounded labels). -/
theorem sampleRisk_sub_tildeRisk_le_uniformDevMinus {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) :
    sampleRisk Φ ω ρ - tildeRisk Φ Q ρ ≤ uniformDevMinus Φ Q B ω := by
  rw [uniformDevMinus_eq_cdevMinus Φ Q hY B ω hω, tildeRisk_eq_integral_lossClass Φ Q hY,
    sampleRisk_eq_sum_lossClass Φ ω hω]
  unfold cdevMinus
  exact le_ciSup (f := fun ρ : PB (Z := Z) B =>
    (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q)
    ⟨(B + Ymax) ^ 2 / 2, by
      rintro _ ⟨ρ', rfl⟩
      exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
        (abs_devFun_le Φ hYm Q ω ρ'.2))⟩ ⟨ρ, hρ⟩

/-- `G₊ ≤ G` and `G₋ ≤ G` (on samples with bounded labels). -/
theorem uniformDevPlus_le_uniformDev [Nonempty Z] (hB : 0 ≤ B) :
    uniformDevPlus Φ Q B ω ≤ uniformDev Φ Q B ω ∧
      uniformDevMinus Φ Q B ω ≤ uniformDev Φ Q B ω := by
  haveI := PB.nonempty (Z := Z) hB
  rw [uniformDevPlus_eq_cdevPlus Φ Q hY B ω hω, uniformDevMinus_eq_cdevMinus Φ Q hY B ω hω,
    uniformDev_eq_cdev Φ Q hY B ω hω]
  unfold cdevPlus cdevMinus cdev
  have hbdd : BddAbove (Set.range fun ρ : PB (Z := Z) B =>
      |(N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q|) :=
    ⟨(B + Ymax) ^ 2 / 2, by
      rintro _ ⟨ρ', rfl⟩; exact (abs_sub_comm _ _).trans_le (abs_devFun_le Φ hYm Q ω ρ'.2)⟩
  constructor
  · refine ciSup_le fun ρ => ?_
    refine le_trans ?_ (le_ciSup hbdd ρ)
    rw [abs_sub_comm]
    exact le_abs_self _
  · exact ciSup_le fun ρ => (le_abs_self _).trans (le_ciSup hbdd ρ)

end Deviation

/-! ### The probability of the good event and its measurability -/

section GoodEvent

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {Ymax B : ℝ}

omit [IsProbabilityMeasure Q] in
/-- The constants of `lem:uniform-deviation` are `Δ_N(δ)/2`. -/
theorem deviationBound_div_two (N : ℕ) (δ : ℝ) :
    2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q +
      (B + Ymax) ^ 2 / 2 * √(Real.log (2 / δ) / (2 * N)) = deviationBound Φ Q B Ymax N δ / 2 := by
  unfold deviationBound; ring

/-- **The good event has probability at least `1 − δ`** (`lem:uniform-deviation`). -/
@[blueprint "lem:m3-good-event"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:uniform-deviation}, for every
    $\delta\in(0,1)$, $\Prob(E_\delta)\ge1-\delta$. -/)]
theorem goodEvent_prob [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]
    [FirstCountableTopology Z] [Nonempty Z] [Nonempty X]
    (hcont : ∀ x, Continuous fun z => Φ z x) (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (hYm : 0 ≤ Ymax)
    (hB : 0 < B) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real (goodEvent Φ Q B Ymax N δ) := by
  have h := uniformDev_tail_bound Φ Q hcont hY hYm hB hN hδ0 hδ1
  rw [deviationBound_div_two] at h
  have hE := ae_sample_labels_le Q hY N
  have hnull : (sampleLaw N Q) {ω | ∀ k, |(ω k).2| ≤ Ymax}ᶜ = 0 := by
    rw [ae_iff] at hE
    exact hE
  calc 1 - δ ≤ (sampleLaw N Q).real {ω | uniformDev Φ Q B ω ≤ deviationBound Φ Q B Ymax N δ / 2} :=
        h
    _ = (sampleLaw N Q).real ({ω | uniformDev Φ Q B ω ≤ deviationBound Φ Q B Ymax N δ / 2} ∩
        {ω | ∀ k, |(ω k).2| ≤ Ymax}) := by
        rw [measureReal_def, measureReal_def, measure_inter_conull hnull]
    _ ≤ (sampleLaw N Q).real (goodEvent Φ Q B Ymax N δ) :=
        measureReal_mono fun ω hω => ⟨hω.2, hω.1⟩

/-- The set of samples with all labels in `[−Ymax, Ymax]` is measurable. -/
theorem measurableSet_labels_le (N : ℕ) :
    MeasurableSet {ω : Fin N → X × ℝ | ∀ k, |(ω k).2| ≤ Ymax} := by
  have : {ω : Fin N → X × ℝ | ∀ k, |(ω k).2| ≤ Ymax} = ⋂ k, {ω | |(ω k).2| ≤ Ymax} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((measurable_snd.comp (measurable_pi_apply k)).abs) measurable_const

/-- The clipped deviation `G̃` is measurable (through its countable representation). -/
theorem measurable_cdev [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]
    [FirstCountableTopology Z] [Nonempty Z] (hcont : ∀ x, Continuous fun z => Φ z x)
    (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) (N : ℕ) :
    Measurable (cdev Φ Q B Ymax : (Fin N → X × ℝ) → ℝ) := by
  obtain ⟨D, hD, hdense⟩ := exists_denseSeq_PB Φ Q hcont hB
  have h : (cdev Φ Q B Ymax : (Fin N → X × ℝ) → ℝ) = fun ω => ⨆ n,
      |(N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax (D n) (ω k) - ∫ p, lossClass Φ Ymax (D n) p ∂Q| :=
    funext (cdev_eq_iSup Φ Q hB hYm hD hdense)
  rw [h]
  refine Measurable.iSup fun n => Measurable.abs (Measurable.sub
    (Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _) measurable_const)
  haveI := (hD n).1
  exact (measurable_lossClass Φ Ymax (D n)).comp (measurable_pi_apply k)

/-- **The good event is measurable**: on the samples with bounded labels the uniform deviation
is the clipped one, which is measurable. -/
theorem measurableSet_goodEvent [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]
    [FirstCountableTopology Z] [Nonempty Z] (hcont : ∀ x, Continuous fun z => Φ z x)
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (hYm : 0 ≤ Ymax) (hB : 0 ≤ B) (N : ℕ) (δ : ℝ) :
    MeasurableSet (goodEvent Φ Q B Ymax N δ) := by
  have h : goodEvent Φ Q B Ymax N δ = {ω : Fin N → X × ℝ | ∀ k, |(ω k).2| ≤ Ymax} ∩
      {ω | cdev Φ Q B Ymax ω ≤ deviationBound Φ Q B Ymax N δ / 2} := by
    ext ω
    simp only [goodEvent, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [uniformDev_eq_cdev Φ Q hY B ω h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [uniformDev_eq_cdev Φ Q hY B ω h1]⟩
  rw [h]
  exact (measurableSet_labels_le N).inter
    (measurableSet_le (measurable_cdev Φ Q hcont hB hYm N) measurable_const)

end GoodEvent

/-! ### `thm:m3`: the main estimate -/

/-- The population risk only depends on the a.e. class of the target. -/
theorem populationRisk_congr_ae (Φ : Feature X Z) (P : Measure X) {g g' : X → ℝ}
    (h : g =ᵐ[P] g') (ρ : Measure (ℝ × Z)) :
    populationRisk Φ P g ρ = populationRisk Φ P g' ρ := by
  unfold populationRisk
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- Unfolding the empirical free energy of a sample: `ℱ_N(ρ) = L_N(ρ) + β KL(ρ‖μ_U)`. -/
theorem sampleFreeEnergy_eq_sampleRisk_add (Φ : Feature X Z) {N : ℕ} (ω : Fin N → X × ℝ)
    (lam β : ℝ) (ν₀ : Measure Z) (ρ : Measure (ℝ × Z)) :
    sampleFreeEnergy Φ ω lam β ν₀ ρ = sampleRisk Φ ω ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal :=
  rfl

section Main

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : EmpiricalMinimizers Φ lam β ν₀ ρN)

include hS hE

omit [NeZero N] in
/-- **The population expansion at `ρ_N^*`** (`lem:quadratic-expansion`):
`ℱ̃(ρ_N^*) − ℱ̃(ρ*) = ½‖F_{ρ_N^*} − F_{ρ*}‖² + β KL(ρ_N^*‖ρ*)`, with `KL(ρ_N^*‖ρ*) < ∞`. -/
theorem tildeFreeEnergy_sub_eq_of_setting (ω : Fin N → X × ℝ) :
    klDiv (ρN ω) ρs ≠ ⊤ ∧
      tildeFreeEnergy Φ Q lam β ν₀ (ρN ω) - tildeFreeEnergy Φ Q lam β ν₀ ρs =
        1 / 2 * ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ^ 2 +
          β * (klDiv (ρN ω) ρs).toReal := by
  haveI := hS.prob
  haveI := hE.prob ω
  exact tildeFreeEnergy_sub_eq Φ Q hS.regression hS.bound hS.labels f' hS.ae_eq ν₀ hS.lam_pos
    hS.β_pos ρs hS.kl hS.min (ρN ω) (hE.kl ω)

omit [IsProbabilityMeasure Q] in
/-- **The empirical expansion at `ρ*`** (`lem:quadratic-expansion`):
`ℱ_N(ρ*) − ℱ_N(ρ_N^*) = ½‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖²_N + β KL(ρ*‖ρ_N^*)`, with
`KL(ρ*‖ρ_N^*) < ∞`. -/
theorem sampleFreeEnergy_sub_eq_of_setting (ω : Fin N → X × ℝ) :
    klDiv ρs (ρN ω) ≠ ⊤ ∧
      sampleFreeEnergy Φ ω lam β ν₀ ρs - sampleFreeEnergy Φ ω lam β ν₀ (ρN ω) =
        1 / 2 * empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ^ 2 +
          β * (klDiv ρs (ρN ω)).toReal := by
  haveI := hS.prob
  haveI := hE.prob ω
  have h := sampleFreeEnergy_sub_eq Φ ν₀ hS.lam_pos hS.β_pos ω (ρN ω) (hE.kl ω) (hE.min ω) ρs
    hS.kl
  rw [empNorm_sub_comm] at h
  exact h

/-- **The chain of `thm:m3` for the population free energy**: on a sample with bounded
labels, `ℱ̃(ρ_N^*) − ℱ̃(ρ*) = [L̃(ρ_N^*) − L_N(ρ_N^*)] + [ℱ_N(ρ_N^*) − ℱ_N(ρ*)] +
[L_N(ρ*) − L̃(ρ*)] ≤ G₊ + 0 + G₋`, the entropy terms being common to `ℱ_N` and `ℱ̃`. -/
@[blueprint "lem:m3-split-population"
  (statement := /-- On a sample with $|y_i|\le\Ymax$,
    $\tilde{\calF}(\rho_N^*)-\tilde{\calF}(\rho^*)
    =[\tilde L(\rho_N^*)-L_N(\rho_N^*)]+[\calF_N(\rho_N^*)-\calF_N(\rho^*)]
    +[L_N(\rho^*)-\tilde L(\rho^*)]\le G_++G_-$, since the middle term is $\le0$ by
    minimality of $\rho_N^*$ and $\rho_N^*,\rho^*\in\calP_B$. -/)]
theorem tildeFreeEnergy_sub_le_uniformDev {ω : Fin N → X × ℝ} (hω : ∀ k, |(ω k).2| ≤ Ymax) :
    tildeFreeEnergy Φ Q lam β ν₀ (ρN ω) - tildeFreeEnergy Φ Q lam β ν₀ ρs ≤
      uniformDevPlus Φ Q (momentBound lam β Ymax) ω +
        uniformDevMinus Φ Q (momentBound lam β Ymax) ω := by
  have h1 := tildeRisk_sub_sampleRisk_le_uniformDevPlus Φ Q hS.labels hS.nonneg hω
    (hE.mem_PB hS.lam_pos hS.β_pos hω)
  have h2 := sampleRisk_sub_tildeRisk_le_uniformDevMinus Φ Q hS.labels hS.nonneg hω hS.mem_PB
  have h3 := hE.min ω ρs ⟨hS.prob, hS.kl⟩
  rw [sampleFreeEnergy_eq_sampleRisk_add, sampleFreeEnergy_eq_sampleRisk_add] at h3
  unfold tildeFreeEnergy
  linarith

/-- **The chain of `thm:m3` for the empirical free energy**: on a sample with bounded labels,
`ℱ_N(ρ*) − ℱ_N(ρ_N^*) = [L_N(ρ*) − L̃(ρ*)] + [ℱ̃(ρ*) − ℱ̃(ρ_N^*)] + [L̃(ρ_N^*) − L_N(ρ_N^*)]
≤ G₋ + 0 + G₊`. -/
@[blueprint "lem:m3-split-empirical"
  (statement := /-- On a sample with $|y_i|\le\Ymax$,
    $\calF_N(\rho^*)-\calF_N(\rho_N^*)
    =[L_N(\rho^*)-\tilde L(\rho^*)]+[\tilde{\calF}(\rho^*)-\tilde{\calF}(\rho_N^*)]
    +[\tilde L(\rho_N^*)-L_N(\rho_N^*)]\le G_++G_-$, since the middle term is $\le0$ by
    minimality of $\rho^*$. -/)]
theorem sampleFreeEnergy_sub_le_uniformDev {ω : Fin N → X × ℝ} (hω : ∀ k, |(ω k).2| ≤ Ymax) :
    sampleFreeEnergy Φ ω lam β ν₀ ρs - sampleFreeEnergy Φ ω lam β ν₀ (ρN ω) ≤
      uniformDevPlus Φ Q (momentBound lam β Ymax) ω +
        uniformDevMinus Φ Q (momentBound lam β Ymax) ω := by
  have h1 := tildeRisk_sub_sampleRisk_le_uniformDevPlus Φ Q hS.labels hS.nonneg hω
    (hE.mem_PB hS.lam_pos hS.β_pos hω)
  have h2 := sampleRisk_sub_tildeRisk_le_uniformDevMinus Φ Q hS.labels hS.nonneg hω hS.mem_PB
  have h3 : 0 ≤ tildeFreeEnergy Φ Q lam β ν₀ (ρN ω) - tildeFreeEnergy Φ Q lam β ν₀ ρs := by
    rw [(tildeFreeEnergy_sub_eq_of_setting hS hE ω).2]
    have := hS.β_pos
    positivity
  rw [sampleFreeEnergy_eq_sampleRisk_add, sampleFreeEnergy_eq_sampleRisk_add]
  unfold tildeFreeEnergy at h3
  linarith

variable [Nonempty Z]

/-- **`thm:m3`, the population estimate.**  On the good event `E_δ`,
`½‖F_{ρ_N^*} − F_{ρ*}‖²_{L²(P_X)} + β KL(ρ_N^*‖ρ*) = ℱ̃(ρ_N^*) − ℱ̃(ρ*) ≤ G₊ + G₋ ≤ 2G
≤ Δ_N(δ)`. -/
@[blueprint "thm:m3-population"
  (statement := /-- On the event $E_\delta$ of Lemma~\ref{lem:uniform-deviation},
    \[
      \tfrac12\|F_{\rho_N^*}-F_{\rho^*}\|^2_{L^2(P_X)}+\beta\,\KL(\rho_N^*\|\rho^*)
      =\tilde{\calF}(\rho_N^*)-\tilde{\calF}(\rho^*)\le G_++G_-\le2G\le\Delta_N(\delta).
    \] -/)]
theorem population_bound_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    1 / 2 * ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ^ 2 +
        β * (klDiv (ρN ω) ρs).toReal =
      tildeFreeEnergy Φ Q lam β ν₀ (ρN ω) - tildeFreeEnergy Φ Q lam β ν₀ ρs ∧
    tildeFreeEnergy Φ Q lam β ν₀ (ρN ω) - tildeFreeEnergy Φ Q lam β ν₀ ρs ≤
      uniformDevPlus Φ Q (momentBound lam β Ymax) ω +
        uniformDevMinus Φ Q (momentBound lam β Ymax) ω ∧
    uniformDevPlus Φ Q (momentBound lam β Ymax) ω +
        uniformDevMinus Φ Q (momentBound lam β Ymax) ω ≤
      2 * uniformDev Φ Q (momentBound lam β Ymax) ω ∧
    2 * uniformDev Φ Q (momentBound lam β Ymax) ω ≤
      deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ := by
  obtain ⟨hlab, hG⟩ := hω
  obtain ⟨h1, h2⟩ := uniformDevPlus_le_uniformDev Φ Q hS.labels hS.nonneg hlab
    hS.momentBound_pos.le
  exact ⟨(tildeFreeEnergy_sub_eq_of_setting hS hE ω).2.symm,
    tildeFreeEnergy_sub_le_uniformDev hS hE hlab, by linarith, by linarith⟩

/-- **`thm:m3`, the empirical estimate.**  On the good event `E_δ`,
`½‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖²_N + β KL(ρ*‖ρ_N^*) = ℱ_N(ρ*) − ℱ_N(ρ_N^*) ≤ G₊ + G₋ ≤ 2G
≤ Δ_N(δ)`. -/
@[blueprint "thm:m3-empirical"
  (statement := /-- On the event $E_\delta$,
    \[
      \tfrac12\|F_{\rho_N^*}|_x-F_{\rho^*}|_x\|^2_N+\beta\,\KL(\rho^*\|\rho_N^*)
      =\calF_N(\rho^*)-\calF_N(\rho_N^*)\le G_++G_-\le2G\le\Delta_N(\delta).
    \] -/)]
theorem empirical_bound_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    1 / 2 * empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ^ 2 +
        β * (klDiv ρs (ρN ω)).toReal =
      sampleFreeEnergy Φ ω lam β ν₀ ρs - sampleFreeEnergy Φ ω lam β ν₀ (ρN ω) ∧
    sampleFreeEnergy Φ ω lam β ν₀ ρs - sampleFreeEnergy Φ ω lam β ν₀ (ρN ω) ≤
      uniformDevPlus Φ Q (momentBound lam β Ymax) ω +
        uniformDevMinus Φ Q (momentBound lam β Ymax) ω ∧
    uniformDevPlus Φ Q (momentBound lam β Ymax) ω +
        uniformDevMinus Φ Q (momentBound lam β Ymax) ω ≤
      2 * uniformDev Φ Q (momentBound lam β Ymax) ω ∧
    2 * uniformDev Φ Q (momentBound lam β Ymax) ω ≤
      deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ := by
  obtain ⟨hlab, hG⟩ := hω
  obtain ⟨h1, h2⟩ := uniformDevPlus_le_uniformDev Φ Q hS.labels hS.nonneg hlab
    hS.momentBound_pos.le
  exact ⟨(sampleFreeEnergy_sub_eq_of_setting hS hE ω).2.symm,
    sampleFreeEnergy_sub_le_uniformDev hS hE hlab, by linarith, by linarith⟩

/-- **`thm:m3`, the compact form.**  On the good event `E_δ`,
`½‖F_{ρ_N^*} − F_{ρ*}‖² + β KL(ρ_N^*‖ρ*) ≤ Δ_N(δ)` and
`½‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖²_N + β KL(ρ*‖ρ_N^*) ≤ Δ_N(δ)`. -/
theorem bounds_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    1 / 2 * ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ^ 2 +
        β * (klDiv (ρN ω) ρs).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ ∧
      1 / 2 * empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ^ 2 +
        β * (klDiv ρs (ρN ω)).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ := by
  obtain ⟨e1, l1, l2, l3⟩ := population_bound_of_mem_goodEvent hS hE hω
  obtain ⟨e2, m1, m2, m3⟩ := empirical_bound_of_mem_goodEvent hS hE hω
  constructor <;> linarith

/-- **`thm:m3`, the Kullback–Leibler bounds.**  On the good event `E_δ`,
`β KL(ρ_N^*‖ρ*) ≤ Δ_N(δ)` and `β KL(ρ*‖ρ_N^*) ≤ Δ_N(δ)`. -/
@[blueprint "thm:m3-kl"
  (statement := /-- On the event $E_\delta$, $\beta\,\KL(\rho_N^*\|\rho^*)\le\Delta_N(\delta)$
    and $\beta\,\KL(\rho^*\|\rho_N^*)\le\Delta_N(\delta)$. -/)]
theorem klDiv_le_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    β * (klDiv (ρN ω) ρs).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ ∧
      β * (klDiv ρs (ρN ω)).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ := by
  obtain ⟨h1, h2⟩ := bounds_of_mem_goodEvent hS hE hω
  have p1 : 0 ≤ 1 / 2 * ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ^ 2 := by
    positivity
  have p2 : 0 ≤ 1 / 2 *
      empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ^ 2 := by
    positivity
  constructor <;> linarith

variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)

include hcont

/-- **Theorem `thm:m3` (from the empirical to the population Gibbs minimizer).**  For every
`δ ∈ (0, 1)`, with probability at least `1 − δ` over the sample,
`½‖F_{ρ_N^*} − F_{ρ*}‖²_{L²(P_X)} + β KL(ρ_N^*‖ρ*) ≤ Δ_N(δ)` and
`½‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖²_N + β KL(ρ*‖ρ_N^*) ≤ Δ_N(δ)` hold simultaneously. -/
@[blueprint "thm:m3"
  (statement := /-- Assume the setting of Section~\ref{subsec:m3-setting} ($|Y|\le\Ymax$,
    i.i.d.\ sample, $\lambda,\beta>0$, $Z$ separable and first countable, $\varphi$ continuous
    in $z$) and Lemma~\ref{lem:minimizer} for $L$ and $L_N$. Let $B$ be as in
    \eqref{eq:B-moment} and $\Delta_N(\delta)$ as in \eqref{eq:Delta-N}. For every
    $\delta\in(0,1)$, with probability at least $1-\delta$ over the sample, the following hold
    simultaneously:
    \[
      \tfrac12\|F_{\rho_N^*}-F_{\rho^*}\|^2_{L^2(P_X)}+\beta\,\KL(\rho_N^*\|\rho^*)
      \le\Delta_N(\delta),\qquad
      \tfrac12\|F_{\rho_N^*}|_x-F_{\rho^*}|_x\|^2_N+\beta\,\KL(\rho^*\|\rho_N^*)
      \le\Delta_N(\delta).
    \] -/)]
theorem main_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      1 / 2 * ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ^ 2 +
          β * (klDiv (ρN ω) ρs).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ ∧
        1 / 2 * empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ^ 2 +
          β * (klDiv ρs (ρN ω)).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ} :=
  (goodEvent_prob Φ Q hcont hS.labels hS.nonneg hS.momentBound_pos
    (Nat.pos_of_ne_zero (NeZero.ne N)) hδ0 hδ1).trans
    (measureReal_mono fun ω hω => bounds_of_mem_goodEvent hS hE hω)

/-- **`thm:m3`, the Kullback–Leibler bounds in probability.**  With probability at least
`1 − δ`, `β KL(ρ_N^*‖ρ*) ≤ Δ_N(δ)` and `β KL(ρ*‖ρ_N^*) ≤ Δ_N(δ)`. -/
theorem klDiv_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      β * (klDiv (ρN ω) ρs).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ ∧
        β * (klDiv ρs (ρN ω)).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ} :=
  (goodEvent_prob Φ Q hcont hS.labels hS.nonneg hS.momentBound_pos
    (Nat.pos_of_ne_zero (NeZero.ne N)) hδ0 hδ1).trans
    (measureReal_mono fun ω hω => klDiv_le_of_mem_goodEvent hS hE hω)

end Main

/-! ### The rate `Δ_N(δ) ≤ D(δ)/√N` -/

section Rate

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) {B Ymax C : ℝ} {m N : ℕ}

/-- **`thm:m3`, the rate.**  Under `\Rad_N(Φ) ≤ C √((m+1)/N)` (`lem:tanh-complexity` with
`C = C_P`), `Δ_N(δ) ≤ D(δ)/√N`. -/
@[blueprint "thm:m3-rate"
  (statement := /-- If $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$
    (Lemma~\ref{lem:tanh-complexity}) then $\Delta_N(\delta)\le D(\delta)/\sqrt N$ with $D(\delta)$
    as in \eqref{eq:D-delta}. -/)]
theorem deviationBound_le_rateConst_div_sqrt (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) (hN : 0 < N)
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    deviationBound Φ Q B Ymax N δ ≤ rateConst C B Ymax m δ / √N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have h1 : 4 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q ≤
      4 * B * (B + Ymax) * (C * (√((m : ℝ) + 1) / √N)) := by
    rw [← Real.sqrt_div (by positivity)]
    exact mul_le_mul_of_nonneg_left hRad (by positivity)
  have h2 : √(Real.log (2 / δ) / (2 * N)) = √(1 / 2 * Real.log (2 / δ)) / √N := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  unfold deviationBound rateConst
  rw [h2, add_div]
  have h3 : 4 * C * B * (B + Ymax) * √((m : ℝ) + 1) / √N =
      4 * B * (B + Ymax) * (C * (√((m : ℝ) + 1) / √N)) := by ring
  have h4 : (B + Ymax) ^ 2 * √(1 / 2 * Real.log (2 / δ)) / √N =
      (B + Ymax) ^ 2 * (√(1 / 2 * Real.log (2 / δ)) / √N) := by ring
  rw [h3, h4]
  linarith

/-- The rate constant is nonnegative. -/
theorem rateConst_nonneg (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) (hC : 0 ≤ C) (δ : ℝ) :
    0 ≤ rateConst C B Ymax m δ := by
  unfold rateConst
  have hBY : 0 ≤ B + Ymax := add_nonneg hB hYm
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hB) hBY)
    (Real.sqrt_nonneg _)) (mul_nonneg (pow_nonneg hBY 2) (Real.sqrt_nonneg _))

/-- For `N ≥ N₀(ε, δ)`, `D(δ)/√N ≤ βε`. -/
theorem rateConst_div_sqrt_le (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) (hC : 0 ≤ C) {β ε δ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hN : sampleThreshold C B Ymax m β ε δ ≤ N) :
    rateConst C B Ymax m δ / √N ≤ β * ε := by
  have hD := rateConst_nonneg (m := m) hB hYm hC δ
  have hN' : (rateConst C B Ymax m δ / (β * ε)) ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hsq : rateConst C B Ymax m δ / (β * ε) ≤ √N := Real.le_sqrt_of_sq_le hN'
  rw [div_le_iff₀ (mul_pos hβ hε)] at hsq
  exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (mul_pos hβ hε).le (by linarith)

end Rate

/-! ### `cor:m3-threshold`: the sample-size threshold -/

section Threshold

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : EmpiricalMinimizers Φ lam β ν₀ ρN) [Nonempty Z]

include hS hE

/-- **`cor:m3-threshold`, the threshold.**  If `N ≥ N₀(ε, δ)` then on the good event `E_δ`,
`KL(ρ_N^*‖ρ*) ≤ ε` and `KL(ρ*‖ρ_N^*) ≤ ε`. -/
@[blueprint "cor:m3-threshold"
  (statement := /-- In the setting of Theorem~\ref{thm:m3}, let $\eps>0$, $\delta\in(0,1)$,
    $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$ and $N_0(\eps,\delta)$ as in \eqref{eq:N0}.
    If $N\ge N_0(\eps,\delta)$ then on $E_\delta$ (probability at least $1-\delta$),
    $\KL(\rho_N^*\|\rho^*)\le\eps$ and $\KL(\rho^*\|\rho_N^*)\le\eps$. -/)]
theorem klDiv_le_of_sampleThreshold_le {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N)) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : sampleThreshold C (momentBound lam β Ymax) Ymax m β ε δ ≤ N) {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    (klDiv (ρN ω) ρs).toReal ≤ ε ∧ (klDiv ρs (ρN ω)).toReal ≤ ε := by
  obtain ⟨h1, h2⟩ := klDiv_le_of_mem_goodEvent hS hE hω
  have hΔ := deviationBound_le_rateConst_div_sqrt Φ Q hS.momentBound_pos.le hS.nonneg
    (Nat.pos_of_ne_zero (NeZero.ne N)) hRad hδ0 hδ1
  have hD := rateConst_div_sqrt_le hS.momentBound_pos.le hS.nonneg hC hS.β_pos hε hN
  have hβ := hS.β_pos
  constructor
  · exact le_of_mul_le_mul_left (by linarith) hβ
  · exact le_of_mul_le_mul_left (by linarith) hβ

/-- **`cor:m3-threshold` (a), excess free energy.**  On `E_δ`,
`ℱ̃(ρ_N^*) − ℱ̃(ρ*) ≤ Δ_N(δ)` and `ℱ_N(ρ*) − ℱ_N(ρ_N^*) ≤ Δ_N(δ)`. -/
@[blueprint "cor:m3-threshold-energy"
  (statement := /-- On $E_\delta$, $\tilde{\calF}(\rho_N^*)-\tilde{\calF}(\rho^*)\le\Delta_N(\delta)$
    and $\calF_N(\rho^*)-\calF_N(\rho_N^*)\le\Delta_N(\delta)$. -/)]
theorem freeEnergy_sub_le_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    tildeFreeEnergy Φ Q lam β ν₀ (ρN ω) - tildeFreeEnergy Φ Q lam β ν₀ ρs ≤
        deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ ∧
      sampleFreeEnergy Φ ω lam β ν₀ ρs - sampleFreeEnergy Φ ω lam β ν₀ (ρN ω) ≤
        deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ := by
  obtain ⟨e1, l1, l2, l3⟩ := population_bound_of_mem_goodEvent hS hE hω
  obtain ⟨e2, m1, m2, m3⟩ := empirical_bound_of_mem_goodEvent hS hE hω
  constructor <;> linarith

/-- **`cor:m3-threshold` (b), the `L²` error of the realization** (independent of `β`).  On
`E_δ`, `‖F_{ρ_N^*} − F_{ρ*}‖_{L²(P_X)} ≤ √(2Δ_N(δ))` and
`‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖_N ≤ √(2Δ_N(δ))`. -/
@[blueprint "cor:m3-threshold-realization"
  (statement := /-- On $E_\delta$,
    $\|F_{\rho_N^*}-F_{\rho^*}\|_{L^2(P_X)}\le\sqrt{2\Delta_N(\delta)}$ and
    $\|F_{\rho_N^*}|_x-F_{\rho^*}|_x\|_N\le\sqrt{2\Delta_N(\delta)}$. -/)]
theorem norm_realization_sub_le_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ≤
        √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ) ∧
      empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ≤
        √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ) := by
  obtain ⟨h1, h2⟩ := bounds_of_mem_goodEvent hS hE hω
  have hβ := hS.β_pos
  have k1 : 0 ≤ β * (klDiv (ρN ω) ρs).toReal := by positivity
  have k2 : 0 ≤ β * (klDiv ρs (ρN ω)).toReal := by positivity
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact Real.le_sqrt_of_sq_le (by linarith)

/-- **`cor:m3-threshold` (c), the excess population risk.**  On `E_δ`,
`|L̃(ρ_N^*) − L̃(ρ*)| = |L(ρ_N^*) − L(ρ*)| ≤ Δ_N(δ) + Ymax √(2Δ_N(δ))`, by the expansion
`L(ρ) − L(ρ*) = ½‖F_ρ − F_{ρ*}‖² + ⟪F_ρ − F_{ρ*}, r*⟫`, Cauchy–Schwarz and `‖r*‖ ≤ Ymax`. -/
@[blueprint "cor:m3-threshold-risk"
  (statement := /-- On $E_\delta$,
    $|\tilde L(\rho_N^*)-\tilde L(\rho^*)|=|L(\rho_N^*)-L(\rho^*)|
    \le\Delta_N(\delta)+\Ymax\sqrt{2\Delta_N(\delta)}$. -/)]
theorem abs_tildeRisk_sub_le_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    |tildeRisk Φ Q (ρN ω) - tildeRisk Φ Q ρs| =
        |populationRisk Φ Q.fst f (ρN ω) - populationRisk Φ Q.fst f ρs| ∧
      |tildeRisk Φ Q (ρN ω) - tildeRisk Φ Q ρs| ≤
        deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ +
          Ymax * √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ) := by
  haveI := hS.prob
  haveI := hE.prob ω
  have hfstN := (integrable_fst_of_klDiv_ne_top hS.lam_pos hS.β_pos ν₀ (ρN ω) (hE.kl ω)).1
  have hfsts := (integrable_fst_of_klDiv_ne_top hS.lam_pos hS.β_pos ν₀ ρs hS.kl).1
  have heq := tildeRisk_sub_eq Φ Q hS.regression hS.bound hS.labels (ρN ω) ρs hfstN hfsts
  refine ⟨by rw [heq], ?_⟩
  rw [heq, ← populationRisk_congr_ae Φ Q.fst hS.ae_eq, ← populationRisk_congr_ae Φ Q.fst hS.ae_eq]
  /-- Step 1: the expansion
  `L(ρ_N^*) − L(ρ*) = ⟪F_{ρ_N^*} − F_{ρ*}, r*⟫ + ½‖F_{ρ_N^*} − F_{ρ*}‖²`. -/
  have hexp := populationRisk_sub_eq Φ Q.fst f' ρs (ρN ω) hfsts hfstN
  rw [integral_fst_mul_analysis Φ Q.fst (ρN ω) hfstN, integral_fst_mul_analysis Φ Q.fst ρs hfsts,
    ← inner_sub_left] at hexp
  set d := realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs with hd
  set r := residualLp Φ Q.fst f' ρs with hr
  /-- Step 2: `‖r*‖ ≤ Ymax`, `‖d‖ ≤ √(2Δ)` and `½‖d‖² ≤ Δ`. -/
  have hr' : ‖r‖ ≤ Ymax :=
    (bounds_of_isMinimizer_of_norm_le Φ Q.fst f' ν₀ hS.lam_pos hS.β_pos ρs hS.kl hS.min
      hS.norm_le).1
  have hd' := (norm_realization_sub_le_of_mem_goodEvent hS hE hω).1
  have hd2 : 1 / 2 * ‖d‖ ^ 2 ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ := by
    have := (bounds_of_mem_goodEvent hS hE hω).1
    have hβ := hS.β_pos
    have : 0 ≤ β * (klDiv (ρN ω) ρs).toReal := by positivity
    linarith
  have hcs : |⟪d, r⟫| ≤ ‖d‖ * ‖r‖ := abs_real_inner_le_norm d r
  have hdr : ‖d‖ * ‖r‖ ≤ √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ) * Ymax :=
    mul_le_mul hd' hr' (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [hexp]
  calc |⟪d, r⟫ + 1 / 2 * ‖d‖ ^ 2| ≤ |⟪d, r⟫| + |1 / 2 * ‖d‖ ^ 2| := abs_add_le _ _
    _ = |⟪d, r⟫| + 1 / 2 * ‖d‖ ^ 2 := by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖d‖ ^ 2)]
    _ ≤ _ := by linarith

end Threshold

/-! ### `cor:m3-convergence`: the event and the residual class -/

/-- The residual `e` is measurable. -/
theorem measurable_popResidual (Φ : Feature X Z) (ρs : Measure (ℝ × Z)) [SFinite ρs] :
    Measurable (popResidual Φ ρs) :=
  measurable_snd.sub ((measurable_realization Φ ρs).comp measurable_fst)

/-- `g_{N,ρ}` splits as `S_N^*(F_ρ|_x − F_{ρ*}|_x) − (1/N) ∑ φ_z(x_i) e(x_i, y_i)`. -/
theorem sampleAnalysis_eq (Φ : Feature X Z) {N : ℕ} (ω : Fin N → X × ℝ) (ρ ρs : Measure (ℝ × Z))
    (z : Z) :
    sampleAnalysis Φ ω ρ z =
      (1 / N) * ∑ i, Φ z (ω i).1 * (realization Φ ρ (ω i).1 - realization Φ ρs (ω i).1) -
        (1 / N) * ∑ i, Φ z (ω i).1 * popResidual Φ ρs (ω i) := by
  unfold sampleAnalysis empAnalysis empResidual popResidual
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A mean of `N` numbers bounded by `c` is bounded by `c`. -/
theorem abs_inv_mul_sum_le {N : ℕ} (hN : 0 < N) {g : Fin N → ℝ} {c : ℝ}
    (hg : ∀ i, |g i| ≤ c) : |(N : ℝ)⁻¹ * ∑ i, g i| ≤ c := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  calc (N : ℝ)⁻¹ * |∑ i, g i| ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, c :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hg i)) (by positivity)
    _ = c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

section Convergence

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)

include hS

/-- The residual `e` is bounded by `B + Ymax` wherever the label is bounded by `Ymax`. -/
theorem abs_popResidual_le {p : X × ℝ} (hp : |p.2| ≤ Ymax) :
    |popResidual Φ ρs p| ≤ momentBound lam β Ymax + Ymax := by
  unfold popResidual
  have := abs_realization_le_of_mem_PB Φ hS.mem_PB p.1
  calc |p.2 - realization Φ ρs p.1| ≤ |p.2| + |realization Φ ρs p.1| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **The tower property for the population residual**: `g*(z) = (S* r*)(z)
= 𝔼[φ_z(X)(F_{ρ*}(X) − f(X))] = −𝔼[φ_z(X) e(X, Y)]` with `e = Y − F_{ρ*}(X)`. -/
@[blueprint "lem:m3-analysis-residual-tower"
  (statement := /-- $(S^*r^*)(z)=\E[\varphi_z(X)(F_{\rho^*}(X)-f(X))]
    =\E[\varphi_z(X)(F_{\rho^*}(X)-Y)]$ by the tower property. -/)]
theorem analysis_residualLp_eq_neg_integral (z : Z) :
    analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z =
      -∫ p, Φ z p.1 * popResidual Φ ρs p ∂Q := by
  haveI := hS.prob
  have hfst := (integrable_fst_of_klDiv_ne_top hS.lam_pos hS.β_pos ν₀ ρs hS.kl).1
  have hr : (residualLp Φ Q.fst f' ρs : X → ℝ) =ᵐ[Q.fst] fun x => realization Φ ρs x - f x := by
    filter_upwards [coeFn_residualLp Φ Q.fst f' ρs hfst, hS.ae_eq] with x h1 h2
    rw [h1, h2]
  have hmeas : Measurable fun x => Φ z x * (realization Φ ρs x - f x) :=
    (Φ.measurable_curry z).mul ((measurable_realization Φ ρs).sub hS.regression.1)
  have hB := abs_realization_le_of_mem_PB Φ hS.mem_PB
  /-- Step 1:
  `S* r* (z) = ∫ φ_z(x) (F_{ρ*}(x) − f(x)) P_X(dx) = ∫ φ_z(x) (F_{ρ*}(x) − f(x)) Q(dx dy)`. -/
  unfold analysis
  rw [show ∫ x, Φ z x * (residualLp Φ Q.fst f' ρs : X → ℝ) x ∂Q.fst =
      ∫ x, Φ z x * (realization Φ ρs x - f x) ∂Q.fst from
      integral_congr_ae (hr.mono fun x hx => by simp only [hx]), Measure.fst,
    integral_map measurable_fst.aemeasurable hmeas.aestronglyMeasurable]
  /-- Step 2: split `F_{ρ*} − f = (F_{ρ*} − y) + (y − f)`; the second term integrates to `0`. -/
  have h0 := hS.regression.2 (Φ z) (Φ.measurable_curry z) ⟨1, Φ.abs_le_one z⟩
  have hm1 : Measurable fun p : X × ℝ => -(Φ z p.1 * popResidual Φ ρs p) :=
    (((Φ.measurable_curry z).comp measurable_fst).mul (measurable_popResidual Φ ρs)).neg
  have hint1 : Integrable (fun p : X × ℝ => -(Φ z p.1 * popResidual Φ ρs p)) Q :=
    Integrable.of_bound hm1.aestronglyMeasurable (momentBound lam β Ymax + Ymax) (by
        filter_upwards [hS.labels] with p hp
        rw [norm_neg, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Φ.abs_le_one _ _) (abs_popResidual_le hS hp) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _))
  have hint2 : Integrable (fun p : X × ℝ => (p.2 - f p.1) * Φ z p.1) Q :=
    Integrable.of_bound ((measurable_snd.sub (hS.regression.1.comp measurable_fst)).mul
      ((Φ.measurable_curry z).comp measurable_fst)).aestronglyMeasurable (Ymax + Ymax) (by
        filter_upwards [hS.labels] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul ((abs_sub _ _).trans (add_le_add hp (hS.bound _)))
          (Φ.abs_le_one _ _) (abs_nonneg _) (by linarith [hS.nonneg])).trans_eq (mul_one _))
  have hpt : ∀ p : X × ℝ, Φ z p.1 * (realization Φ ρs p.1 - f p.1) =
      -(Φ z p.1 * popResidual Φ ρs p) + (p.2 - f p.1) * Φ z p.1 := fun p => by
    unfold popResidual; ring
  simp_rw [hpt]
  rw [integral_add hint1 hint2, h0, add_zero, integral_neg]

variable {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : EmpiricalMinimizers Φ lam β ν₀ ρN) [Nonempty Z]

include hE

/-- **`cor:m3-convergence` (a), total variation (Pinsker).**  On `E_{δ/2}`,
`‖ρ_N^* − ρ*‖_TV ≤ √(Δ_N/(2β))` and `‖ν_N^* − ν*‖_TV ≤ √(Δ_N/(2β))`. -/
@[blueprint "cor:m3-convergence-tv"
  (statement := /-- On $E_{\delta/2}$ (in particular on $E'_\delta$), with
    $\Delta_N:=\Delta_N(\delta/2)$,
    $\|\rho_N^*-\rho^*\|_\TV\le\sqrt{\Delta_N/(2\beta)}$ and
    $\|\nu_N^*-\nu^*\|_\TV\le\sqrt{\Delta_N/(2\beta)}$ (Pinsker's inequality and
    \eqref{eq:m3-population}; the total variation of the marginals is at most that of the joint
    laws). -/)]
theorem tvDist_le_of_mem_goodEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    tvDist (ρN ω) ρs ≤ √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ / (2 * β)) ∧
      tvDist (hiddenMarginal (ρN ω)) (hiddenMarginal ρs) ≤
        √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ / (2 * β)) := by
  haveI := hS.prob
  haveI := hE.prob ω
  have hβ := hS.β_pos
  have hkl := (tildeFreeEnergy_sub_eq_of_setting hS hE ω).1
  have h1 := (klDiv_le_of_mem_goodEvent hS hE hω).1
  have h2 : (klDiv (ρN ω) ρs).toReal / 2 ≤
      deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ / (2 * β) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h3 : tvDist (ρN ω) ρs ≤
      √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ / (2 * β)) :=
    (tvDist_le_sqrt_klDiv hkl).trans (Real.sqrt_le_sqrt h2)
  exact ⟨h3, (tvDist_map_le measurable_snd).trans h3⟩

omit hE [Nonempty Z] in
/-- **The decomposition of `g_N − g*`** (`eq:m-decomposition`): for every `z`,
`|g_N(z) − g*(z)| ≤ ‖F_{ρ_N^*}|_x − F_{ρ*}|_x‖_N + G_N(ω)`, by Cauchy–Schwarz with
`‖Φ_z‖_N ≤ 1` and the definition of the deviation `G_N` of the residual class. -/
@[blueprint "lem:m3-analysis-decomposition"
  (statement := /-- On a sample with $|y_i|\le\Ymax$, for every $z\in Z$,
    \[
      g_N(z)-g^*(z)=\frac1N\sum_i\varphi_z(x_i)\bigl(F_{\rho_N^*}(x_i)-F_{\rho^*}(x_i)\bigr)
      -\Bigl[\frac1N\sum_i\varphi_z(x_i)e(x_i,y_i)-\E[\varphi_z(X)e(X,Y)]\Bigr],
    \]
    hence $|g_N(z)-g^*(z)|\le\|F_{\rho_N^*}|_x-F_{\rho^*}|_x\|_N+G_N(\omega)$. -/)]
theorem abs_sampleAnalysis_sub_analysis_le {ω : Fin N → X × ℝ} (hω : ∀ k, |(ω k).2| ≤ Ymax)
    (z : Z) :
    |sampleAnalysis Φ ω (ρN ω) z - analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z| ≤
      empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) +
        residualDev Φ Q (popResidual Φ ρs) ω := by
  haveI := hS.prob
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set d : Fin N → ℝ := fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1 with hd
  set e := popResidual Φ ρs with he
  /-- Step 1: the first term is `⟪Φ_z, d⟫_N`, bounded by `‖Φ_z‖_N ‖d‖_N ≤ ‖d‖_N`. -/
  have h1 : |(1 / N) * ∑ i, Φ z (ω i).1 * d i| ≤ empNorm d := by
    have := abs_empInner_le (fun i => Φ z (ω i).1) d
    have hΦ : empNorm (fun i => Φ z (ω i).1) ≤ 1 := empNorm_le_of_abs_le fun i => Φ.abs_le_one _ _
    have hd0 : 0 ≤ empNorm d := Real.sqrt_nonneg _
    calc |(1 / N) * ∑ i, Φ z (ω i).1 * d i| = |empInner (fun i => Φ z (ω i).1) d| := rfl
      _ ≤ empNorm (fun i => Φ z (ω i).1) * empNorm d := this
      _ ≤ 1 * empNorm d := by gcongr
      _ = empNorm d := one_mul _
  /-- Step 2: the second term is bounded by the deviation `G_N` of the residual class. -/
  have h2 : |(N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * e (ω i) - ∫ p, Φ z p.1 * e p ∂Q| ≤
      residualDev Φ Q e ω := by
    unfold residualDev
    refine le_ciSup (f := fun z : Z =>
      |(N : ℝ)⁻¹ * ∑ k, Φ z (ω k).1 * e (ω k) - ∫ p, Φ z p.1 * e p ∂Q|)
      ⟨2 * (momentBound lam β Ymax + Ymax), ?_⟩ z
    rintro _ ⟨z', rfl⟩
    have ha : |(N : ℝ)⁻¹ * ∑ k, Φ z' (ω k).1 * e (ω k)| ≤ momentBound lam β Ymax + Ymax :=
      abs_inv_mul_sum_le hN fun k => by
        rw [abs_mul]
        exact (mul_le_mul (Φ.abs_le_one _ _) (abs_popResidual_le hS (hω k)) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
    have hb : |∫ p, Φ z' p.1 * e p ∂Q| ≤ momentBound lam β Ymax + Ymax := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        (integrable_const (momentBound lam β Ymax + Ymax)) ?_).trans (le_of_eq ?_)
      · filter_upwards [hS.labels] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Φ.abs_le_one _ _) (abs_popResidual_le hS hp) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
      · rw [integral_const, probReal_univ, one_smul]
    calc _ ≤ |(N : ℝ)⁻¹ * ∑ k, Φ z' (ω k).1 * e (ω k)| + |∫ p, Φ z' p.1 * e p ∂Q| :=
          abs_sub _ _
      _ ≤ _ := by linarith
  /-- Step 3: combine through the decomposition and the tower property. -/
  rw [sampleAnalysis_eq Φ ω (ρN ω) ρs z, analysis_residualLp_eq_neg_integral hS z, one_div] at *
  calc |(N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * d i - (N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * e (ω i) -
        -∫ p, Φ z p.1 * e p ∂Q|
      = |(N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * d i -
          ((N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * e (ω i) - ∫ p, Φ z p.1 * e p ∂Q)| := by ring_nf
    _ ≤ |(N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * d i| +
          |(N : ℝ)⁻¹ * ∑ i, Φ z (ω i).1 * e (ω i) - ∫ p, Φ z p.1 * e p ∂Q| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- **`cor:m3-convergence` (b), uniform convergence of the regularized ridgelet transforms.**
On the event `E'_δ`, for every `z`, `|g_N(z) − g*(z)| ≤ √(2Δ_N) + Δ'_N` and
`|(R^N_{λ,ν_N^*} y)(z) − (R_{λ,ν*} f)(z)| ≤ (1/λ)[√(2Δ_N) + Δ'_N]`, where
`R^N_{λ,ν_N^*} y = −g_N/λ` and `R_{λ,ν*} f = −g*/λ` are the (everywhere defined) continuous
versions of the conditional mean amplitudes `m_{ρ_N^*}` and `m_{ρ*}`. -/
@[blueprint "cor:m3-convergence-ridgelet"
  (statement := /-- On $E'_\delta$, with $\Delta_N:=\Delta_N(\delta/2)$ and $\Delta'_N$ as in
    \eqref{eq:Delta-N-prime},
    \[
      \sup_{z\in Z}\bigl|(R^N_{\lambda,\nu_N^*}y)(z)-(\Rlam{\nu^*}f)(z)\bigr|
      \le\frac1\lambda\Bigl[\sqrt{2\Delta_N}+\Delta_N'\Bigr],
    \]
    where $R^N_{\lambda,\nu_N^*}y=-g_N/\lambda=m_{\rho_N^*}$ ($\nu_N^*$-a.e.) and
    $\Rlam{\nu^*}f=-g^*/\lambda=m_{\rho^*}$ ($\nu^*$-a.e.). -/)]
theorem abs_ridgelet_sub_le_of_mem_convEvent [IsProbabilityMeasure ρs] {δ : ℝ}
    {ω : Fin N → X × ℝ} [IsProbabilityMeasure (ρN ω)]
    (hω : ω ∈ convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs) :
    (∀ z, |sampleAnalysis Φ ω (ρN ω) z - analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z| ≤
        √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
          residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) ∧
      ∀ z, |sampleRidgelet Φ ω (hiddenMarginal (ρN ω)) lam z -
          regRidgelet Φ Q.fst (hiddenMarginal ρs) lam f' z| ≤
        (1 / lam) * (√(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
          residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) := by
  haveI := hS.prob
  haveI := hE.prob ω
  obtain ⟨hgood, hres⟩ := hω
  have hlam := hS.lam_pos
  have hnorm := (norm_realization_sub_le_of_mem_goodEvent hS hE hgood).2
  have hg : ∀ z, |sampleAnalysis Φ ω (ρN ω) z - analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z| ≤
      √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
        residualBound Φ Q (momentBound lam β Ymax) Ymax N δ := fun z =>
    (abs_sampleAnalysis_sub_analysis_le hS hgood.1 z).trans (add_le_add hnorm hres)
  refine ⟨hg, fun z => ?_⟩
  /-- `g_N = −λ R^N y` and `g* = −λ R f` (`lem:empirical-gibbs`(a), `thm:m1`(c)). -/
  have hgN := (empKrr_of_isEmpMinimizer Φ (fun i => (ω i).1) (fun i => (ω i).2) ν₀ hlam hS.β_pos
    (ρN ω) (hE.kl ω) (hE.min ω)).2.2.2.2
  have hgs := (krr_of_isMinimizer Φ Q.fst f' ν₀ hlam hS.β_pos ρs hS.kl hS.min).2.2.2
  have e1 : sampleRidgelet Φ ω (hiddenMarginal (ρN ω)) lam z =
      -sampleAnalysis Φ ω (ρN ω) z / lam := by
    unfold sampleRidgelet sampleAnalysis
    rw [congrFun hgN z]
    field_simp
  have e2 : regRidgelet Φ Q.fst (hiddenMarginal ρs) lam f' z =
      -analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z / lam := by
    rw [congrFun hgs z]
    field_simp
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos hlam, neg_sub_neg, abs_sub_comm, div_eq_inv_mul,
    one_div]
  exact mul_le_mul_of_nonneg_left (hg z) (by positivity)

/-- **`cor:m3-convergence` (c), uniform convergence of the realization.**  On `E'_δ`, for every
`x`, `|F_{ρ_N^*}(x) − F_{ρ*}(x)| ≤ (1/λ)[√(2Δ_N) + Δ'_N] + (2Ymax/λ) √(Δ_N/(2β))`, from
`F_ρ = ∫ m_ρ(z) φ_z ν_ρ(dz)`, the uniform bound (b), `|m_{ρ*}| ≤ Ymax/λ` and the total
variation bound (a). -/
@[blueprint "cor:m3-convergence-realization"
  (statement := /-- On $E'_\delta$,
    \[
      \sup_{x\in\calX}\bigl|F_{\rho_N^*}(x)-F_{\rho^*}(x)\bigr|
      \le\frac1\lambda\Bigl[\sqrt{2\Delta_N}+\Delta_N'\Bigr]
      +\frac{2\Ymax}{\lambda}\sqrt{\frac{\Delta_N}{2\beta}} .
    \] -/)]
theorem abs_realization_sub_le_of_mem_convEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs) (x : X) :
    |realization Φ (ρN ω) x - realization Φ ρs x| ≤
      (1 / lam) * (√(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
          residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) +
        (2 * Ymax / lam) *
          √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β)) := by
  haveI := hS.prob
  haveI := hE.prob ω
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  set Δ := deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) with hΔ
  set Δ' := residualBound Φ Q (momentBound lam β Ymax) Ymax N δ with hΔ'
  set S := (1 / lam) * (√(2 * Δ) + Δ') with hSdef
  set gN := sampleAnalysis Φ ω (ρN ω) with hgN_def
  set gs := analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) with hgs_def
  have hg := (abs_ridgelet_sub_le_of_mem_convEvent hS hE hω).1
  have htv := (tvDist_le_of_mem_goodEvent hS hE hω.1).2
  have hgN_meas : Measurable gN := measurable_empAnalysis Φ _ _
  have hgs_meas : Measurable gs := measurable_analysis Φ Q.fst (Lp.memLp _).aestronglyMeasurable
  have hgs_bound : ∀ z, |gs z| ≤ Ymax :=
    (bounds_of_isMinimizer_of_norm_le Φ Q.fst f' ν₀ hlam hβ ρs hS.kl hS.min hS.norm_le).2.1
  have hfstN := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ (ρN ω) (hE.kl ω)).1
  have hfsts := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hS.kl).1
  /-- Step 1: `F_{ρ_N^*} = S_{ν_N^*}(−g_N/λ)` and `F_{ρ*} = S_{ν*}(−g*/λ)`. -/
  have hFN : realization Φ (ρN ω) = synthesisFun Φ (hiddenMarginal (ρN ω)) fun z => -gN z / lam :=
    realization_gibbs_linear ν₀ Φ hlam hβ hgN_meas (ρN ω)
      (eq_gibbs_of_isEmpMinimizer Φ (fun i => (ω i).1) (fun i => (ω i).2) ν₀ hlam hβ (ρN ω)
        (hE.kl ω) (hE.min ω)) hfstN
  have hFs : realization Φ ρs = synthesisFun Φ (hiddenMarginal ρs) fun z => -gs z / lam :=
    realization_gibbs_linear ν₀ Φ hlam hβ hgs_meas ρs
      (eq_gibbs_of_isMinimizer Φ Q.fst f' ν₀ hlam hβ ρs hS.kl hS.min) hfsts
  rw [hFN, hFs]
  unfold synthesisFun
  set νN := hiddenMarginal (ρN ω) with hνN
  set νs := hiddenMarginal ρs with hνs
  /-- Step 2: the pointwise bounds `|(−g_N/λ − (−g*/λ)) φ_z| ≤ S` and `|(−g*/λ) φ_z| ≤ Ymax/λ`. -/
  have hpt1 : ∀ z, |(-gN z / lam - -gs z / lam) * Φ z x| ≤ S := fun z => by
    rw [abs_mul, ← sub_div, neg_sub_neg, abs_div, abs_of_pos hlam, abs_sub_comm]
    calc |gN z - gs z| / lam * |Φ z x| ≤ |gN z - gs z| / lam * 1 :=
          mul_le_mul_of_nonneg_left (Φ.abs_le_one _ _) (by positivity)
      _ ≤ S := by
          rw [mul_one, hSdef, div_eq_inv_mul, one_div]
          exact mul_le_mul_of_nonneg_left (hg z) (by positivity)
  have hpt2 : ∀ z, |-gs z / lam * Φ z x| ≤ Ymax / lam := fun z => by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos hlam]
    calc |gs z| / lam * |Φ z x| ≤ Ymax / lam * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right (hgs_bound z) hlam.le) (Φ.abs_le_one _ _)
            (abs_nonneg _) (div_nonneg hS.nonneg hlam.le)
      _ = Ymax / lam := mul_one _
  have hmeas1 : Measurable fun z => -gN z / lam * Φ z x :=
    (hgN_meas.neg.div_const lam).mul (Φ.measurable_swap x)
  have hmeas2 : Measurable fun z => -gs z / lam * Φ z x :=
    (hgs_meas.neg.div_const lam).mul (Φ.measurable_swap x)
  have hint1 : Integrable (fun z => -gN z / lam * Φ z x) νN :=
    Integrable.of_bound hmeas1.aestronglyMeasurable (Ymax / lam + S) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      have := hpt1 z
      have := hpt2 z
      rw [sub_mul] at *
      linarith [abs_sub_abs_le_abs_sub (-gN z / lam * Φ z x) (-gs z / lam * Φ z x)])
  have hint2 : Integrable (fun z => -gs z / lam * Φ z x) νN :=
    Integrable.of_bound hmeas2.aestronglyMeasurable (Ymax / lam) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hpt2 z)
  /-- Step 3: split `F_{ρ_N^*} − F_{ρ*} = ∫ (m_N − m*) φ dν_N + [∫ m* φ dν_N − ∫ m* φ dν*]`. -/
  have hsplit : ∫ z, -gN z / lam * Φ z x ∂νN - ∫ z, -gs z / lam * Φ z x ∂νs =
      (∫ z, (-gN z / lam - -gs z / lam) * Φ z x ∂νN) +
        (∫ z, -gs z / lam * Φ z x ∂νN - ∫ z, -gs z / lam * Φ z x ∂νs) := by
    have : ∫ z, (-gN z / lam - -gs z / lam) * Φ z x ∂νN =
        ∫ z, -gN z / lam * Φ z x ∂νN - ∫ z, -gs z / lam * Φ z x ∂νN := by
      rw [← integral_sub hint1 hint2]
      congr 1; funext z; ring
    rw [this]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const S) (ae_of_all _ fun z => ?_)).trans
      (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hpt1 z
    · rw [integral_const, probReal_univ, one_smul]
  · calc |∫ z, -gs z / lam * Φ z x ∂νN - ∫ z, -gs z / lam * Φ z x ∂νs|
        ≤ 2 * (Ymax / lam) * tvDist νN νs := abs_integral_sub_integral_le_tvDist hmeas2 hpt2
      _ ≤ 2 * (Ymax / lam) * √(Δ / (2 * β)) := by
          have : 0 ≤ Ymax / lam := div_nonneg hS.nonneg hlam.le
          exact mul_le_mul_of_nonneg_left htv (by positivity)
      _ = (2 * Ymax / lam) * √(Δ / (2 * β)) := by ring

end Convergence

/-! ### The probability of the event of `cor:m3-convergence` -/

section ConvEvent

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty Z] [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)

include hS hcont

/-- **The event of `cor:m3-convergence` has probability at least `1 − δ`**: `E_{δ/2}` by
`lem:uniform-deviation`, the event of `lem:GN` (for the residual class, with `δ/2`), and the
intersection (the good event `E_{δ/2}` is measurable). -/
@[blueprint "lem:m3-convergence-event"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:m3}, $\Prob(E'_\delta)\ge1-\delta$:
    apply Theorem~\ref{thm:m3} with $\delta/2$ and Lemma~\ref{lem:GN} with $\delta/2$ to the class
    $\{\varphi_ze\}$, $|\varphi_ze|\le B+\Ymax$, and take the intersection. -/)]
theorem convEvent_prob {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real (convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs) := by
  haveI := hS.prob
  have hB := hS.momentBound_pos
  have hA := goodEvent_prob Φ Q hcont hS.labels hS.nonneg hB hN (by linarith : 0 < δ / 2)
    (by linarith : δ / 2 < 1)
  have hE : 0 < momentBound lam β Ymax + Ymax := by linarith [hS.nonneg]
  have hae : ∀ᵐ p ∂Q, |p.2 - realization Φ ρs p.1| ≤ momentBound lam β Ymax + Ymax :=
    hS.labels.mono fun p hp => abs_popResidual_le hS hp
  have hB' := residualDev_tail_bound_ae Φ Q hcont (measurable_realization Φ ρs) hE hae hN
    (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  have h4 : (2 : ℝ) / (δ / 2) = 4 / δ := by field_simp; ring
  rw [h4] at hB'
  have hB'' : 1 - δ / 2 ≤ (sampleLaw N Q).real {ω | residualDev Φ Q (popResidual Φ ρs) ω ≤
      residualBound Φ Q (momentBound lam β Ymax) Ymax N δ} := by
    refine hB'.trans (measureReal_mono fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    unfold residualBound
    exact hω
  have hmeas := measurableSet_goodEvent Φ Q hcont hS.labels hS.nonneg hB.le N (δ / 2)
  unfold convEvent
  rw [Set.inter_comm]
  have := measureReal_inter_ge (μ := sampleLaw N Q)
    {ω | residualDev Φ Q (popResidual Φ ρs) ω ≤ residualBound Φ Q (momentBound lam β Ymax) Ymax N δ}
    hmeas
  linarith

end ConvEvent

/-! ### `cor:m3-convergence` (d): the coefficient measures -/

omit [MeasurableSpace Z] in
theorem abs_signIndicator (A : Set Z) (z : Z) : |signIndicator A z| = 1 := by
  unfold signIndicator
  by_cases hz : z ∈ A <;> simp [Set.piecewise, hz]

theorem measurable_signIndicator {A : Set Z} (hA : MeasurableSet A) :
    Measurable (signIndicator A) :=
  Measurable.piecewise hA measurable_const measurable_const

/-- `∫_A m dν − ∫_{Aᶜ} m dν = ∫ σ_A m dν`. -/
theorem setIntegral_sub_compl_eq (ν : Measure Z) {m : Z → ℝ} (hm : Integrable m ν) {A : Set Z}
    (hA : MeasurableSet A) :
    ∫ z in A, m z ∂ν - ∫ z in Aᶜ, m z ∂ν = ∫ z, signIndicator A z * m z ∂ν := by
  rw [← integral_indicator hA, ← integral_indicator hA.compl,
    ← integral_sub (hm.indicator hA) (hm.indicator hA.compl)]
  congr 1
  funext z
  unfold signIndicator
  by_cases hz : z ∈ A <;> simp [Set.indicator, Set.piecewise, hz]

section Coefficient

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : EmpiricalMinimizers Φ lam β ν₀ ρN) [Nonempty Z]

include hS hE

/-- **`cor:m3-convergence` (d), total variation convergence of the coefficient measures.**
On `E'_δ`, `‖Πρ_N^* − Πρ*‖_TV ≤ (1/(2λ))[√(2Δ_N) + Δ'_N] + (Ymax/λ) √(Δ_N/(2β))`, from
`Πρ_N^* − Πρ* = (m_N − m*) ν_N^* + m* (ν_N^* − ν*)` (`thm:m1`(b), `lem:empirical-gibbs`(a)),
the uniform bound (b), `|m*| ≤ Ymax/λ` and the total variation bound (a). -/
@[blueprint "cor:m3-convergence-coefficient"
  (statement := /-- On $E'_\delta$,
    \[
      \|\Pi\rho_N^*-\Pi\rho^*\|_\TV
      \le\frac1{2\lambda}\Bigl[\sqrt{2\Delta_N}+\Delta_N'\Bigr]
      +\frac{\Ymax}{\lambda}\sqrt{\frac{\Delta_N}{2\beta}} ,
    \]
    with $\|\mu\|_\TV=\tfrac12|\mu|(Z)$. -/)]
theorem signedTV_coeffMeasure_sub_le_of_mem_convEvent {δ : ℝ} {ω : Fin N → X × ℝ}
    (hω : ω ∈ convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs) :
    signedTV (coeffMeasure (ρN ω) - coeffMeasure ρs) ≤
      (1 / (2 * lam)) * (√(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
          residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) +
        (Ymax / lam) * √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β)) := by
  haveI := hS.prob
  haveI := hE.prob ω
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  set Δ := deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) with hΔ
  set Δ' := residualBound Φ Q (momentBound lam β Ymax) Ymax N δ with hΔ'
  set S := (1 / lam) * (√(2 * Δ) + Δ') with hSdef
  set gN := sampleAnalysis Φ ω (ρN ω) with hgN_def
  set gs := analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) with hgs_def
  have hg := (abs_ridgelet_sub_le_of_mem_convEvent hS hE hω).1
  have htv := (tvDist_le_of_mem_goodEvent hS hE hω.1).2
  have hgN_meas : Measurable gN := measurable_empAnalysis Φ _ _
  have hgs_meas : Measurable gs := measurable_analysis Φ Q.fst (Lp.memLp _).aestronglyMeasurable
  have hgs_bound : ∀ z, |gs z| ≤ Ymax :=
    (bounds_of_isMinimizer_of_norm_le Φ Q.fst f' ν₀ hlam hβ ρs hS.kl hS.min hS.norm_le).2.1
  have hgN_bound : ∀ z, |gN z| ≤ Ymax :=
    (bounds_of_isEmpMinimizer Φ (fun i => (ω i).1) (fun i => (ω i).2) ν₀ hlam hβ (ρN ω)
      (hE.kl ω) (hE.min ω) hω.1.1).2.2.1
  have hfstN := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ (ρN ω) (hE.kl ω)).1
  /-- Step 1: `Πρ_N^* = m_N ν_N^*` and `Πρ* = m* ν*` with `m_N = −g_N/λ`, `m* = −g*/λ`. -/
  have hPiN : coeffMeasure (ρN ω) = (hiddenMarginal (ρN ω)).withDensityᵥ fun z => -gN z / lam := by
    have h := coeffMeasure_eq_of_isMinimizer (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) ν₀ hlam hβ (ρN ω) (hE.kl ω)
      (isMinimizer_sample_of_isEmpMinimizer Φ _ _ ν₀ (ρN ω) (hE.min ω))
    rwa [analysis_residualLp_sample Φ _ _ (ρN ω) hfstN] at h
  have hPis : coeffMeasure ρs = (hiddenMarginal ρs).withDensityᵥ fun z => -gs z / lam :=
    coeffMeasure_eq_of_isMinimizer Φ Q.fst f' ν₀ hlam hβ ρs hS.kl hS.min
  set νN := hiddenMarginal (ρN ω) with hνN
  set νs := hiddenMarginal ρs with hνs
  set mN : Z → ℝ := fun z => -gN z / lam with hmN
  set ms : Z → ℝ := fun z => -gs z / lam with hms
  have hmN_bound : ∀ z, |mN z| ≤ Ymax / lam := fun z => by
    rw [hmN, abs_div, abs_neg, abs_of_pos hlam]
    exact div_le_div_of_nonneg_right (hgN_bound z) hlam.le
  have hms_bound : ∀ z, |ms z| ≤ Ymax / lam := fun z => by
    rw [hms, abs_div, abs_neg, abs_of_pos hlam]
    exact div_le_div_of_nonneg_right (hgs_bound z) hlam.le
  have hmN_meas : Measurable mN := hgN_meas.neg.div_const lam
  have hms_meas : Measurable ms := hgs_meas.neg.div_const lam
  have hmN_int : Integrable mN νN :=
    Integrable.of_bound hmN_meas.aestronglyMeasurable (Ymax / lam) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hmN_bound z)
  have hms_int : ∀ ν : Measure Z, IsProbabilityMeasure ν → Integrable ms ν := fun ν hν =>
    Integrable.of_bound hms_meas.aestronglyMeasurable (Ymax / lam) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hms_bound z)
  have hdiff : ∀ z, |mN z - ms z| ≤ S := fun z => by
    rw [hmN, hms, ← sub_div, neg_sub_neg, abs_div, abs_of_pos hlam, abs_sub_comm, hSdef,
      div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (hg z) (by positivity)
  /-- Step 2: for every measurable `A`, `(Πρ_N^* − Πρ*)(A) − (Πρ_N^* − Πρ*)(Aᶜ)
  = ∫ σ_A (m_N − m*) dν_N^* + [∫ σ_A m* dν_N^* − ∫ σ_A m* dν*]`. -/
  refine signedTV_le fun A hA => ?_
  rw [sub_apply, sub_apply, hPiN, hPis,
    withDensityᵥ_apply hmN_int hA, withDensityᵥ_apply hmN_int hA.compl,
    withDensityᵥ_apply (hms_int νs inferInstance) hA,
    withDensityᵥ_apply (hms_int νs inferInstance) hA.compl]
  have e1 := setIntegral_sub_compl_eq νN hmN_int hA
  have e2 := setIntegral_sub_compl_eq νs (hms_int νs inferInstance) hA
  have hσ := measurable_signIndicator hA
  have hint1 : Integrable (fun z => signIndicator A z * mN z) νN :=
    Integrable.bdd_mul (c := 1) hmN_int hσ.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_signIndicator])
  have hint2 : Integrable (fun z => signIndicator A z * ms z) νN :=
    Integrable.bdd_mul (c := 1) (hms_int νN inferInstance) hσ.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_signIndicator])
  have hsplit : ∫ z, signIndicator A z * mN z ∂νN - ∫ z, signIndicator A z * ms z ∂νs =
      (∫ z, signIndicator A z * (mN z - ms z) ∂νN) +
        (∫ z, signIndicator A z * ms z ∂νN - ∫ z, signIndicator A z * ms z ∂νs) := by
    have : ∫ z, signIndicator A z * (mN z - ms z) ∂νN =
        ∫ z, signIndicator A z * mN z ∂νN - ∫ z, signIndicator A z * ms z ∂νN := by
      rw [← integral_sub hint1 hint2]
      congr 1; funext z; ring
    rw [this]; ring
  /-- Step 3: the two terms are bounded by `S = sup|m_N − m*|` and `2(Ymax/λ) ‖ν_N^* − ν*‖_TV`. -/
  have hb1 : |∫ z, signIndicator A z * (mN z - ms z) ∂νN| ≤ S := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const S) (ae_of_all _ fun z => ?_)).trans
      (le_of_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_signIndicator, one_mul]; exact hdiff z
    · rw [integral_const, probReal_univ, one_smul]
  have hb2 : |∫ z, signIndicator A z * ms z ∂νN - ∫ z, signIndicator A z * ms z ∂νs| ≤
      2 * (Ymax / lam) * √(Δ / (2 * β)) := by
    refine (abs_integral_sub_integral_le_tvDist (C := Ymax / lam) (hσ.mul hms_meas)
      fun z => ?_).trans ?_
    · change |signIndicator A z * ms z| ≤ Ymax / lam
      rw [abs_mul, abs_signIndicator, one_mul]; exact hms_bound z
    · have : 0 ≤ Ymax / lam := div_nonneg hS.nonneg hlam.le
      exact mul_le_mul_of_nonneg_left htv (by positivity)
  have hS2 : 2 * ((1 / (2 * lam)) * (√(2 * Δ) + Δ') + (Ymax / lam) * √(Δ / (2 * β))) =
      S + 2 * (Ymax / lam) * √(Δ / (2 * β)) := by
    rw [hSdef]; field_simp
  rw [hS2]
  calc ∫ z in A, mN z ∂νN - ∫ z in A, ms z ∂νs - (∫ z in Aᶜ, mN z ∂νN - ∫ z in Aᶜ, ms z ∂νs)
      = (∫ z in A, mN z ∂νN - ∫ z in Aᶜ, mN z ∂νN) -
          (∫ z in A, ms z ∂νs - ∫ z in Aᶜ, ms z ∂νs) := by ring
    _ = ∫ z, signIndicator A z * mN z ∂νN - ∫ z, signIndicator A z * ms z ∂νs := by
        rw [e1, e2]
    _ ≤ |∫ z, signIndicator A z * mN z ∂νN - ∫ z, signIndicator A z * ms z ∂νs| :=
        le_abs_self _
    _ ≤ S + 2 * (Ymax / lam) * √(Δ / (2 * β)) := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

end Coefficient

/-! ### `cor:m3-convergence` (e): the rates, and the packaged statement -/

section RatePrime

variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) {B Ymax C : ℝ} {m N : ℕ}

/-- `Δ'_N ≤ D'(δ)/√N` under `\Rad_N(Φ) ≤ C √((m+1)/N)`. -/
theorem residualBound_le_residualRateConst_div_sqrt (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) (hN : 0 < N)
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    residualBound Φ Q B Ymax N δ ≤ residualRateConst C B Ymax m δ / √N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have h1 : 2 * (B + Ymax) * expectedFeatureRademacher Φ N Q ≤
      2 * (B + Ymax) * (C * (√((m : ℝ) + 1) / √N)) := by
    rw [← Real.sqrt_div (by positivity)]
    exact mul_le_mul_of_nonneg_left hRad (by positivity)
  have h2 : √(2 * Real.log (4 / δ) / N) = √(2 * Real.log (4 / δ)) / √N :=
    Real.sqrt_div (by positivity) _
  unfold residualBound residualRateConst
  rw [h2]
  have h3 : (B + Ymax) * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) / √N =
      2 * (B + Ymax) * (C * (√((m : ℝ) + 1) / √N)) +
        (B + Ymax) * (√(2 * Real.log (4 / δ)) / √N) := by ring
  rw [h3]
  linarith

end RatePrime

section Package

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : EmpiricalMinimizers Φ lam β ν₀ ρN) [Nonempty Z]

include hS hE

/-- **`cor:m3-convergence` (e), the rates.**  Under `\Rad_N(Φ) ≤ C √((m+1)/N)`, on `E'_δ`,
`Δ_N ≤ D(δ/2)/√N`, `Δ'_N ≤ D'(δ)/√N`, hence `‖ρ_N^* − ρ*‖_TV ≤ √(D(δ/2)/(2β√N))` and
`sup_z |(R^N y)(z) − (R f)(z)| ≤ (1/λ)[√(2D(δ/2)/√N) + D'(δ)/√N]`: the total variation, the
realization and the coefficient measure converge at the rate `O(β^{−1/2} N^{−1/4})`, and the
ridgelet transforms at the rate `O(N^{−1/4})`. -/
@[blueprint "cor:m3-convergence-rate"
  (statement := /-- By Lemma~\ref{lem:tanh-complexity}, $\Delta_N\le D(\delta/2)/\sqrt N$ and
    $\Delta_N'\le D'(\delta)/\sqrt N$, so that on $E'_\delta$,
    $\|\rho_N^*-\rho^*\|_\TV\le\sqrt{D(\delta/2)/(2\beta\sqrt N)}$ and
    $\sup_z|(R^N_{\lambda,\nu_N^*}y)(z)-(\Rlam{\nu^*}f)(z)|
    \le\frac1\lambda\bigl[\sqrt{2D(\delta/2)/\sqrt N}+D'(\delta)/\sqrt N\bigr]$: for fixed
    $(\lambda,\beta,\delta,m,\Ymax)$, (b) is $O(N^{-1/4})$ and (a), (c), (d) are
    $O(\beta^{-1/2}N^{-1/4})$. -/)]
theorem convergence_rate_of_mem_convEvent [IsProbabilityMeasure ρs] {C : ℝ} {m : ℕ}
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {ω : Fin N → X × ℝ} [IsProbabilityMeasure (ρN ω)]
    (hω : ω ∈ convEvent Φ Q (momentBound lam β Ymax) Ymax N δ ρs) :
    deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) ≤
        rateConst C (momentBound lam β Ymax) Ymax m (δ / 2) / √N ∧
      residualBound Φ Q (momentBound lam β Ymax) Ymax N δ ≤
        residualRateConst C (momentBound lam β Ymax) Ymax m δ / √N ∧
      tvDist (ρN ω) ρs ≤ √(rateConst C (momentBound lam β Ymax) Ymax m (δ / 2) / √N / (2 * β)) ∧
      ∀ z, |sampleRidgelet Φ ω (hiddenMarginal (ρN ω)) lam z -
          regRidgelet Φ Q.fst (hiddenMarginal ρs) lam f' z| ≤
        (1 / lam) * (√(2 * (rateConst C (momentBound lam β Ymax) Ymax m (δ / 2) / √N)) +
          residualRateConst C (momentBound lam β Ymax) Ymax m δ / √N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have h1 := deviationBound_le_rateConst_div_sqrt Φ Q hS.momentBound_pos.le hS.nonneg hN hRad
    (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  have h2 := residualBound_le_residualRateConst_div_sqrt Φ Q hS.momentBound_pos.le hS.nonneg hN
    hRad hδ0 hδ1
  refine ⟨h1, h2, ?_, fun z => ?_⟩
  · refine (tvDist_le_of_mem_goodEvent hS hE hω.1).1.trans (Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · refine ((abs_ridgelet_sub_le_of_mem_convEvent hS hE hω).2 z).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (by linarith)) h2)
      (by positivity)

variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)

include hcont

/-- **Corollary `cor:m3-convergence` (convergence of the learned quantities).**  With probability
at least `1 − δ`, simultaneously: (a) `‖ρ_N^* − ρ*‖_TV ≤ √(Δ_N/(2β))` and
`‖ν_N^* − ν*‖_TV ≤ √(Δ_N/(2β))`; (b) `sup_z |g_N(z) − g*(z)| ≤ √(2Δ_N) + Δ'_N` (so that the
regularized ridgelet transforms `−g_N/λ`, `−g*/λ` are uniformly `(1/λ)[√(2Δ_N) + Δ'_N]`-close);
(c) `sup_x |F_{ρ_N^*}(x) − F_{ρ*}(x)| ≤ (1/λ)[√(2Δ_N) + Δ'_N] + (2Ymax/λ)√(Δ_N/(2β))`;
(d) `‖Πρ_N^* − Πρ*‖_TV ≤ (1/(2λ))[√(2Δ_N) + Δ'_N] + (Ymax/λ)√(Δ_N/(2β))`. -/
@[blueprint "cor:m3-convergence"
  (statement := /-- In the setting of Theorem~\ref{thm:m3} let $\delta\in(0,1)$,
    $\Delta_N:=\Delta_N(\delta/2)$ and $\Delta'_N$ as in \eqref{eq:Delta-N-prime}. With
    probability at least $1-\delta$ the following hold simultaneously:
    (a) $\|\rho_N^*-\rho^*\|_\TV\le\sqrt{\Delta_N/(2\beta)}$ and
    $\|\nu_N^*-\nu^*\|_\TV\le\sqrt{\Delta_N/(2\beta)}$;
    (b) $\sup_z|g_N(z)-g^*(z)|\le\sqrt{2\Delta_N}+\Delta'_N$, i.e.
    $\sup_z|(R^N_{\lambda,\nu_N^*}y)(z)-(\Rlam{\nu^*}f)(z)|
    \le\frac1\lambda[\sqrt{2\Delta_N}+\Delta'_N]$;
    (c) $\sup_x|F_{\rho_N^*}(x)-F_{\rho^*}(x)|\le\frac1\lambda[\sqrt{2\Delta_N}+\Delta'_N]
    +\frac{2\Ymax}\lambda\sqrt{\Delta_N/(2\beta)}$;
    (d) $\|\Pi\rho_N^*-\Pi\rho^*\|_\TV\le\frac1{2\lambda}[\sqrt{2\Delta_N}+\Delta'_N]
    +\frac{\Ymax}\lambda\sqrt{\Delta_N/(2\beta)}$. -/)]
theorem convergence_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      tvDist (ρN ω) ρs ≤
          √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β)) ∧
        tvDist (hiddenMarginal (ρN ω)) (hiddenMarginal ρs) ≤
          √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β)) ∧
        (∀ z, |sampleAnalysis Φ ω (ρN ω) z - analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z| ≤
          √(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
            residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) ∧
        (∀ x, |realization Φ (ρN ω) x - realization Φ ρs x| ≤
          (1 / lam) * (√(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
              residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) +
            (2 * Ymax / lam) *
              √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β))) ∧
        signedTV (coeffMeasure (ρN ω) - coeffMeasure ρs) ≤
          (1 / (2 * lam)) *
              (√(2 * deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2)) +
                residualBound Φ Q (momentBound lam β Ymax) Ymax N δ) +
            (Ymax / lam) *
              √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β))} := by
  refine (convEvent_prob hS hcont (Nat.pos_of_ne_zero (NeZero.ne N)) hδ0 hδ1).trans
    (measureReal_mono fun ω hω => ?_)
  haveI := hS.prob
  haveI := hE.prob ω
  obtain ⟨h1, h2⟩ := tvDist_le_of_mem_goodEvent hS hE hω.1
  exact ⟨h1, h2, (abs_ridgelet_sub_le_of_mem_convEvent hS hE hω).1,
    abs_realization_sub_le_of_mem_convEvent hS hE hω,
    signedTV_coeffMeasure_sub_le_of_mem_convEvent hS hE hω⟩

end Package

end LeanTends2Ridgelet
