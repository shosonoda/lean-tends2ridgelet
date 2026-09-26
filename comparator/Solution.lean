/-
Comparator solution: the statements of `comparator/Challenge.lean`, verbatim, each proved by
the corresponding theorem of the library `LeanTends2Ridgelet` (see `comparator/README.md` for
the mapping). This file is generated from `Challenge.lean` by replacing each `sorry` with the
library proof term; keep the two files in sync.
-/
import LeanTends2Ridgelet

-- No auto-bound implicits: a typo in a statement must be an error, not a silent new variable.
set_option autoImplicit false

namespace LeanTends2Ridgelet.Challenge

/-! ## Section 2: the setting -/

/-! ### `Setting/Operators` -/
section Operators

open MeasureTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

/-- **`lem:operators` (1)**: the synthesis operator `S_ν : L²(ν) → L²(P)` has norm at most
one. -/
theorem lem_operators_norm_synthesis_le : ‖synthesis Φ P ν‖ ≤ 1 :=
  LeanTends2Ridgelet.norm_synthesis_le Φ P ν

end Operators

/-! ### `Basic/Moment` -/
section Moment

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
open InformationTheory

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- **`lem:moment`**: the second amplitude moment is controlled by `KL(ρ ‖ μ_U)`. -/
theorem lem_moment {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∫ θ, θ.1 ^ 2 ∂ρ ≤ 2 * β / (η * lam) *
      ((klDiv ρ (gibbsRef lam β ν₀)).toReal + 1 / 2 * Real.log (1 / (1 - η))) :=
  LeanTends2Ridgelet.integral_fst_sq_le_of_klDiv_ne_top hlam hβ ν₀ ρ hkl hη0 hη1

end Moment

/-! ### `Basic/GibbsVariational` -/
section GibbsVariational

open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {β : ℝ} {W : Θ → ℝ}
variable [SigmaFinite μ] {ρ : Measure Θ} [IsProbabilityMeasure ρ]

/-- **`lem:gibbs-variational`**: the Gibbs variational identity. -/
theorem lem_gibbs_variational (hβ : 0 < β) (hac : ρ ≪ μ) (hW : Integrable W ρ)
    (hexp : Integrable (fun θ => Real.exp (-W θ / β)) μ) (hint : Integrable (llr ρ μ) ρ) :
    ∫ θ, W θ ∂ρ + β * ∫ θ, llr ρ μ θ ∂ρ =
      β * (klDiv ρ (gibbs μ β W)).toReal - β * Real.log (∫ θ, Real.exp (-W θ / β) ∂μ) :=
  LeanTends2Ridgelet.gibbs_variational hβ hac hW hexp hint

end GibbsVariational

/-! ### `Basic/Existence` -/
section Existence

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
  (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **`lem:minimizer` (2), existence**: the free energy has a minimizer on the domain. -/
theorem lem_minimizer_existence (hcont : ∀ x, Continuous fun z => Φ z x)
    (hlam : 0 < lam) (hβ : 0 < β) :
    ∃ ρ ∈ Domain lam β ν₀, ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ' :=
  LeanTends2Ridgelet.exists_freeEnergy_minimizer Φ P f ν₀ hcont hlam hβ

end Existence

/-! ### `Basic/Minimizer` -/
section Minimizer

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **`lem:minimizer` (3)**: a minimizer is the Gibbs measure of its own linear potential. -/
theorem lem_minimizer_gibbs (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₀ ≤ freeEnergy Φ P f lam β ν₀ ρ) :
    ρ₀ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * analysis Φ P (residualLp Φ P f ρ₀) θ.2 :=
  LeanTends2Ridgelet.eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ₀ hρ₀ hmin

/-- **`lem:minimizer` (4)**: strong convexity around the minimizer. -/
theorem lem_minimizer_strong_convexity (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₀ ≤ freeEnergy Φ P f lam β ν₀ ρ)
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ ρ₀ ≠ ⊤ ∧
      freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρ₀ =
        1 / 2 * ‖realizationLp Φ P ρ - realizationLp Φ P ρ₀‖ ^ 2 + β * (klDiv ρ ρ₀).toReal ∧
      β * (klDiv ρ ρ₀).toReal ≤ freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρ₀ :=
  LeanTends2Ridgelet.freeEnergy_sub_eq Φ P f ν₀ hlam hβ ρ₀ hρ₀ hmin ρ hρ

/-- **`lem:minimizer` (2), uniqueness**: the minimizer is unique. -/
theorem lem_minimizer_unique (hlam : 0 < lam) (hβ : 0 < β) (ρ₁ ρ₂ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (hρ₁ : klDiv ρ₁ (gibbsRef lam β ν₀) ≠ ⊤) (hρ₂ : klDiv ρ₂ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin₁ : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₁ ≤ freeEnergy Φ P f lam β ν₀ ρ)
    (hmin₂ : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₂ ≤ freeEnergy Φ P f lam β ν₀ ρ) : ρ₁ = ρ₂ :=
  LeanTends2Ridgelet.freeEnergy_minimizer_unique Φ P f ν₀ hlam hβ ρ₁ ρ₂ hρ₁ hρ₂ hmin₁ hmin₂

end Minimizer

/-! ## Section 3: structure of the minimizers -/

/-! ### `Structure/GibbsMinimizer` -/
section GibbsMinimizer

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
variable (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hlam hβ hρ hmin

/-- **`thm:m1` (a)**: the hidden marginal of the minimizer is a Gibbs measure over `ν₀`. -/
theorem thm_m1_hidden_marginal :
    hiddenMarginal ρ =
      gibbs ν₀ 1 fun z => -(analysis Φ P (residualLp Φ P f ρ) z ^ 2) / (2 * lam * β) :=
  LeanTends2Ridgelet.hiddenMarginal_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin

/-- **`thm:m1` (b)**: the conditional mean amplitude is `-s_ρ/λ`. -/
theorem thm_m1_conditional_mean :
    condMeanAmp ρ =ᵐ[hiddenMarginal ρ] fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
  LeanTends2Ridgelet.condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin

/-- **`thm:m1` (b), coefficient measure**: `Πρ = (-s_ρ/λ) ν_ρ`. -/
theorem thm_m1_coefficient :
    coeffMeasure ρ = (hiddenMarginal ρ).withDensityᵥ
      fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
  LeanTends2Ridgelet.coeffMeasure_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin

/-- **`thm:m1` (c)**: kernel ridge regression with the learned hidden marginal. -/
theorem thm_m1_krr :
    residualLp Φ P f ρ = -lam • kernelResolvent Φ P (hiddenMarginal ρ) lam f ∧
      realizationLp Φ P ρ =
        kernelOp Φ P (hiddenMarginal ρ) (kernelResolvent Φ P (hiddenMarginal ρ) lam f) ∧
      condMeanAmp ρ =ᵐ[hiddenMarginal ρ] regRidgelet Φ P (hiddenMarginal ρ) lam f ∧
      analysis Φ P (residualLp Φ P f ρ) =
        fun z => -lam * regRidgelet Φ P (hiddenMarginal ρ) lam f z :=
  LeanTends2Ridgelet.krr_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin

/-- **`thm:m1` (d), bounds** (reformulated): the library statement uses the proof
`memLp_condMeanAmp_of_isMinimizer ...` of `MemLp (condMeanAmp ρ) 2 (hiddenMarginal ρ)`
(a theorem of `Structure/GibbsMinimizer`); here that fact is an explicit hypothesis `hmem`. -/
theorem thm_m1_bounds (hmem : MemLp (condMeanAmp ρ) 2 (hiddenMarginal ρ)) :
    ‖residualLp Φ P f ρ‖ ≤ ‖f‖ ∧
      (∀ z, |analysis Φ P (residualLp Φ P f ρ) z| ≤ ‖f‖) ∧
      (∀ z, |-analysis Φ P (residualLp Φ P f ρ) z / lam| ≤ ‖f‖ / lam) ∧
      (∀ᵐ z ∂hiddenMarginal ρ, |condMeanAmp ρ z| ≤ ‖f‖ / lam) ∧
      ‖hmem.toLp (condMeanAmp ρ)‖ ≤ ‖f‖ / (2 * √lam) :=
  LeanTends2Ridgelet.bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin

/-- **`thm:m1` (d), moments** (reformulated as `thm_m1_bounds`). -/
theorem thm_m1_moments (hmem : MemLp (condMeanAmp ρ) 2 (hiddenMarginal ρ)) :
    ∫ θ, |θ.1| ∂ρ ≤ ‖f‖ / lam + √(2 * β / (Real.pi * lam)) ∧
      ∫ θ, θ.1 ^ 2 ∂ρ = ‖hmem.toLp (condMeanAmp ρ)‖ ^ 2 + β / lam ∧
      ∫ θ, θ.1 ^ 2 ∂ρ ≤ min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam :=
  LeanTends2Ridgelet.moments_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin

end GibbsMinimizer

/-! ### `Structure/GradientFlow` -/
section GradientFlow

open MeasureTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) {lam : ℝ} (V : Z → ℝ)

/-- **`thm:m1prime` (a)**: at a stationary point the amplitudes are `-s°(z_ℓ)/λ`. -/
theorem thm_m1prime_amplitude (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) :
    (θ ℓ).1 = -(empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2) / lam :=
  LeanTends2Ridgelet.stationary_amplitude Φ x y V hΦ hV hlam hθ ℓ

/-- **`thm:m1prime` (a′)**: the hidden parameters are critical points of `s°²/(2λ) - V`. -/
theorem thm_m1prime_hidden (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) :
    fderiv ℝ (fun z => empAnalysis Φ x (residual Φ x y θ) z ^ 2 / (2 * lam) - V z) (θ ℓ).2
      = 0 :=
  LeanTends2Ridgelet.stationary_hidden Φ x y V hΦ hV hlam hθ ℓ

/-- **`thm:m1prime` (b)**: the residual is `-λ (K° + λ)⁻¹ y`. -/
theorem thm_m1prime_krr (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) :
    residual Φ x y θ = -(lam • (particleResolvent Φ x hlam θ).symm y) :=
  LeanTends2Ridgelet.stationary_residual_eq Φ x y V hΦ hV hlam hθ

/-- **`thm:m1prime` (b), loss**: the empirical loss at a stationary point. -/
theorem thm_m1prime_loss (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) :
    (1 / (2 * N)) * ∑ i, (finiteRealization Φ θ (x i) - y i) ^ 2 =
      lam ^ 2 / 2 * empNorm ((particleResolvent Φ x hlam θ).symm y) ^ 2 :=
  LeanTends2Ridgelet.stationary_loss Φ x y V hΦ hV hlam hθ

end GradientFlow

/-! ### `Structure/NoRegularization` -/
section NoRegularization

open MeasureTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- **`prop:no-regularization` (3)**: exponential convergence to the ridge solution. -/
theorem prop_no_regularization_lambda_rate {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z lam y γ) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t - ridgeSolution Φ x z hlam y‖ ≤
      Real.exp (-lam * t) * ‖γ 0 - ridgeSolution Φ x z hlam y‖ :=
  LeanTends2Ridgelet.IsFixedFeatureFlow.norm_sub_ridgeSolution_le Φ x z hlam hγ ht

/-- **`prop:no-regularization` (1)**: without regularization the flow converges to the
pseudo-inverse solution plus the kernel component of the initial point. -/
theorem prop_no_regularization_endpoint (hM : 0 < M) (hN : 0 < N)
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z 0 y γ) :
    Filter.Tendsto γ Filter.atTop (nhds (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
      (LinearMap.ker (synthE Φ x z)).starProjection (γ 0))) :=
  LeanTends2Ridgelet.IsFixedFeatureFlow.tendsto_endpoint Φ x z hM hN hγ

/-- **`prop:no-regularization` (2)**: the endpoint differs from the pseudo-inverse solution by
the kernel component of the initial point. -/
theorem prop_no_regularization_nullspace (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N))
    (γ₀ : EuclideanSpace ℝ (Fin M)) :
    ‖pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection γ₀ -
        pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y‖ =
      ‖(LinearMap.ker (synthE Φ x z)).starProjection γ₀‖ ∧
    (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection γ₀ =
      pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y ↔
      (LinearMap.ker (synthE Φ x z)).starProjection γ₀ = 0) :=
  LeanTends2Ridgelet.endpoint_sub_pseudoInverse Φ x z hM hN y γ₀

/-- **`cor:necessity-amplitude`**: amplitude regularization is necessary to forget the
initialization. -/
theorem cor_necessity_amplitude (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N)) :
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin M), IsFixedFeatureFlow Φ x z 0 y γ →
      Filter.Tendsto γ Filter.atTop (nhds (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection (γ 0)))) ∧
    (∀ lam : ℝ, 0 < lam → ∀ γ : ℝ → EuclideanSpace ℝ (Fin M),
      IsFixedFeatureFlow Φ x z lam y γ → ∀ t : ℝ,
        (LinearMap.ker (synthE Φ x z)).starProjection (γ t) =
          Real.exp (-lam * t) • (LinearMap.ker (synthE Φ x z)).starProjection (γ 0)) :=
  LeanTends2Ridgelet.necessity_amplitude Φ x z hM hN y

end NoRegularization

/-! ## Section 5: the sample-size threshold -/

/-! ### `SampleThreshold/UniformDeviation` -/
section UniformDeviation

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z)
variable [Nonempty Z] {B Ymax : ℝ}
variable (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]
variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]

/-- **`lem:uniform-deviation`**: the uniform deviation tail bound. -/
theorem lem_uniform_deviation [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (hYm : 0 ≤ Ymax) (hB : 0 < B) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω | uniformDev Φ Q B ω ≤
      2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q +
        (B + Ymax) ^ 2 / 2 * √(Real.log (2 / δ) / (2 * N))} :=
  LeanTends2Ridgelet.uniformDev_tail_bound Φ Q hcont hY hYm hB hN hδ0 hδ1

end UniformDeviation

/-! ### `SampleThreshold/Main` -/
section SampleThresholdMain

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax lam β : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst}
  {ρs : Measure (ℝ × Z)} (hS : PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs)
  {N : ℕ} [NeZero N] {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
  (hE : EmpiricalMinimizers Φ lam β ν₀ ρN) [Nonempty Z]

include hS hE

/-- **`cor:m3-threshold`**: above the sample-size threshold, on the good event, both KL
divergences between the empirical and the population minimizer are at most `ε`. -/
theorem cor_m3_threshold {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N)) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : sampleThreshold C (momentBound lam β Ymax) Ymax m β ε δ ≤ N) {ω : Fin N → X × ℝ}
    (hω : ω ∈ goodEvent Φ Q (momentBound lam β Ymax) Ymax N δ) :
    (klDiv (ρN ω) ρs).toReal ≤ ε ∧ (klDiv ρs (ρN ω)).toReal ≤ ε :=
  LeanTends2Ridgelet.klDiv_le_of_sampleThreshold_le hS hE hC hRad hε hδ0 hδ1 hN hω

variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)

include hcont

/-- **`thm:m3`**: from the empirical to the population Gibbs minimizer, with probability at
least `1 - δ`. -/
theorem thm_m3 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      1 / 2 * ‖realizationLp Φ Q.fst (ρN ω) - realizationLp Φ Q.fst ρs‖ ^ 2 +
          β * (klDiv (ρN ω) ρs).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ ∧
        1 / 2 * empNorm (fun i => realization Φ (ρN ω) (ω i).1 - realization Φ ρs (ω i).1) ^ 2 +
          β * (klDiv ρs (ρN ω)).toReal ≤ deviationBound Φ Q (momentBound lam β Ymax) Ymax N δ} :=
  LeanTends2Ridgelet.main_bound hS hE hcont hδ0 hδ1

/-- **`cor:m3-convergence`**: convergence of the learned quantities, with probability at least
`1 - δ`. -/
theorem cor_m3_convergence {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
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
              √(deviationBound Φ Q (momentBound lam β Ymax) Ymax N (δ / 2) / (2 * β))} :=
  LeanTends2Ridgelet.convergence_bound hS hE hcont hδ0 hδ1

end SampleThresholdMain

/-! ### `SampleThreshold/Linearization` -/
section Linearization

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  {f : X → ℝ} (hf : IsRegressionFunction Q f) {Ymax : ℝ} (hfC : ∀ x, |f x| ≤ Ymax)
  (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst) (hff' : (f' : X → ℝ) =ᵐ[Q.fst] f)
  (hf' : ‖f'‖ ≤ Ymax)
  (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
  {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

include hlam hβ hf hfC hY hff' hf' hρs hmins hρN hminN

/-- **`thm:m3-double-prime`**: the linearized deterministic bounds with
`c₁ = max{1, 1/λ, Ymax/(λ√β)}`. -/
theorem thm_m3_double_prime {η' η'' : ℝ} (hG : residualDev Φ Q (linResidual Φ ρs) ω ≤ η')
    (hH : productDev Φ Q ω ≤ η'') (hN : cOne lam β Ymax ^ 2 * η'' ≤ 1 / 8) :
    empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + √(β * jeffreys ρs ρN) ≤
        9 * cOne lam β Ymax * η' ∧
      √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) ≤ 6 * cOne lam β Ymax * η' ∧
      coeffTV ρN ρs ≤ 10 * cOne lam β Ymax ^ 2 * η' ∧
      jeffreys ρs ρN ≤ 81 * cOne lam β Ymax ^ 2 * η' ^ 2 / β ∧
      tvDist ρN ρs ≤ 9 * cOne lam β Ymax / (2 * √β) * η' :=
  LeanTends2Ridgelet.m3_double_prime Φ Q ν₀ hlam hβ hf hfC hY f' hff' hf' ρs hρs hmins ω ρN hρN
    hminN hG hH hN

/-- **`cor:m3-convergence-prime`**: convergence of the learned quantities in the linearized
regime. -/
theorem cor_m3_convergence_prime {η' η'' : ℝ} (hG : residualDev Φ Q (linResidual Φ ρs) ω ≤ η')
    (hH : productDev Φ Q ω ≤ η'') (hN : cOne lam β Ymax ^ 2 * η'' ≤ 1 / 8) :
    tvDist ρN ρs ≤ 9 * cOne lam β Ymax / (2 * √β) * η' ∧
      tvDist (hiddenMarginal ρN) (hiddenMarginal ρs) ≤ 9 * cOne lam β Ymax / (2 * √β) * η' ∧
      (∀ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ≤
        1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η') ∧
        1 / lam * (empNorm (fun i => linDiff Φ ρN ρs (ω i).1) + η') ≤
          10 * cOne lam β Ymax / lam * η') ∧
      (∀ x, |linDiff Φ ρN ρs x| ≤ coeffTV ρN ρs ∧
        |linDiff Φ ρN ρs x| ≤ 10 * cOne lam β Ymax ^ 2 * η') ∧
      coeffTV ρN ρs / 2 ≤ 5 * cOne lam β Ymax ^ 2 * η' :=
  LeanTends2Ridgelet.m3_convergence_prime Φ Q ν₀ hlam hβ hf hfC hY f' hff' hf' ρs hρs hmins ω ρN
    hρN hminN hG hH hN

end Linearization

/-! ### `SampleThreshold/Complexity` and `Setting/SampleThreshold` -/
section Complexity

open MeasureTheory

/-- **`lem:tanh-complexity` (b)**: the Rademacher complexity of the tanh feature class is
`O(√((m+1)/N))`. -/
theorem lem_tanh_complexity_rademacher :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)),
      featureRademacher (tanhFeature m) N x ≤ C * √(((m : ℝ) + 1) / N) :=
  LeanTends2Ridgelet.tanh_featureRademacher_le

end Complexity

section PdimTanh

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-- **`lem:tanh-complexity` (a)**: the pseudo-dimension of the tanh feature class is at most
`m + 1`. -/
theorem lem_tanh_complexity_pdim (m : ℕ) : PdimLE (tanhFeature m).φ (m + 1) :=
  LeanTends2Ridgelet.tanhFeature_pdimLE m

end PdimTanh

/-! ## Section 6: regularization limits -/

/-! ### `RegularizationLimit/Energy` -/
section Energy

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
variable (hlam : 0 < lam) (hβ : 0 < β)
include hlam hβ
variable (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hρ hmin

omit [IsProbabilityMeasure ρ] hρ in
/-- **`thm:m4-energy` (a)**: the energy comparison with any representer. -/
theorem thm_m4_energy_comparison (hf : Representable Φ P ν₀ f) :
    (∀ u₀ : Lp ℝ 2 ν₀, synthesis Φ P ν₀ u₀ = f →
      populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
        lam / 2 * ‖u₀‖ ^ 2) ∧
    populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
      lam / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 :=
  LeanTends2Ridgelet.energy_comparison_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin hf

/-- **`thm:m4-energy` (d)**: the Pythagorean identity. -/
theorem thm_m4_energy_pythagoras {u₀ : Lp ℝ 2 ν₀} (hu₀ : synthesis Φ P ν₀ u₀ = f) :
    ‖u₀‖ ^ 2 = 4 / lam * populationRisk Φ P f ρ +
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 + ‖u₀ - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 +
      2 / (lam / β) * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal ρ)).toReal) :=
  LeanTends2Ridgelet.pythagoras_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hu₀

end Energy

/-! ### `RegularizationLimit/Convergence` -/
section Convergence

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
variable {lam β : ℕ → ℝ} {ρ : ℕ → Measure (ℝ × Z)} [∀ n, IsProbabilityMeasure (ρ n)]
  (hs : MinimizerSchedule Φ P f ν₀ lam β ρ)
include hs

/-- **`thm:m4-strong`, `L²` form**: the mean amplitude converges to the canonical ridgelet. -/
theorem thm_m4_strong_l2 :
    Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n) - canonicalRidgelet Φ P ν₀ f‖) atTop
      (𝓝 0) :=
  LeanTends2Ridgelet.tendsto_norm_meanAmpLp_sub_canonicalRidgelet Φ P f ν₀ hs

/-- **`thm:m4-strong`, TV form**: the coefficient measure converges in mass norm. -/
theorem thm_m4_strong_tv :
    Tendsto (fun n => SignedMeasure.massNorm (coeffMeasure (ρ n) -
      ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ))) atTop (𝓝 0) :=
  LeanTends2Ridgelet.tendsto_massNorm_coeffMeasure_sub Φ P f ν₀ hs

/-- **`thm:m4-weak`**: weak convergence of the coefficient measure and convergence of the
norms. -/
theorem thm_m4_weak [TopologicalSpace Z] [OpensMeasurableSpace Z] :
    (∀ g : Z →ᵇ ℝ, Tendsto (fun n => SignedMeasure.integral (coeffMeasure (ρ n)) g) atTop
      (𝓝 (SignedMeasure.integral (ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) g))) ∧
    Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖) atTop
      (𝓝 ‖canonicalRidgelet Φ P ν₀ f‖) :=
  LeanTends2Ridgelet.coeffMeasure_tendsto_weak Φ P f ν₀ hs

/-- **`cor:m4-little-o`**: the risk and the symmetrized KL are `o(λ)` and `o(λ/β)`. -/
theorem cor_m4_little_o :
    Tendsto (fun n => populationRisk Φ P f (ρ n) / lam n) atTop (𝓝 0) ∧
      Tendsto (fun n => ((klDiv (hiddenMarginal (ρ n)) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal (ρ n))).toReal) / (lam n / β n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖canonicalRidgelet Φ P ν₀ f - meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖) atTop
        (𝓝 0) :=
  LeanTends2Ridgelet.little_o Φ P f ν₀ hs

end Convergence

/-! ### `RegularizationLimit/OrderOfLimits`, `RegularizationLimit/OrderOfLimitsStage3` -/
section OrderOfLimits

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] (Ymax : ℝ)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (f : X → ℝ) (f' : Lp ℝ 2 Q.fst) [Nonempty Z]
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- **`thm:order-of-limits` (1)–(2)**: first `(λ, β) → 0`, then `N → ∞`. -/
theorem thm_order_of_limits_two_stages (hf : Representable Φ Q.fst ν₀ f') {C : ℝ} {m : ℕ}
    (hRad : ∀ N : ℕ, expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {g : Z → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ z, |g z| ≤ Cg)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ lam₀ κ₀ : ℝ, 0 < lam₀ ∧ 0 < κ₀ ∧ ∀ lam β : ℝ, lam ≤ lam₀ → lam / β ≤ κ₀ →
      ∀ {ρs : Measure (ℝ × Z)}, PopulationMinimizer Φ Q Ymax lam β ν₀ f f' ρs →
      ∀ {ρN : ∀ N : ℕ, (Fin N → X × ℝ) → Measure (ℝ × Z)},
        (∀ N, EmpiricalMinimizers Φ lam β ν₀ (ρN N)) →
      ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → 1 - δ ≤ (sampleLaw N Q).real {ω |
        |SignedMeasure.integral (coeffMeasure (ρN N ω)) g -
          ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀| ≤ 2 * ε / 3} :=
  LeanTends2Ridgelet.order_of_limits_two_stages Φ Q Ymax ν₀ f f' hcont hf hRad hg hCg0 hCg hε
    hδ0 hδ1

/-- **`thm:order-of-limits` (3)** (`cor:order-of-limits-static`): the three-stage order of
limits `(λ, β) → 0`, then `N → ∞`, then `M → ∞`, then `t → ∞`, under the ergodicity
assumption (E). -/
theorem thm_order_of_limits_three_stages (hf : Representable Φ Q.fst ν₀ f') {C : ℝ} {m : ℕ}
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
              ∫ z, g z * canonicalRidgelet Φ Q.fst ν₀ f' z ∂ν₀| ∂μt N ω M t ≤ ε} :=
  LeanTends2Ridgelet.order_of_limits_three_stages_eps Φ Q Ymax ν₀ f f' hcont hf hRad hg hCg0 hCg
    hε hδ0 hδ1

end OrderOfLimits

/-! ### `RegularizationLimit/TVReduction` -/
section TVReduction

open MeasureTheory
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) (lam : ℝ)

/-- **`prop:tv-reduction`**: the zero-temperature energy reduces to the TV-regularized
energy over signed measures. -/
theorem prop_tv_reduction (hlam : 0 ≤ lam) (ν : Measure Z)
    [IsProbabilityMeasure ν] :
    sInf (zeroTempEnergy Φ P f lam '' P₂ Z) = ⨅ γ : SignedMeasure Z, tvEnergy Φ P f lam γ :=
  LeanTends2Ridgelet.sInf_zeroTempEnergy_eq_iInf_tvEnergy Φ P f lam hlam ν

end TVReduction

/-! ## Section 4: dynamics -/

/-! ### `Dynamics/EntropySandwich` -/
section EntropySandwich

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **`lem:entropy-sandwich`**: the free-energy gap is sandwiched between `β KL(ρ ‖ ρ*)` and
`β KL(ρ ‖ proximal Gibbs of ρ)`. -/
theorem lem_entropy_sandwich (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z))
    [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ (proximalGibbs Φ P f lam β ν₀ ρ) ≠ ⊤ ∧
      β * (klDiv ρ ρs).toReal ≤ freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρs ∧
      freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρs ≤
        β * (klDiv ρ (proximalGibbs Φ P f lam β ν₀ ρ)).toReal :=
  LeanTends2Ridgelet.entropy_sandwich Φ P f ν₀ hlam hβ ρs hρs hmin ρ hρ

end EntropySandwich

/-! ### `Dynamics/Convergence` -/
section MFLDConvergence

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {ρ : ℝ → Measure (ℝ × Z)}

/-- **`thm:mfld-convergence`**: exponential convergence of the free energy along a mean-field
Langevin flow under a uniform LSI for the proximal Gibbs measures. -/
theorem thm_mfld_convergence (hlam : 0 < lam) (hβ : 0 < β) {α : ℝ}
    (hα : 0 < α) (hflow : IsMFLDFlow Φ P f lam β ν₀ ρ)
    (hlsi : ∀ t, 0 ≤ t → SatisfiesLSIKLParam (proximalGibbs Φ P f lam β ν₀ (ρ t)) α)
    (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
    {t : ℝ} (ht : 0 ≤ t) :
    freeEnergy Φ P f lam β ν₀ (ρ t) - freeEnergy Φ P f lam β ν₀ ρs ≤
      Real.exp (-(2 * α * β * t)) *
        (freeEnergy Φ P f lam β ν₀ (ρ 0) - freeEnergy Φ P f lam β ν₀ ρs) :=
  LeanTends2Ridgelet.freeEnergy_sub_le_exp_mul_of_isMFLDFlow Φ P f ν₀ hlam hβ hα hflow hlsi ρs
    hρs hmin ht

end MFLDConvergence

/-! ### `Dynamics/StaticChaos` -/
section StaticChaos

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}
  (hlam : 0 < lam) (hβ : 0 < β) (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
  (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρs hmin

/-- **`thm:static-chaos`**: the `M`-particle Gibbs measure is close to the product of the
mean-field minimizer. -/
theorem thm_static_chaos [NeZero M] :
    β * (klDiv (particleGibbs Φ P f lam β ν₀ M) (productMinimizer ρs M)).toReal +
      M / 2 * ∫ θ, ‖realizationLp Φ P (particleMeasure θ) - realizationLp Φ P ρs‖ ^ 2
        ∂particleGibbs Φ P f lam β ν₀ M ≤ 1 / 2 * ∫ p, p.1 ^ 2 ∂ρs :=
  LeanTends2Ridgelet.static_chaos Φ P f ν₀ hlam hβ ρs hρs hmin

/-- **`cor:static-chaos-test-function`**: test-function form of the static chaos, with an
explicit constant. -/
theorem cor_static_chaos_test_function [NeZero M] {g : Z → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - ∫ q, q.1 * g q.2 ∂ρs|
        ∂particleGibbs Φ P f lam β ν₀ M ≤
      ((min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) + Real.log 2 +
        4 * Real.exp (2 * (C * (‖f‖ / lam + √(2 * β / (Real.pi * lam))))) *
          Real.exp ((2 * C + ‖f‖ / β) ^ 2 * (β / lam) / 2)) / √M :=
  LeanTends2Ridgelet.integral_abs_avg_sub_le_of_isMinimizer_constant Φ P f ν₀ hlam hβ ρs hρs
    hmin hg hC

/-- **`thm:static-chaos-order`**: along an ergodic particle dynamics, the time averages of a
bounded test function eventually satisfy the static chaos bound. -/
theorem thm_static_chaos_order [NeZero M]
    {μt : ℝ → Measure (Fin M → ℝ × Z)}
    (hμt : IsErgodicToParticleGibbs μt (particleGibbs Φ P f lam β ν₀ M))
    {g : Z → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∫ θ, |(1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 * g (θ ℓ).2 - ∫ q, q.1 * g q.2 ∂ρs| ∂μt t ≤
      ((min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam) / (2 * β) + Real.log 2 +
        ∫ p, (p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs) ^ 2 *
          Real.exp |p.1 * g p.2 - ∫ q, q.1 * g q.2 ∂ρs| ∂ρs) / √M + ε :=
  LeanTends2Ridgelet.eventually_integral_abs_avg_sub_le_of_isErgodic Φ P f ν₀ hlam hβ ρs hρs
    hmin hμt hg hC hε

end StaticChaos

/-! ## Section 4: the tanh feature is smooth with bounded derivatives (`Dynamics/TanhSmoothBounded`) -/

section TanhSmoothBounded

open MeasureTheory

/-- **`lem:tanh-smooth-bounded`**: on inputs `|x| ≤ R` the tanh feature (A3), with the hidden
parameter in the Euclidean `ℝ^{m+1}`, is smooth with derivatives of every order bounded
uniformly in `x` and `z`. -/
theorem lem_tanh_smooth_bounded (m : ℕ) (R : ℝ) :
    ((tanhFeatureL2 m).restrict (Metric.closedBall 0 R)).SmoothBounded :=
  LeanTends2Ridgelet.tanhFeatureL2_smoothBounded m R

end TanhSmoothBounded

/-! ## Section 10: convergence rates -/

/-! ### `Rates/Main` -/
section Rates

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin
variable {a G : ℝ} (hsc : SourceCondition Φ P ν₀ f a G)
include hsc

/-- **`cor:rate-sinf`**: rates under a sup-norm bound on the mean amplitude. -/
theorem cor_rate_sinf {B : ℝ} (hB : ∀ z, |meanAmpFun Φ P f lam ρ z| ≤ B) {κ₀ : ℝ}
    (hκ₀ : lam / β ≤ κ₀) :
    ‖meanAmpLp Φ P f lam ν₀ ρ - canonicalRidgelet Φ P ν₀ f‖ ≤
        2 * sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β) + lam ^ min a 1 * G ∧
      SignedMeasure.massNorm
          (coeffMeasure ρ - ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) ≤
        3 * sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β) + lam ^ min a 1 * G ∧
      ‖realizationLp Φ P ρ - f‖ ≤
        sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ / 2 * Real.sqrt lam * (lam / β) +
          lam ^ min (a + 1 / 2) 1 * G :=
  LeanTends2Ridgelet.rates_of_supNormBound Φ P ν₀ f hlam hβ ρ hρ hmin hsc hB hκ₀

/-- **`cor:rate-high-temperature`**: rates in the high-temperature regime. -/
theorem cor_rate_high_temperature {β₀ κ₀ : ℝ} (hβ₀ : 0 < β₀) (hββ₀ : β₀ ≤ β) (hκ₀ : lam / β ≤ κ₀) :
    ‖meanAmpLp Φ P f lam ν₀ ρ - canonicalRidgelet Φ P ν₀ f‖ ≤
        2 * highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ * (1 / β + lam / β) +
          lam ^ min a 1 * G ∧
      SignedMeasure.massNorm
          (coeffMeasure ρ - ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) ≤
        3 * highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ * (1 / β + lam / β) +
          lam ^ min a 1 * G ∧
      ‖realizationLp Φ P ρ - f‖ ≤
        highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ / 2 * Real.sqrt lam * (1 / β + lam / β) +
          lam ^ min (a + 1 / 2) 1 * G :=
  LeanTends2Ridgelet.rates_highTemp Φ P ν₀ f hlam hβ ρ hρ hmin hsc hβ₀ hββ₀ hκ₀

end Rates

/-! ### `Rates/SourcePower` -/
section RatesPow

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
variable [MeasurableSpace.CountablyGenerated Z]
variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
  {a G : ℝ} (hsc : SourceConditionPow Φ P ν₀ f a G)
include hlam hβ hρ hmin hsc

/-- **`thm:m4-rate`** (general source condition (SC_a)): the coefficient rate
`2 Ξ + λ^{min(a,1)} G`. -/
theorem thm_m4_rate :
    ‖meanAmpLp Φ P f lam ν₀ ρ - canonicalRidgelet Φ P ν₀ f‖ ≤
      2 * weightDeviation Φ P f ν₀ lam β ρ + lam ^ min a 1 * G :=
  LeanTends2Ridgelet.rate_coefficient_pow Φ P ν₀ f hlam hβ ρ hρ hmin hsc

end RatesPow

/-! ### `Rates/JointSchedule` -/
section JointSchedule

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst} [Nonempty Z]
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- **`thm:joint-schedule` (i)**: the joint schedule of `N` and `λ` at fixed `β₀` under a
sup-norm bound. -/
theorem thm_joint_schedule_sinf {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G) (ha0 : 0 < a)
    (ha1 : a ≤ 1) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {β₀ Binf : ℝ} (hsup : SupNormBound Φ Q.fst f' ν₀ {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = β₀} Binf)
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (4 * (a + 2)) N) β₀ ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (4 * (a + 2)) N) β₀ ν₀ ρN)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (4 * (a + 2)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        ((2 * Ymax + √(2 * β₀ / Real.pi)) * statConst C m δ +
            2 * sinfConst Binf ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ (1 / β₀) / β₀ + G) *
          (N : ℝ) ^ (-(a / (4 * (a + 2))))} :=
  LeanTends2Ridgelet.joint_schedule_sinf hcont hsc ha0 ha1 hC hRad hsup hS hE hδ0 hδ1

/-- **`thm:joint-schedule` (ii)**: the joint schedule of `N`, `λ` and `β = λ^{-a}` in the
high-temperature regime. -/
theorem thm_joint_schedule_high_temperature {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (4 * (a + 2)) N)
      (scheduleLam (4 * (a + 2)) N ^ (-a)) ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (4 * (a + 2)) N)
      (scheduleLam (4 * (a + 2)) N ^ (-a)) ν₀ ρN)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (4 * (a + 2)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        ((2 * Ymax + 1) * statConst C m δ +
            4 * highTempConst ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ 1 1 + G) *
          (N : ℝ) ^ (-(a / (4 * (a + 2))))} :=
  LeanTends2Ridgelet.joint_schedule_highTemp hcont hsc ha0 ha1 hC hRad hS hE hδ0 hδ1

/-- **`cor:joint-schedule-improved` (i)**: the improved joint schedule `λ = N^{-1/(2(a+2))}` at
fixed `β₀` under a sup-norm bound (rate `N^{-a/(2(a+2))}`). -/
theorem cor_joint_schedule_improved_sinf {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C C' : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) (hYpos : 0 < Ymax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {β₀ Binf : ℝ}
    (hsup : SupNormBound Φ Q.fst f' ν₀ {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = β₀} Binf)
    (hN : max (min 1 (√β₀ / Binf) ^ (-(2 * (a + 2))))
      ((64 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2) ^ ((a + 2) / a)) ≤
        (N : ℝ))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (2 * (a + 2)) N) β₀ ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (2 * (a + 2)) N) β₀ ν₀ ρN) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (2 * (a + 2)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        (12 * (Binf + Ymax) * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) +
            2 * sinfConst Binf ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ (1 / β₀) / β₀ + G) *
          (N : ℝ) ^ (-(a / (2 * (a + 2))))} :=
  LeanTends2Ridgelet.joint_schedule_improved_sinf' hcont hsc ha0 ha1 hC hRad hRad' hYpos hδ0 hδ1 hsup hN
    hS hE

/-- **`cor:joint-schedule-improved` (ii)**: the improved joint schedule `λ = N^{-1/(2a+5)}`,
`β = λ^{-a}` without a sup-norm bound (rate `N^{-a/(2a+5)}`). -/
theorem cor_joint_schedule_improved_high_temperature {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C C' : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) (hYpos : 0 < Ymax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : max (min 1 ((1 / 2 * Real.exp (‖canonicalRidgelet Φ Q.fst ν₀ f'‖ ^ 2 / 4) *
          ‖canonicalRidgelet Φ Q.fst ν₀ f'‖) ^ (-2 : ℝ)) ^ (-(2 * a + 5)))
      ((64 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2) ^
        ((2 * a + 5) / (2 * a + 1))) ≤ (N : ℝ))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (2 * a + 5) N)
      (scheduleLam (2 * a + 5) N ^ (-a)) ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (2 * a + 5) N)
      (scheduleLam (2 * a + 5) N ^ (-a)) ν₀ ρN) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (2 * a + 5) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        (12 * (1 / 2 * Real.exp (‖canonicalRidgelet Φ Q.fst ν₀ f'‖ ^ 2 / 4) *
              ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ + Ymax) *
            (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) +
            4 * highTempConst ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ 1 1 + G) *
          (N : ℝ) ^ (-(a / (2 * a + 5)))} :=
  LeanTends2Ridgelet.joint_schedule_improved_highTemp' hcont hsc ha0 ha1 hC hRad hRad' hYpos hδ0 hδ1 hN
    hS hE

end JointSchedule

end LeanTends2Ridgelet.Challenge
