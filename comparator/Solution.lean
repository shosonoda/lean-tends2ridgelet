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

/-! ## Section 12: heavy-tailed hidden law -/

/-! ### `HeavyTail/BiasIntegral` -/
section BiasIntegral

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

/-- **`lem:bias-integral`**: `∫ (1 − tanh(u₁ − b) tanh(u₂ − b)) db = 2 xcoth(u₁ − u₂)`. -/
theorem lem_bias_integral (u₁ u₂ : ℝ) :
    ∫ b : ℝ, (1 - Real.tanh (u₁ - b) * Real.tanh (u₂ - b)) = 2 * xcoth (u₁ - u₂) :=
  LeanTends2Ridgelet.integral_one_sub_tanh_mul_tanh u₁ u₂

/-- **`lem:bias-truncation`**: the bias-truncation error `E_L(w; x, x')` is at most
`4 exp(−2(L − |w|))` for `|x|, |x'| ≤ 1`, `|w| ≤ L`. -/
theorem lem_bias_truncation {L w x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) (hw : |w| ≤ L) :
    EL L w x x' ≤ 4 * Real.exp (-(2 * (L - |w|))) :=
  LeanTends2Ridgelet.EL_le hx hx' hw

/-- **`rem:sign-network`**: the kernel of the sign feature with the uniform threshold law is
`K^{(∞)}(x, x') = 1 − c_α |x − x'|` on `[−1, 1]²`. -/
theorem rem_sign_network (α : ℝ) (hα : 0 < α) {x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    signFeature.kernelFun (uniformThreshold α) x x' = kernelInf α x x' :=
  LeanTends2Ridgelet.kernelFun_signFeature α hα hx hx'

/-- **`lem:normalizing-L`**: the normalizing constant of the truncated law,
`∫_{box_L} |w|^{α−1} = Z_L`. -/
theorem lem_normalizing_L (α L : ℝ) (hα : 0 < α) (hL : 1 ≤ L) :
    ∫ p in boxL L, |p.1| ^ (α - 1) = ZL α L :=
  LeanTends2Ridgelet.integral_boxL α L hα hL

end BiasIntegral

/-! ### `HeavyTail/KernelLimit` -/
section KernelLimit

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

/-- **`prop:kernel-decomposition`**: the truncated kernel
`K^{(L)}(x, x') = 1 − Ψ_L(x − x') / (L M_L) + ℰ_L(x, x') / (4 L M_L)`. -/
theorem prop_kernel_decomposition (α L x x' : ℝ) (hα : 0 < α) (hL : 1 < L) (hx : |x| ≤ 1)
    (hx' : |x'| ≤ 1) :
    KL α L x x' = 1 - PsiL α L (x - x') / (L * MLconst α L) +
      calEL α L x x' / (4 * L * MLconst α L) :=
  LeanTends2Ridgelet.KL_eq α L x x' hα hL hx hx'

/-- **`thm:kernel-limit`**: `|K^{(L)}(x, x') − K^{(∞)}(x, x')| ≤ C_α L^{−min(1, 2α)}` for
`0 < α < 1`, `L ≥ 2` and `|x|, |x'| ≤ 1`. -/
theorem thm_kernel_limit (α L x x' : ℝ) (hα : 0 < α) (hα1 : α < 1) (hL : 2 ≤ L)
    (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    |KL α L x x' - kernelInf α x x'| ≤ Calpha α * L ^ (-min 1 (2 * α)) :=
  LeanTends2Ridgelet.abs_KL_sub_kernelInf_le α L x x' hα hα1 hL hx hx'

end KernelLimit

/-! ### `HeavyTail/Resolvent` -/
section Resolvent

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

section Stability

variable (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- **`thm:order-of-limits-L` (a)**: stability of the resolvent quadratic form in the kernel
operator, `|Q^ν_λ(f) − Q^{ν'}_λ(f)| ≤ ‖K_ν − K_{ν'}‖ ‖f‖² / λ²`. -/
theorem thm_order_of_limits_L_a (f : Lp ℝ 2 P) :
    |Qlam Φ P ν lam f - Qlam Φ' P ν' lam f| ≤
      ‖kernelOp Φ P ν - kernelOp Φ' P ν'‖ / lam ^ 2 * ‖f‖ ^ 2 :=
  LeanTends2Ridgelet.abs_Qlam_sub_le Φ P ν Φ' ν' hlam f

/-- **`thm:limit-ridgelet` (a)**: pointwise stability of the regularized ridgelet transform in
the hidden law, `|R_{λ,ν} f (z) − R_{λ,ν'} f (z)| ≤ ‖K_ν − K_{ν'}‖ ‖f‖ / λ²`. -/
theorem thm_limit_ridgelet_a (ν' : Measure Z) [IsProbabilityMeasure ν'] (f : Lp ℝ 2 P) (z : Z) :
    |regRidgelet Φ P ν lam f z - regRidgelet Φ P ν' lam f z| ≤
      ‖kernelOp Φ P ν - kernelOp Φ P ν'‖ / lam ^ 2 * ‖f‖ :=
  LeanTends2Ridgelet.abs_regRidgelet_sub_le Φ P ν hlam ν' f z

end Stability

section NotRepresentable

variable (f : Lp ℝ 2 P)

/-- **`thm:order-of-limits-L` (b)**: `λ ↦ Q^ν_λ(f)` is non-increasing; it converges to
`‖u†‖²` as `λ ↓ 0` when `f` is representable and diverges to `+∞` otherwise. -/
theorem thm_order_of_limits_L_b :
    (∀ lam lam' : ℝ, 0 < lam → lam ≤ lam' → Qlam Φ P ν lam' f ≤ Qlam Φ P ν lam f) ∧
      (Representable Φ P ν f →
        Tendsto (fun lam => Qlam Φ P ν lam f) (𝓝[>] 0) (𝓝 (‖canonicalRidgelet Φ P ν f‖ ^ 2))) ∧
      (¬ Representable Φ P ν f → Tendsto (fun lam => Qlam Φ P ν lam f) (𝓝[>] 0) atTop) :=
  LeanTends2Ridgelet.Qlam_limit Φ P ν f

end NotRepresentable

end Resolvent

/-! ### `HeavyTail/EnergyNoR` -/
section EnergyNoR

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z))
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hmin

/-- **`prop:energy-no-R` (a)**: the minimal free energy is at most `(λ/2) Q^{ν₀}_λ(f)`, without
the representability assumption (R). -/
theorem prop_energy_no_R_energy :
    populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤
      lam / 2 * Qlam Φ P ν₀ lam f :=
  LeanTends2Ridgelet.energy_le_Qlam_of_isMinimizer Φ P f ν₀ hlam hβ ρ hmin

variable [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
include hρ

/-- **`prop:energy-no-R` (c)**: the consequences of the energy bound for the minimizer, the
residual, the KL terms and the mean amplitude, all in terms of `Q^{ν₀}_λ(f)`. -/
theorem prop_energy_no_R_c :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f ∧
      (klDiv ρ (gibbsRef lam β ν₀)).toReal ≤ lam / β / 2 * Qlam Φ P ν₀ lam f ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal ≤ lam / β / 2 * Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
        2 * β / lam * (klDiv (hiddenMarginal ρ) ν₀).toReal +
        2 / lam * populationRisk Φ P f ρ ≤ Qlam Φ P ν₀ lam f :=
  LeanTends2Ridgelet.energy_consequences_no_R Φ P f ν₀ hlam hβ ρ hmin hρ

end EnergyNoR

/-! ### `HeavyTail/RKHS` -/
section RKHS

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:rkhs-H1` (ii)**: `F ∈ L²(P_X)` is representable by the sign network with the uniform
threshold law iff it has an `H¹(−1, 1)` representative. -/
theorem thm_rkhs_H1_ii (F : Lp ℝ 2 PX) :
    Representable signFeature PX (uniformThreshold α) F ↔
      ∃ f g : ℝ → ℝ, MemH1 f g ∧ (F : ℝ → ℝ) =ᵐ[PX] f :=
  LeanTends2Ridgelet.representable_iff_memH1 α F

/-- **`thm:rkhs-H1` (iii)**: the canonical ridgelet norm equals the `H¹` norm,
`‖u†‖²_{L²(ϖ)} = ‖f‖²_{ℋ_∞}`. -/
theorem thm_rkhs_H1_iii {f g : ℝ → ℝ} (h : MemH1 f g) {F : Lp ℝ 2 PX}
    (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    ‖canonicalRidgelet signFeature PX (uniformThreshold α) F‖ ^ 2 = h1NormSq α f g :=
  LeanTends2Ridgelet.norm_canonicalRidgelet_sq_eq_h1NormSq α h hF

/-- **`thm:rkhs-H1` (v)**: the kernel of the synthesis operator `S_ϖ` consists of the `u`
vanishing on `(−1, 1)` with equal integrals over the two outer intervals. -/
theorem thm_rkhs_H1_v (u : Lp ℝ 2 (uniformThreshold α)) :
    u ∈ (synthesis signFeature PX (uniformThreshold α)).ker ↔
      ((u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 ∧
        ∫ t in (-ellAlpha α)..(-1), u t = ∫ t in (1 : ℝ)..(ellAlpha α), u t) :=
  LeanTends2Ridgelet.mem_ker_synthesis_iff α u

/-- **`thm:range-K-limit` (i), `⊆`**: `K^{(∞)} g₀` has an `H²` representative `f` with
`g₀ = −ℓ_α f''` and the boundary conditions of `ran K^{(∞)}`. -/
theorem thm_range_K_limit_i_subset (g₀ : Lp ℝ 2 PX) :
    ∃ f g h : ℝ → ℝ, MemH2 f g h ∧
      (kernelOp signFeature PX (uniformThreshold α) g₀ : ℝ → ℝ) =ᵐ[PX] f ∧
      (g₀ : ℝ → ℝ) =ᵐ[PX] (fun x => -ellAlpha α * h x) ∧ RangeKInfBoundary α f g :=
  LeanTends2Ridgelet.memH2_kernelOp α g₀

/-- **`thm:range-K-limit` (i), `⊇`**: an `H²` function with the boundary conditions is
`K^{(∞)} G₀` with `G₀ = −ℓ_α f''`. -/
theorem thm_range_K_limit_i_supset {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g)
    {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    kernelOp signFeature PX (uniformThreshold α) G₀ = F :=
  LeanTends2Ridgelet.kernelOp_eq_of_memH2 α h2 hb hF hG

end RKHS

/-! ### `HeavyTail/OrderOfLimitsL` -/
section OrderOfLimitsL

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

section KernelLimitOperator

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:kernel-limit-operator`** (reformulated): `‖K^{(L)} − K^{(∞)}‖ ≤ ε_L = C_α L^{−min(1,2α)}`
for `0 < α < 1` and `L ≥ 2`. The library derives `IsProbabilityMeasure (truncatedLaw α L)` from
`Fact (1 < L)` by an instance of the theorem module; here it is an instance hypothesis. -/
theorem thm_kernel_limit_operator (hα1 : α < 1) {L : ℝ} [Fact (1 < L)]
    [IsProbabilityMeasure (truncatedLaw α L)] (hL : 2 ≤ L) :
    ‖kernelOp tanhFeature1 PX (truncatedLaw α L) - kernelOp signFeature PX (uniformThreshold α)‖ ≤
      Calpha α * L ^ (-min 1 (2 * α)) :=
  LeanTends2Ridgelet.norm_kernelOp_truncatedLaw_sub_le α hα1 hL

end KernelLimitOperator

section OrderOfLimits

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:order-of-limits-L` (b), `H¹` form**: for `F` with an `H¹(−1, 1)` representative,
`Q^{(∞)}_λ(F) → ‖f‖²_{ℋ_∞}` as `λ ↓ 0`. -/
theorem thm_order_of_limits_L_b_H1 {f g : ℝ → ℝ} (h : MemH1 f g) {F : Lp ℝ 2 PX}
    (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    Tendsto (fun lam => Qlam signFeature PX (uniformThreshold α) lam F) (𝓝[>] 0)
      (𝓝 (h1NormSq α f g)) :=
  LeanTends2Ridgelet.tendsto_Qlam_signFeature_of_memH1 α h hF

/-- **`thm:order-of-limits-L` (c), the inner limit** (reformulated): for fixed `λ > 0`,
`Q^{(L)}_λ(F) → Q^{(∞)}_λ(F)` as `L → ∞` (the law clamped at `L ≥ 2`). The library derives
`IsProbabilityMeasure (truncatedLawMax α L)` by an instance of the theorem module; here it is an
instance hypothesis. -/
theorem thm_order_of_limits_L_c_inner (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (F : Lp ℝ 2 PX)
    [∀ L : ℝ, IsProbabilityMeasure (truncatedLawMax α L)] :
    Tendsto (fun L : ℝ => Qlam tanhFeature1 PX (truncatedLawMax α L) lam F) atTop
      (𝓝 (Qlam signFeature PX (uniformThreshold α) lam F)) :=
  LeanTends2Ridgelet.tendsto_Qlam_truncatedLaw α hα1 hlam F

end OrderOfLimits

section LUniform

variable (α : ℝ) [Fact (0 < α)] (hα1 : α < 1) (F : Lp ℝ 2 PX) {lam β : ℝ} (hlam : 0 < lam)
  (hβ : 0 < β) (ρ : ℕ → Measure (ℝ × (ℝ × ℝ)))
  (hmin : ∀ L : ℕ, ∀ ρ' ∈ Domain lam β (truncatedLawMax α L),
    freeEnergy tanhFeature1 PX F lam β (truncatedLawMax α L) (ρ L) ≤
      freeEnergy tanhFeature1 PX F lam β (truncatedLawMax α L) ρ')
  {f g : ℝ → ℝ} (h : MemH1 f g) (hF : (F : ℝ → ℝ) =ᵐ[PX] f)
include hα1 hlam hβ hmin h hF

/-- **`cor:L-uniform`**: for fixed `(λ, β)` and `F` with an `H¹(−1, 1)` representative, the
minimal free energies with the truncated laws `ν_0^{(L)}` satisfy
`limsup_L ℱ_L(ρ*_L) ≤ (λ/2) Q^{(∞)}_λ(F) ≤ (λ/2) ‖f‖²_{ℋ_∞}`. -/
theorem cor_L_uniform :
    limsup (fun L : ℕ => populationRisk tanhFeature1 PX F (ρ L) +
        β * (klDiv (ρ L) (gibbsRef lam β (truncatedLawMax α L))).toReal) atTop ≤
      lam / 2 * Qlam signFeature PX (uniformThreshold α) lam F ∧
    lam / 2 * Qlam signFeature PX (uniformThreshold α) lam F ≤ lam / 2 * h1NormSq α f g :=
  LeanTends2Ridgelet.limsup_energy_truncatedLaw_le α hα1 F hlam hβ ρ hmin h hF

end LUniform

section LimitRidgelet

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:limit-ridgelet` (b), `H²` form**: for `f ∈ ran K^{(∞)}` given by an `H²` function with
the boundary conditions, `f = K^{(∞)} G₀`, `R^{(∞)}_λ f → u†_∞ = S* G₀` uniformly on `ℝ²` as
`λ ↓ 0`, and `u†_∞` has the explicit form `−((1+α)/(2α)) ∫ tanh(wx − b) f''(x) dx`. -/
theorem thm_limit_ridgelet_b_H2 {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g) {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    kernelOp signFeature PX (uniformThreshold α) G₀ = F ∧
      TendstoUniformly (fun lam => RinfLam α lam F) (uInf G₀) (𝓝[>] 0) ∧
      ∀ w b : ℝ, uInf G₀ (w, b) =
        -((1 + α) / (2 * α)) * ∫ x in (-1 : ℝ)..1, Real.tanh (w * x - b) * h x :=
  LeanTends2Ridgelet.tendstoUniformly_RinfLam_of_memH2 α h2 hb hF hG

end LimitRidgelet

section RayLimit

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:limit-ridgelet` (c), explicit form**: the ray limits of `u†_∞`: for `t ∈ (−1, 1)`,
`u†_∞(w, wt) → ±ℓ_α f'(t)` as `w → ±∞`; for `|t| > 1` the limits are `∓(1+α)(f(1)+f(−1))/2`. -/
theorem thm_limit_ridgelet_c_explicit {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    (∀ t ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop (𝓝 (ellAlpha α * g t)) ∧
        Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atBot (𝓝 (-(ellAlpha α * g t)))) ∧
      (∀ t : ℝ, 1 < t → Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop
        (𝓝 (-((1 + α) * ((f 1 + f (-1)) / 2))))) ∧
      (∀ t : ℝ, t < -1 → Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop
        (𝓝 ((1 + α) * ((f 1 + f (-1)) / 2)))) :=
  LeanTends2Ridgelet.tendsto_uInf_ray_explicit α h2 hb hG

end RayLimit

end OrderOfLimitsL

/-! ### `HeavyTail/Spectrum` -/
section Spectrum

open MeasureTheory Real Set Filter Topology intervalIntegral
open scoped ENNReal

/-- **`thm:limit-spectrum` (iii), odd eigenfunctions**: `sin(κ x)` with `cos κ = 0` is an
eigenfunction of `K^{(∞)}` with eigenvalue `c_α / κ²`. -/
theorem thm_limit_spectrum_iii_odd (α κ : ℝ) (hκ : 0 < κ) (hcos : Real.cos κ = 0) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Kinf α (fun t => Real.sin (κ * t)) x = cAlpha α / κ ^ 2 * Real.sin (κ * x) :=
  LeanTends2Ridgelet.Kinf_sin α κ hκ hcos hx

/-- **`thm:limit-spectrum` (iii), even eigenfunctions**: `cos(κ x)` with `κ sin κ = α cos κ` is
an eigenfunction of `K^{(∞)}` with eigenvalue `c_α / κ²`. -/
theorem thm_limit_spectrum_iii_even (α κ : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hroot : κ * Real.sin κ = α * Real.cos κ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Kinf α (fun t => Real.cos (κ * t)) x = cAlpha α / κ ^ 2 * Real.cos (κ * x) :=
  LeanTends2Ridgelet.Kinf_cos α κ hα hκ hroot hx

/-- **`thm:limit-spectrum` (iii), exhaustion**: every continuous eigenfunction of `K^{(∞)}` with
a positive eigenvalue is one of the sine or cosine eigenfunctions. -/
theorem thm_limit_spectrum_iii_exhaustion (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) (hne : ∃ x ∈ Icc (-1 : ℝ) 1, g x ≠ 0)
    (heig : ∀ x ∈ Icc (-1 : ℝ) 1, Kinf α g x = μ * g x) :
    ∃ κ : ℝ, 0 < κ ∧ μ = cAlpha α / κ ^ 2 ∧
      ((Real.cos κ = 0 ∧ ∃ A : ℝ, A ≠ 0 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g x = A * Real.sin (κ * x)) ∨
       (κ * Real.tan κ = α ∧
        ∃ B : ℝ, B ≠ 0 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g x = B * Real.cos (κ * x))) :=
  LeanTends2Ridgelet.limit_spectrum_iii_exhaustion α μ hα hμ g hg hne heig

/-- **`thm:limit-spectrum` (ii)**: a continuous eigenfunction of `K^{(∞)}` with a positive
eigenvalue is `C²` on `(−1, 1)` and solves `μ g'' = −c_α g`. -/
theorem thm_limit_spectrum_ii (α μ : ℝ) (hμ : 0 < μ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-1) 1)) (heig : ∀ x ∈ Icc (-1 : ℝ) 1, Kinf α g x = μ * g x) :
    (∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ g x) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv g) x) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, μ * deriv (deriv g) x = -cAlpha α * g x) :=
  LeanTends2Ridgelet.limit_spectrum_ii α μ hμ g hg heig

/-- **`cor:two-sided`**: the two-sided bounds `4c_α/(π²(k+1)²) ≤ μ_k ≤ 4c_α/(π²k²)` on the
eigenvalues of `K^{(∞)}`, `k ≥ 1`. -/
theorem cor_two_sided {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    4 * cAlpha α / (Real.pi ^ 2 * (k + 1) ^ 2) ≤ mu α k ∧
      mu α k ≤ 4 * cAlpha α / (Real.pi ^ 2 * k ^ 2) :=
  LeanTends2Ridgelet.two_sided hα hk

/-- **`cor:two-sided`, the top eigenvalue**: `1/(1+α) ≤ μ_0 < 1`. -/
theorem cor_two_sided_mu_zero {α : ℝ} (hα : 0 < α) : 1 / (1 + α) ≤ mu α 0 ∧ mu α 0 < 1 :=
  LeanTends2Ridgelet.mu_zero_bounds hα

/-- **`thm:finite-L-window` (b)**: eigenvalues `μ^{(L)}_k` within `ε` of `μ_k` inherit two-sided
bounds of the same order as long as `ε ≤ 2c_α/(π²(k+1)²)`. -/
theorem thm_finite_L_window_b {α : ℝ} (hα : 0 < α) (μL : ℕ → ℝ) (ε : ℝ)
    (h : ∀ k, |μL k - mu α k| ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hkε : ε ≤ 2 * cAlpha α / (Real.pi ^ 2 * (k + 1) ^ 2)) :
    2 * cAlpha α / (Real.pi ^ 2 * (k + 1) ^ 2) ≤ μL k ∧
      μL k ≤ 6 * cAlpha α / (Real.pi ^ 2 * k ^ 2) :=
  LeanTends2Ridgelet.finite_L_window_b hα μL ε h hk hkε

end Spectrum

/-! ### `HeavyTail/DoubleLimit` -/
section DoubleLimit

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']

section Pythagoras

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-- **`lem:ht-pythagoras`**: the Pythagoras identity of the Tikhonov functional at the free-energy
minimizer, for an arbitrary competitor `u ∈ L²(ν₀)` and without (R). -/
theorem lem_ht_pythagoras (u : Lp ℝ 2 ν₀) :
    lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2 =
      lam⁻¹ * ‖residualLp Φ P f ρ‖ ^ 2 + ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
        lam⁻¹ * ‖synthesis Φ P ν₀ u - realizationLp Φ P ρ‖ ^ 2 +
        ‖u - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 +
        2 / (lam / β) * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
          (klDiv ν₀ (hiddenMarginal ρ)).toReal) :=
  LeanTends2Ridgelet.pythagoras_general Φ P f ν₀ hlam hβ ρ hρ hmin u

/-- **`lem:ht-master`**: the master inequality: the distance of the mean amplitude to `S*_{ν*} h`
is controlled by the Tikhonov residual of `h` and the total variation `‖ν* − ν₀‖`. -/
theorem lem_ht_master (h : Lp ℝ 2 P) :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) h‖ ^ 2 ≤
      lam⁻¹ * ‖kernelOp Φ P ν₀ h + lam • h - f‖ ^ 2 +
        ‖h‖ ^ 2 * ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm :=
  LeanTends2Ridgelet.master_inequality Φ P f ν₀ hlam hβ ρ hρ hmin h

end Pythagoras

section DoubleLimitFixed

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] (g : Lp ℝ 2 P)
  (hf : f = kernelOp Φ' P ν' g)
include hlam hβ hρ hmin hf

/-- **`thm:ht-double-limit` (a)**: for `f = K_∞ g`, the mean amplitude is close to `S*_{ν*} g`
(and to `S*_{ν₀} g`) up to `‖K_{ν₀} − K_∞‖/√λ + √λ` and `√(κ Q_λ(f))`, `κ = λ/β`. -/
theorem thm_ht_double_limit_a :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤
        ‖g‖ ^ 2 * ((‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / √lam + √lam) ^ 2 +
          √(lam / β * Qlam Φ P ν₀ lam f)) ∧
      ‖meanAmpLp Φ P f lam ν₀ ρ - synthesisAdjoint Φ P ν₀ g‖ ^ 2 ≤
        Real.exp (lam / β / 2 * Qlam Φ P ν₀ lam f) *
          (‖g‖ ^ 2 * ((‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / √lam + √lam) ^ 2 +
            √(lam / β * Qlam Φ P ν₀ lam f))) :=
  LeanTends2Ridgelet.double_limit_amplitude Φ P f ν₀ hlam hβ ρ hρ hmin Φ' ν' g hf

/-- **`thm:ht-double-limit` (b)**: for `f = K_∞ g`, the residual and the symmetrized KL between
`ν*` and `ν₀` are bounded by `‖K_{ν₀} − K_∞‖² ‖g‖² + λ ⟪K_{ν₀} g, g⟫` (times `κ/2` for the KL). -/
theorem thm_ht_double_limit_b :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤
        ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + lam * ⟪kernelOp Φ P ν₀ g, g⟫ ∧
      ‖residualLp Φ P f ρ‖ ^ 2 ≤
        ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ ^ 2 * ‖g‖ ^ 2 +
          lam * (⟪f, g⟫ + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ * ‖g‖ ^ 2) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal ≤
        lam / β / 2 *
          (lam⁻¹ * ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫) :=
  LeanTends2Ridgelet.double_limit_realization Φ P f ν₀ hlam hβ ρ hρ hmin Φ' ν' g hf

/-- **`thm:ht-double-limit`, the rate**: with the balanced choice `λ = ‖K_{ν₀} − K_∞‖`, the
amplitude error is `O(√λ + (κ)^{1/4})`. -/
theorem thm_ht_double_limit_rate (hδ : lam = ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖) :
    Qlam Φ P ν₀ lam f ≤ ⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2 ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤
        ‖g‖ ^ 2 * (4 * lam + √(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2))) ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ≤
        ‖g‖ * (2 * √lam + √(√(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2)))) ∧
      (lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2) ≤ 1 →
        ‖meanAmpLp Φ P f lam ν₀ ρ - synthesisAdjoint Φ P ν₀ g‖ ^ 2 ≤
          Real.exp (1 / 2) *
            (‖g‖ ^ 2 * (4 * lam + √(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2))))) :=
  LeanTends2Ridgelet.double_limit_rate Φ P f ν₀ hlam hβ ρ hρ hmin Φ' ν' g hf hδ

end DoubleLimitFixed

section Schedule

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] (g : Lp ℝ 2 P)
  (hf : f = kernelOp Φ' P ν' g)
  (ν : ℕ → Measure Z) [∀ L, IsProbabilityMeasure (ν L)] (lam β : ℕ → ℝ)
  (hlam : ∀ L, 0 < lam L) (hβ : ∀ L, 0 < β L)
  (ρ : ℕ → Measure (ℝ × Z)) [∀ L, IsProbabilityMeasure (ρ L)]
  (hρ : ∀ L, klDiv (ρ L) (gibbsRef (lam L) (β L) (ν L)) ≠ ⊤)
  (hmin : ∀ L, ∀ ρ' ∈ Domain (lam L) (β L) (ν L),
    freeEnergy Φ P f (lam L) (β L) (ν L) (ρ L) ≤ freeEnergy Φ P f (lam L) (β L) (ν L) ρ')
  (hδ : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖) atTop (𝓝 0))
  (hlam0 : Tendsto lam atTop (𝓝 0))
  (hκ : Tendsto (fun L => lam L / β L) atTop (𝓝 0))
  (hδlam : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ ^ 2 / lam L) atTop (𝓝 0))
include hf hlam hβ hρ hmin hδ hlam0 hκ hδlam

/-- **`thm:ht-double-limit` (c)**: along a schedule `(ν_L, λ_L, β_L)` with `‖K_{ν_L} − K_∞‖ → 0`,
`λ_L → 0`, `λ_L/β_L → 0` and `‖K_{ν_L} − K_∞‖²/λ_L → 0`, the mean amplitudes converge to
`S* g` in `L²(ν*_L)` and `L²(ν_L)`, the coefficient measures converge in total variation, and the
residuals and the symmetrized KL terms vanish. -/
theorem thm_ht_double_limit_c :
    Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
        synthesisAdjoint Φ P (hiddenMarginal (ρ L)) g‖) atTop (𝓝 0) ∧
      Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (ν L) (ρ L) - synthesisAdjoint Φ P (ν L) g‖)
        atTop (𝓝 0) ∧
      Tendsto (fun L => (coeffMeasure (ρ L) - (ν L).withDensityᵥ (analysis Φ P g)).massNorm)
        atTop (𝓝 0) ∧
      Tendsto (fun L => ‖residualLp Φ P f (ρ L)‖) atTop (𝓝 0) ∧
      Tendsto (fun L => (klDiv (hiddenMarginal (ρ L)) (ν L)).toReal +
        (klDiv (ν L) (hiddenMarginal (ρ L))).toReal) atTop (𝓝 0) :=
  LeanTends2Ridgelet.double_limit_schedule Φ P f Φ' ν' g hf ν lam β hlam hβ ρ hρ hmin hδ hlam0 hκ
    hδlam

end Schedule

section H1

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] {Hf : ℝ}
  (hH : ∀ s, 0 < s → Qlam Φ' P ν' s f ≤ Hf)
include hlam hH

/-- **`prop:ht-H1` (a)**: for `f` in the "`H¹`" class `sup_s Q^∞_s(f) ≤ H_f`, the sharp resolvent
bound `‖(K_∞ + λ)⁻¹ f‖² ≤ H_f/(4λ)` and `Q^{ν₀}_λ(f) ≤ H_f (1 + ‖K_{ν₀} − K_∞‖/(2λ))²`. -/
theorem prop_ht_H1_a :
    ‖kernelResolvent Φ' P ν' lam f‖ ^ 2 ≤ Hf / (4 * lam) ∧
      Qlam Φ P ν₀ lam f ≤ Hf * (1 + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / (2 * lam)) ^ 2 :=
  LeanTends2Ridgelet.H1_Qlam_le Φ P f ν₀ hlam Φ' ν' hH

variable (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hβ hρ hmin

/-- **`prop:ht-H1` (b)**: the realization, KL and amplitude bounds at the minimizer for `f` in the
"`H¹`" class; in particular `‖S_{ν*} m* − f‖ ≤ √H_f (√λ + ‖K_{ν₀} − K_∞‖/(2√λ))`. -/
theorem prop_ht_H1_b :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f ∧
      ‖residualLp Φ P f ρ‖ ≤
        √Hf * (√lam + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / (2 * √lam)) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal ≤
        lam / β / 2 * Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ Qlam Φ P ν₀ lam f :=
  LeanTends2Ridgelet.H1_realization Φ P f ν₀ hlam hβ Φ' ν' hH ρ hρ hmin

/-- **`prop:ht-H1` (c)**: the mean amplitude is close to `S*_{ν*} (K_∞ + λ)⁻¹ f`, with error
`H_f/(4λ) (‖K_{ν₀} − K_∞‖²/λ + √(κ Q^{ν₀}_λ(f)))`. -/
theorem prop_ht_H1_c :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
        synthesisAdjoint Φ P (hiddenMarginal ρ) (kernelResolvent Φ' P ν' lam f)‖ ^ 2 ≤
      Hf / (4 * lam) * (‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ ^ 2 / lam +
        √(lam / β * Qlam Φ P ν₀ lam f)) :=
  LeanTends2Ridgelet.H1_amplitude Φ P f ν₀ hlam hβ Φ' ν' hH ρ hρ hmin

end H1

end DoubleLimit


/-! ## Section 11: the explicit geometry on the circle -/

/-! ### `ExplicitGeometry/Circle`, `ExplicitGeometry/CircleHermite` (`Setting/Circle`) -/
section Circle

open MeasureTheory ProbabilityTheory Real Complex Filter Topology
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section CircleZonal

/-- **`lem:hidden-law-rotation`**: the hidden law `ν₀ = 𝒩(0, σ_w² I₂) ⊗ 𝒩(0, σ_b²)` is invariant
under the rotations `(w, b) ↦ (c w, b)` of the weight, `c` a unit complex number. -/
theorem lem_hidden_law_rotation (σw σb : ℝ) (c : Circle) :
    (hiddenLaw σw σb).map (fun z : ℂ × ℝ => ((c : ℂ) * z.1, z.2)) = hiddenLaw σw σb :=
  LeanTends2Ridgelet.hiddenLaw_map_rotate σw σb c

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw σb : ℝ)

/-- **`thm:sphere` (i), the zonal form of the kernel**: `k_{ν₀}(x(θ), x(θ')) = κ(θ − θ')`. -/
theorem thm_sphere_i_zonal (θ θ' : AddCircle (2 * Real.pi)) :
    kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) θ θ' =
      zonalKernel σ hσ hσ1 σw σb (θ - θ') :=
  LeanTends2Ridgelet.kernelFun_eq_zonalKernel σ hσ hσ1 σw σb θ θ'

/-- **`thm:sphere` (i), the cosine modes are eigenfunctions**: `K_{ν₀} cos(ℓ·) = μ_ℓ cos(ℓ·)`. -/
theorem thm_sphere_i_cos (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (cosModeLp ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • cosModeLp ℓ :=
  LeanTends2Ridgelet.kernelOp_cosModeLp σ hσ hσ1 σw σb ℓ

/-- **`thm:sphere` (i), the sine modes are eigenfunctions**: `K_{ν₀} sin(ℓ·) = μ_ℓ sin(ℓ·)`. -/
theorem thm_sphere_i_sin (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (sinModeLp ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • sinModeLp ℓ :=
  LeanTends2Ridgelet.kernelOp_sinModeLp σ hσ hσ1 σw σb ℓ

/-- **`thm:sphere` (i), the real trigonometric system**: `K_{ν₀} e_ℓ = μ_ℓ e_ℓ`. -/
theorem thm_sphere_i_trig (ℓ : ℤ) :
    kernelOp (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ) =
      mercerEigenvalue σ hσ hσ1 σw σb ℓ • trigMode ℓ :=
  LeanTends2Ridgelet.kernelOp_trigMode σ hσ hσ1 σw σb ℓ

/-- **`thm:sphere-i-nonneg`**: `0 ≤ μ_ℓ`. -/
theorem thm_sphere_i_nonneg (ℓ : ℤ) : 0 ≤ mercerEigenvalue σ hσ hσ1 σw σb ℓ :=
  LeanTends2Ridgelet.mercerEigenvalue_nonneg σ hσ hσ1 σw σb ℓ

/-- **`thm:sphere-i-nonneg`**, upper bound: `μ_ℓ ≤ 1`. -/
theorem thm_sphere_i_le_one (ℓ : ℤ) : mercerEigenvalue σ hσ hσ1 σw σb ℓ ≤ 1 :=
  LeanTends2Ridgelet.mercerEigenvalue_le_one σ hσ hσ1 σw σb ℓ

/-- **`lem:hermite-kernel-circle`**: `k_{ν₀}(x(θ), x(θ')) = κ_s(ρ)` with
`ρ = (σ_w² ⟪x(θ), x(θ')⟫ + σ_b²)/s²`. -/
theorem lem_hermite_kernel_circle (hs : 0 < σw ^ 2 + σb ^ 2)
    (θ θ' : AddCircle (2 * Real.pi)) :
    kernelFun (circleFeature σ hσ hσ1) (hiddenLaw σw σb) θ θ' =
      dualActivation σ (totalScale σw σb)
        ((σw ^ 2 * ⟪circlePoint θ, circlePoint θ'⟫ + σb ^ 2) / (σw ^ 2 + σb ^ 2)) :=
  LeanTends2Ridgelet.kernelFun_circleFeature_eq_dualActivation σ hσ hσ1 σw σb hs θ θ'

/-- **`lem:hermite-kernel`** (on the circle): `κ(φ) = κ̃(cos φ)`, the Mehler expansion of the
zonal function. -/
theorem lem_hermite_kernel (hσw : 0 < σw) (φ : AddCircle (2 * Real.pi)) :
    zonalKernel σ hσ hσ1 σw σb φ = zonalSeries σ σw σb (cosMode 1 φ) :=
  LeanTends2Ridgelet.zonalKernel_eq_zonalSeries σ hσ hσ1 σw σb hσw φ

/-- **`thm:sphere` (ii)**: for `σ_b > 0` and an activation that is not a.e. a polynomial,
`μ_ℓ > 0` for every `ℓ`. -/
theorem thm_sphere_ii (hσw : 0 < σw) (hσb : 0 < σb)
    (hpoly : ¬ ∃ p : Polynomial ℝ, σ =ᵐ[volume] fun t => p.eval t) (ℓ : ℤ) :
    0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ :=
  LeanTends2Ridgelet.mercerEigenvalue_pos σ hσ hσ1 σw σb hσw hσb hpoly ℓ

/-- **`thm:sphere` (iii), representability**: when all `μ_ℓ > 0`,
`f ∈ ran S_{ν₀} ⟺ ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫² < ∞`. -/
theorem thm_sphere_iii (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ)
    (f : Lp ℝ 2 circleMeasure) :
    Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f ↔
      Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.representable_iff_summable_of_pos σ hσ hσ1 σw σb hpos f

/-- **`thm:sphere` (iii), the explicit canonical ridgelet transform**: under (R),
`u₀† = ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫ S* e_ℓ` in `L²(ν₀)`. -/
theorem thm_sphere_iii_udagger {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :
    HasSum (fun ℓ : ℤ => ((mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫) •
        synthesisAdjoint (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ))
      (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :=
  LeanTends2Ridgelet.hasSum_canonicalRidgelet σ hσ hσ1 σw σb hf

/-- **`thm:sphere` (iii), the norm**: under (R), `‖u₀†‖² = ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫²`. -/
theorem thm_sphere_iii_udagger_norm {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :
    ‖canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f‖ ^ 2 =
      ∑' ℓ : ℤ, (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.norm_sq_canonicalRidgelet σ hσ hσ1 σw σb hf

/-- **`thm:sphere` (iv), `a = 1/2`**: when all `μ_ℓ > 0`, the source condition (SC$_{1/2}$)
holds for some source norm if and only if `∑_ℓ μ_ℓ^{-2} ⟪f, e_ℓ⟫² < ∞`. -/
theorem thm_sphere_iv_half
    (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ) (f : Lp ℝ 2 circleMeasure) :
    (∃ G, SourceCondition (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f (1 / 2) G) ↔
      Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ ^ 2 * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.exists_sourceCondition_half_iff_summable σ hσ hσ1 σw σb hpos f

/-- **`thm:sphere` (iv), `a = 1`**: when all `μ_ℓ > 0`, the source condition (SC$_1$) holds for
some source norm if and only if `∑_ℓ μ_ℓ^{-3} ⟪f, e_ℓ⟫² < ∞`. -/
theorem thm_sphere_iv_one
    (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ) (f : Lp ℝ 2 circleMeasure) :
    (∃ G, SourceCondition (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f 1 G) ↔
      Summable fun ℓ : ℤ => (mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ ^ 3 * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.exists_sourceCondition_one_iff_summable σ hσ hσ1 σw σb hpos f

/-- **`thm:sphere-iv-pow`**: when all `μ_ℓ > 0`, the source condition (SC$_a$) of order `a > 0`
holds for some source norm if and only if `∑_ℓ μ_ℓ^{-2a-1} ⟪f, e_ℓ⟫² < ∞`. -/
theorem thm_sphere_iv_pow
    (hpos : ∀ ℓ, 0 < mercerEigenvalue σ hσ hσ1 σw σb ℓ) {a : ℝ} (ha : 0 < a)
    (f : Lp ℝ 2 circleMeasure) :
    (∃ G, SourceConditionPow (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f a G) ↔
      Summable fun ℓ : ℤ =>
        mercerEigenvalue σ hσ hσ1 σw σb ℓ ^ (-(2 * a) - 1) * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.exists_sourceConditionPow_iff_summable σ hσ hσ1 σw σb hpos ha f

/-- **`thm:sphere` (v)**: along a minimizer schedule (`λ_n → 0`, `κ_n → 0`) for a representable
target, the mean amplitudes converge in `L²(ν₀)` to the explicit `u₀†`, the coefficient measures
converge in total variation to `u₀† ν₀`, and `u₀† = ∑_ℓ μ_ℓ^{-1} ⟪f, e_ℓ⟫ S* e_ℓ`. -/
theorem thm_sphere_v (f : Lp ℝ 2 circleMeasure) {lam β : ℕ → ℝ}
    {ρ : ℕ → Measure (ℝ × (ℂ × ℝ))} [∀ n, IsProbabilityMeasure (ρ n)]
    (hs : MinimizerSchedule (circleFeature σ hσ hσ1) circleMeasure f (hiddenLaw σw σb) lam β ρ) :
    Tendsto (fun n => meanAmpLp (circleFeature σ hσ hσ1) circleMeasure f (lam n) (hiddenLaw σw σb)
        (ρ n)) atTop
      (𝓝 (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f)) ∧
    Tendsto (fun n => SignedMeasure.massNorm (coeffMeasure (ρ n) -
      (hiddenLaw σw σb).withDensityᵥ
        (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f :
          ℂ × ℝ → ℝ))) atTop (𝓝 0) ∧
    HasSum (fun ℓ : ℤ => ((mercerEigenvalue σ hσ hσ1 σw σb ℓ)⁻¹ * ⟪f, trigMode ℓ⟫) •
        synthesisAdjoint (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) (trigMode ℓ))
      (canonicalRidgelet (circleFeature σ hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :=
  LeanTends2Ridgelet.sphere_convergence σ hσ hσ1 σw σb f hs

end CircleZonal

section CircleTrig

/-- **`lem:trig-orthonormal`**: the real trigonometric system `e_0 = 1`, `e_ℓ = √2 cos(ℓθ)`
(`ℓ > 0`), `e_ℓ = √2 sin(ℓθ)` (`ℓ < 0`) is orthonormal in `L²(τ)`. -/
theorem lem_trig_orthonormal : Orthonormal ℝ trigMode :=
  LeanTends2Ridgelet.orthonormal_trigMode

end CircleTrig

section CircleSingularSystem

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (ν : Measure Z)
  [IsProbabilityMeasure ν]
variable {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 P)) {μ : ι → ℝ}
  (hK : ∀ i, kernelOp Φ P ν (e i) = μ i • e i)
include hK

/-- **`lem:singular-system`**: for a Hilbert basis `(e_i)` of eigenvectors of `K_ν`,
`K_ν e_i = μ_i e_i`, `f ∈ ran S_ν ⟺ ∑_i μ_i^{-1} ⟪f, e_i⟫² < ∞` and `⟪f, e_i⟫ = 0` whenever
`μ_i = 0`. -/
theorem lem_singular_system (f : Lp ℝ 2 P) :
    Representable Φ P ν f ↔
      (∀ i, μ i = 0 → ⟪f, e i⟫ = 0) ∧ Summable fun i => (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 :=
  LeanTends2Ridgelet.representable_iff_of_eigenbasis Φ P ν e hK f

/-- **`lem:singular-system`, the canonical ridgelet transform**: under (R),
`u₀† = ∑_i μ_i^{-1} ⟪f, e_i⟫ S_ν* e_i` in `L²(ν)`. -/
theorem lem_singular_system_udagger {f : Lp ℝ 2 P} (hf : Representable Φ P ν f) :
    HasSum (fun i => ((μ i)⁻¹ * ⟪f, e i⟫) • synthesisAdjoint Φ P ν (e i))
      (canonicalRidgelet Φ P ν f) :=
  LeanTends2Ridgelet.hasSum_canonicalRidgelet_of_eigenbasis Φ P ν e hK hf

/-- **`lem:singular-system`, the norm**: under (R), `‖u₀†‖² = ∑_i μ_i^{-1} ⟪f, e_i⟫²`. -/
theorem lem_singular_system_norm {f : Lp ℝ 2 P} (hf : Representable Φ P ν f) :
    ‖canonicalRidgelet Φ P ν f‖ ^ 2 = ∑' i, (μ i)⁻¹ * ⟪f, e i⟫ ^ 2 :=
  LeanTends2Ridgelet.norm_sq_canonicalRidgelet_of_eigenbasis Φ P ν e hK hf

end CircleSingularSystem

section CircleOdd

variable (σ : ℝ → ℝ) (hσ : Measurable σ) (hσ1 : ∀ t, |σ t| ≤ 1) (σw : ℝ)

/-- **`thm:sphere-ii-odd`**: for `σ_b = 0` and an odd activation, `μ_ℓ = 0` for even `ℓ`. -/
theorem thm_sphere_ii_odd (hodd : ∀ t, σ (-t) = -σ t) {ℓ : ℤ} (hℓ : Even ℓ) :
    mercerEigenvalue σ hσ hσ1 σw 0 ℓ = 0 :=
  LeanTends2Ridgelet.mercerEigenvalue_eq_zero_of_even σ hσ hσ1 σw hodd hℓ

end CircleOdd

section CircleErf

/-- **`lem:erf-hermite-coeff`**: the Hermite coefficients of `erf`, `a_{2j}(s) = 0` and
`a_{2j+1}(s) = (2/√π) (−1)^j (2j)! / (j! √((2j+1)!)) · s^{2j+1}/(1 + 2s²)^{j+1/2}`. -/
theorem lem_erf_hermite_coeff (s : ℝ) (j : ℕ) :
    hermiteCoeff erf s (2 * j) = 0 ∧
    hermiteCoeff erf s (2 * j + 1) =
      2 / √Real.pi * ((-1) ^ j * ((2 * j).factorial : ℝ) /
        ((j.factorial : ℝ) * √(((2 * j + 1).factorial : ℕ) : ℝ))) *
        (s ^ (2 * j + 1) / (1 + 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2)) :=
  LeanTends2Ridgelet.hermiteCoeff_erf s j

end CircleErf

section CircleDecay

variable (σw σb : ℝ)

/-- **`prop:eigen-decay-erf`** (reformulated): for `erf` and `σ_b > 0`, `μ_ℓ ≤ C e^{−η|ℓ|}` for
some `η > 0`. The library statement uses the proof terms `measurable_erf` and `abs_erf_le_one` of
the theorem module `ExplicitGeometry/CircleHermite`; here they are the hypotheses `hσ`, `hσ1`
(proof irrelevance makes the statements definitionally equal). -/
theorem prop_eigen_decay_erf (hσ : Measurable erf) (hσ1 : ∀ t, |erf t| ≤ 1)
    (hσw : 0 < σw) (hσb : 0 < σb) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ ℓ : ℤ,
      mercerEigenvalue erf hσ hσ1 σw σb ℓ ≤ C * Real.exp (-η * |(ℓ : ℝ)|) :=
  LeanTends2Ridgelet.mercerEigenvalue_erf_le σw σb hσw hσb

/-- **`prop:eigen-decay-erf-analytic`** (reformulated as `prop_eigen_decay_erf`): under (R) with
`erf`, `∑_ℓ e^{η|ℓ|} ⟪f, e_ℓ⟫² < ∞` for some `η > 0`. -/
theorem prop_eigen_decay_erf_analytic (hσ : Measurable erf) (hσ1 : ∀ t, |erf t| ≤ 1)
    (hσw : 0 < σw) (hσb : 0 < σb) {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature erf hσ hσ1) circleMeasure (hiddenLaw σw σb) f) :
    ∃ η > (0 : ℝ), Summable fun ℓ : ℤ => Real.exp (η * |(ℓ : ℝ)|) * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.summable_exp_of_representable_erf σw σb hσw hσb hf

/-- **`prop:eigen-decay-tanh`**: for `tanh` and `σ_b > 0`, `μ_ℓ ≤ C_p |ℓ|^{−p}` for every `p`. -/
theorem prop_eigen_decay_tanh (hσw : 0 < σw) (hσb : 0 < σb) (p : ℝ) :
    ∃ C : ℝ, ∀ ℓ : ℤ, ℓ ≠ 0 →
      mercerEigenvalue Real.tanh Real.continuous_tanh.measurable Real.abs_tanh_le_one σw σb ℓ ≤
        C * |(ℓ : ℝ)| ^ (-p) :=
  LeanTends2Ridgelet.mercerEigenvalue_tanh_le σw σb hσw hσb p

/-- **`prop:eigen-decay-tanh-smooth`**: under (R) with `tanh`, `∑_ℓ |ℓ|^p ⟪f, e_ℓ⟫² < ∞` for
every `p`. -/
theorem prop_eigen_decay_tanh_smooth (hσw : 0 < σw) (hσb : 0 < σb) (p : ℝ)
    {f : Lp ℝ 2 circleMeasure}
    (hf : Representable (circleFeature Real.tanh Real.continuous_tanh.measurable
      Real.abs_tanh_le_one) circleMeasure (hiddenLaw σw σb) f) :
    Summable fun ℓ : ℤ => |(ℓ : ℝ)| ^ p * ⟪f, trigMode ℓ⟫ ^ 2 :=
  LeanTends2Ridgelet.summable_rpow_of_representable_tanh σw σb hσw hσb p hf

end CircleDecay

end Circle

end LeanTends2Ridgelet.Challenge
