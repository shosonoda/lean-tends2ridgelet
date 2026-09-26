import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.SignedSynthesis
import LeanTends2Ridgelet.Setting.Operators
import LeanTends2Ridgelet.Setting.RegularizationLimit
import LeanTends2Ridgelet.Basic.Moment

/-!
# The zero-temperature problem: reduction to total-variation regularization

Section 6 (the zero-temperature limit) of the paper, `lem:amplitude-energy` and
`prop:tv-reduction`, together with the basic facts of the setting paragraph "Synthesis of a signed
measure" (eq. (realization-signed)):

* the synthesis of a density, `S(hν) = S_ν h` (`signedSynthesis_withDensityᵥ`), the bound
  `|Sγ(x)| ≤ ‖γ‖_ℳ` (`abs_signedSynthesis_le`), measurability of `Sγ`
  (`measurable_signedSynthesis`), the identity `F_ρ = S(Πρ)` for `∫ |a| dρ < ∞`
  (`realization_eq_signedSynthesis_coeffMeasure`), the bound `‖Πρ‖_ℳ ≤ ∫ |a| dρ`
  (`massNorm_coeffMeasure_le`) and `L(ρ) = L(Πρ)` (`populationRisk_eq_signedRisk`);
* `lem:amplitude-energy`: `inf {∫ a² dρ : ρ ∈ 𝒫₂, Πρ = γ} = ‖γ‖²_ℳ`, attained at the lift
  `ρ̄ = c⁻¹ (γ⁺ ⊗ δ_c + γ⁻ ⊗ δ_{−c})`, `c = ‖γ‖_ℳ` (`amplitudeMinimizer`), which is the paper's
  `ρ̄ = (|γ|/c) ⊗ δ_{c ϑ}` written through the Jordan decomposition instead of the polar density
  `ϑ = dγ/d|γ|`;
* `prop:tv-reduction`: the `β = 0` problem `inf_{ρ ∈ 𝒫₂} L(ρ) + (λ/2) ∫ a² dρ` equals
  `inf_γ L(γ) + (λ/2) ‖γ‖²_ℳ`, the correspondence of minimizers, and the convexity of the
  right-hand functional.

The lemmas on the integral against a signed measure (linearity in the measure, the integral of
a density and of a push-forward, the bound by the total mass, the norm properties of `‖·‖_ℳ`)
are in `ToMathlib/SignedMeasureIntegral`; the definitions (`P₂`, `polarLift`,
`amplitudeMinimizer`, `zeroTempEnergy`, `tvEnergy`) are in `Setting/RegularizationLimit`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LeanTends2Ridgelet

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Synthesis of a signed measure: basic facts (eq. (realization-signed)) -/

section Basics

variable (Φ : Feature X Z)

/-- The synthesis of a density is the synthesis of the function: `S(hν)(x) = ∫ h φ_z(x) dν`. -/
@[blueprint "lem:signed-synthesis-density"
  (statement := /-- If $\gamma=h\nu$ with $h\in L^1(\nu)$ then
    $(S\gamma)(x)=\int_Z h(z)\varphi_z(x)\,\nu(\dd z)=(S_\nu h)(x)$ for every $x$. -/)]
theorem signedSynthesis_withDensityᵥ (ν : Measure Z) {h : Z → ℝ} (hh : Integrable h ν) (x : X) :
    signedSynthesis Φ (ν.withDensityᵥ h) x = ∫ z, h z * Φ z x ∂ν := by
  unfold signedSynthesis
  rw [SignedMeasure.integral_withDensityᵥ hh (Φ.measurable_swap x).aestronglyMeasurable
    ((integrable_mul_feature Φ hh x).congr (ae_of_all _ fun z => mul_comm _ _))]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

/-- `S(hν) = S_ν h` as functions. -/
@[blueprint "lem:signed-synthesis-density-fun"
  (statement := /-- If $\gamma=h\nu$ with $h\in L^1(\nu)$ then $S\gamma=S_\nu h$. -/)]
theorem signedSynthesis_withDensityᵥ_eq_synthesisFun (ν : Measure Z) {h : Z → ℝ}
    (hh : Integrable h ν) : signedSynthesis Φ (ν.withDensityᵥ h) = synthesisFun Φ ν h :=
  funext fun x => signedSynthesis_withDensityᵥ Φ ν hh x

/-- The synthesis is bounded by the total mass: `|Sγ(x)| ≤ ‖γ‖_ℳ`. -/
@[blueprint "lem:signed-synthesis-bound"
  (statement := /-- For every finite signed measure $\gamma$ on $Z$ and every $x\in\calX$,
    $|(S\gamma)(x)|\le\|\gamma\|_\calM$, since $|\varphi_z(x)|\le1$. -/)]
theorem abs_signedSynthesis_le (γ : SignedMeasure Z) (x : X) :
    |signedSynthesis Φ γ x| ≤ γ.massNorm := by
  have := SignedMeasure.abs_integral_le_massNorm γ (g := fun z => Φ z x) (C := 1)
    fun z => Φ.abs_apply_le_one z x
  unfold signedSynthesis
  simpa using this

/-- The synthesis `Sγ` is a measurable function of `x` (Fubini). -/
@[blueprint "lem:signed-synthesis-measurable"
  (statement := /-- For every finite signed measure $\gamma$ on $Z$ the synthesis
    $S\gamma\colon\calX\to\R$ is measurable. -/)]
theorem measurable_signedSynthesis (γ : SignedMeasure Z) : Measurable (signedSynthesis Φ γ) := by
  have h : ∀ (μ : Measure Z) [IsFiniteMeasure μ], Measurable fun x => ∫ z, Φ z x ∂μ := by
    intro μ _
    have hf : StronglyMeasurable fun p : X × Z => Φ p.2 p.1 :=
      (Φ.measurable.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
    exact hf.integral_prod_right'.measurable
  exact (h _).sub (h _)

/-- The synthesis is linear in the signed measure: additivity. -/
@[blueprint "lem:signed-synthesis-add"
  (statement := /-- $S(\gamma_1+\gamma_2)=S\gamma_1+S\gamma_2$ pointwise. -/)]
theorem signedSynthesis_add (γ₁ γ₂ : SignedMeasure Z) (x : X) :
    signedSynthesis Φ (γ₁ + γ₂) x = signedSynthesis Φ γ₁ x + signedSynthesis Φ γ₂ x :=
  SignedMeasure.integral_add_measure γ₁ γ₂
    (Integrable.of_bound (Φ.measurable_swap x).aestronglyMeasurable 1
      (ae_of_all _ fun z => Φ.norm_apply_le_one z x))
    (Integrable.of_bound (Φ.measurable_swap x).aestronglyMeasurable 1
      (ae_of_all _ fun z => Φ.norm_apply_le_one z x))

/-- The synthesis is linear in the signed measure: homogeneity. -/
@[blueprint "lem:signed-synthesis-smul"
  (statement := /-- $S(c\gamma)=c\,S\gamma$ pointwise, for $c\in\R$. -/)]
theorem signedSynthesis_smul (c : ℝ) (γ : SignedMeasure Z) (x : X) :
    signedSynthesis Φ (c • γ) x = c * signedSynthesis Φ γ x :=
  SignedMeasure.integral_smul_measure γ c _

/-- **Eq. (realization-signed).** For `∫ |a| dρ < ∞`, the realization is the synthesis of the
coefficient measure: `F_ρ = S(Πρ)` (Fubini through the definition of `Πρ` as the image of the
vector measure `a ρ` under `(a, z) ↦ z`). -/
@[blueprint "lem:realization-signed"
  (statement := /-- If $\int|a|\dd\rho<\infty$ then
    $F_\rho(x)=\int_Z\varphi_z(x)\,\Pi\rho(\dd z)=(S\,\Pi\rho)(x)$ for every $x\in\calX$. -/)]
theorem realization_eq_signedSynthesis_coeffMeasure (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    realization Φ ρ = signedSynthesis Φ (coeffMeasure ρ) := by
  funext x
  unfold realization signedSynthesis coeffMeasure
  rw [SignedMeasure.integral_map _ measurable_snd (Φ.measurable_swap x)
      (Integrable.of_bound ((Φ.measurable_swap x).comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun θ => Φ.norm_apply_le_one _ _)),
    SignedMeasure.integral_withDensityᵥ (g := fun θ : ℝ × Z => Φ θ.2 x) hfst
      ((Φ.measurable_swap x).comp measurable_snd :
        Measurable fun θ : ℝ × Z => Φ θ.2 x).aestronglyMeasurable
      ((integrable_fst_mul_feature Φ ρ hfst x).congr (ae_of_all _ fun θ => mul_comm _ _))]
  exact integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)

/-- **Eq. (realization-signed), the mass bound.** `‖Πρ‖_ℳ ≤ ∫ |a| dρ`. -/
@[blueprint "lem:coefficient-measure-mass"
  (statement := /-- If $\int|a|\dd\rho<\infty$ then $\|\Pi\rho\|_\calM\le\int|a|\dd\rho$, so
    that $\sup_x|F_\rho(x)|\le\|\Pi\rho\|_\calM\le\int|a|\dd\rho$. -/)]
theorem massNorm_coeffMeasure_le (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    (coeffMeasure ρ).massNorm ≤ ∫ θ, |θ.1| ∂ρ := by
  haveI := isFiniteMeasure_withDensity_ofReal hfst.2
  haveI := isFiniteMeasure_withDensity_ofReal hfst.neg.2
  /-- Step 1: `Πρ = (snd)_*(a⁺ ρ) − (snd)_*(a⁻ ρ)`, so `‖Πρ‖_ℳ ≤ ∫ a⁺ dρ + ∫ a⁻ dρ`. -/
  have h : coeffMeasure ρ =
      ((ρ.withDensity fun θ : ℝ × Z => ENNReal.ofReal θ.1).map Prod.snd).toSignedMeasure -
        ((ρ.withDensity fun θ : ℝ × Z => ENNReal.ofReal (-θ.1)).map Prod.snd).toSignedMeasure := by
    rw [coeffMeasure, withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hfst,
      SignedMeasure.map_sub, Measure.toSignedMeasure_map _ measurable_snd,
      Measure.toSignedMeasure_map _ measurable_snd]
  refine (SignedMeasure.massNorm_le_of_eq_sub h).trans (le_of_eq ?_)
  have e : ∀ μ : Measure (ℝ × Z), (μ.map Prod.snd).real Set.univ = μ.real Set.univ := fun μ => by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ]
  rw [e, e, measureReal_def, measureReal_def, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  /-- Step 2: `∫ a⁺ dρ + ∫ a⁻ dρ = ∫ |a| dρ`. -/
  have h₁ : ∫ θ, max θ.1 0 ∂ρ = (∫⁻ θ, ENNReal.ofReal θ.1 ∂ρ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun θ : ℝ × Z => max θ.1 0)
      (ae_of_all _ fun θ => le_max_right _ _) hfst.pos_part.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun θ => ?_
    rcases le_total θ.1 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]
    · rw [max_eq_left h0]
  have h₂ : ∫ θ, max (-θ.1) 0 ∂ρ = (∫⁻ θ, ENNReal.ofReal (-θ.1) ∂ρ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun θ : ℝ × Z => max (-θ.1) 0)
      (ae_of_all _ fun θ => le_max_right _ _) hfst.neg_part.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun θ => ?_
    rcases le_total (-θ.1) 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]
    · rw [max_eq_left h0]
  rw [← h₁, ← h₂, ← integral_add hfst.pos_part hfst.neg_part]
  congr 1
  funext θ
  exact max_zero_add_max_neg_zero_eq_abs_self θ.1

/-- The population risk depends on `ρ` only through `Πρ`: `L(ρ) = L(Πρ)`. -/
@[blueprint "lem:population-risk-signed"
  (statement := /-- If $\int|a|\dd\rho<\infty$ then $L(\rho)=L(\Pi\rho)$, where
    $L(\gamma)=\tfrac12\|S\gamma-f\|^2_{L^2(P_X)}$. -/)]
theorem populationRisk_eq_signedRisk (P : Measure X) (f : X → ℝ) (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    populationRisk Φ P f ρ = signedRisk Φ P f (coeffMeasure ρ) := by
  unfold populationRisk signedRisk
  rw [realization_eq_signedSynthesis_coeffMeasure Φ ρ hfst]

/-- The population risk is nonnegative. -/
theorem populationRisk_nonneg (P : Measure X) (f : X → ℝ) (ρ : Measure (ℝ × Z)) :
    0 ≤ populationRisk Φ P f ρ :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)

end Basics

/-! ### The class `𝒫₂` and the minimal amplitude energy (`lem:amplitude-energy`) -/

/-- **`lem:amplitude-energy`, the lower bound.** For `ρ ∈ 𝒫₂`,
`‖Πρ‖²_ℳ ≤ (∫ |a| dρ)² ≤ ∫ a² dρ` (Cauchy–Schwarz). -/
@[blueprint "lem:amplitude-energy-lower"
  (statement := /-- Let $\rho\in\calP_2$ with $\Pi\rho=\gamma$. Then
    $\|\gamma\|_\calM\le\int|a|\dd\rho\le\bigl(\int a^2\dd\rho\bigr)^{1/2}$, i.e.
    $\|\gamma\|^2_\calM\le\int a^2\dd\rho$. -/)]
theorem massNorm_coeffMeasure_sq_le (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hsq : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ) :
    (coeffMeasure ρ).massNorm ^ 2 ≤ ∫ θ, θ.1 ^ 2 ∂ρ := by
  have hfst := integrable_fst_of_integrable_sq ρ hsq
  have h1 := massNorm_coeffMeasure_le ρ hfst
  have h2 := integral_abs_fst_le_sqrt ρ hsq
  have h0 : 0 ≤ ∫ θ, θ.1 ^ 2 ∂ρ := integral_nonneg fun θ => sq_nonneg _
  calc (coeffMeasure ρ).massNorm ^ 2 ≤ (√(∫ θ, θ.1 ^ 2 ∂ρ)) ^ 2 :=
        pow_le_pow_left₀ (SignedMeasure.massNorm_nonneg _) (h1.trans h2) 2
    _ = ∫ θ, θ.1 ^ 2 ∂ρ := Real.sq_sqrt h0

/-- The lower bound of `lem:amplitude-energy` in terms of `𝒫₂`: for `ρ ∈ 𝒫₂` with `Πρ = γ`,
`‖γ‖²_ℳ ≤ ∫ a² dρ`. -/
theorem massNorm_sq_le_of_mem_P₂ {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ P₂ Z) {γ : SignedMeasure Z}
    (hγ : coeffMeasure ρ = γ) : γ.massNorm ^ 2 ≤ ∫ θ, θ.1 ^ 2 ∂ρ := by
  obtain ⟨hprob, hsq⟩ := hρ
  rw [← hγ]
  exact massNorm_coeffMeasure_sq_le ρ hsq

section PolarLift

variable {γ : SignedMeasure Z}

/-- Measurability of `z ↦ (c, z)`. -/
theorem measurable_const_prodMk (c : ℝ) : Measurable fun z : Z => (c, z) :=
  measurable_const.prodMk measurable_id

/-- Integrability against the lift, from integrability of the two sections. -/
theorem integrable_polarLift (hγ : γ ≠ 0) {g : ℝ × Z → ℝ} (hg : Measurable g)
    (hp : Integrable (fun z => g (γ.massNorm, z)) γ.toJordanDecomposition.posPart)
    (hn : Integrable (fun z => g (-γ.massNorm, z)) γ.toJordanDecomposition.negPart) :
    Integrable g (polarLift γ) := by
  have hc := SignedMeasure.massNorm_pos_of_ne_zero hγ
  unfold polarLift
  refine Integrable.smul_measure (Integrable.add_measure ?_ ?_)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')
  · exact (integrable_map_measure hg.aestronglyMeasurable
      (measurable_const_prodMk _).aemeasurable).2 hp
  · exact (integrable_map_measure hg.aestronglyMeasurable
      (measurable_const_prodMk _).aemeasurable).2 hn

/-- Set integrals against the lift, over cylinders `ℝ × A`. -/
theorem setIntegral_polarLift (hγ : γ ≠ 0) {g : ℝ × Z → ℝ} (hg : Measurable g)
    (hp : Integrable (fun z => g (γ.massNorm, z)) γ.toJordanDecomposition.posPart)
    (hn : Integrable (fun z => g (-γ.massNorm, z)) γ.toJordanDecomposition.negPart)
    {A : Set Z} (hA : MeasurableSet A) :
    ∫ θ in Prod.snd ⁻¹' A, g θ ∂polarLift γ = γ.massNorm⁻¹ *
      (∫ z in A, g (γ.massNorm, z) ∂γ.toJordanDecomposition.posPart +
        ∫ z in A, g (-γ.massNorm, z) ∂γ.toJordanDecomposition.negPart) := by
  have hc := SignedMeasure.massNorm_pos_of_ne_zero hγ
  have hTp := measurable_const_prodMk (Z := Z) γ.massNorm
  have hTn := measurable_const_prodMk (Z := Z) (-γ.massNorm)
  have hip : Integrable g (γ.toJordanDecomposition.posPart.map fun z => (γ.massNorm, z)) :=
    (integrable_map_measure hg.aestronglyMeasurable hTp.aemeasurable).2 hp
  have hin : Integrable g (γ.toJordanDecomposition.negPart.map fun z => (-γ.massNorm, z)) :=
    (integrable_map_measure hg.aestronglyMeasurable hTn.aemeasurable).2 hn
  have ep : (fun z : Z => (γ.massNorm, z)) ⁻¹' (Prod.snd ⁻¹' A) = A := by ext z; simp
  have en : (fun z : Z => (-γ.massNorm, z)) ⁻¹' (Prod.snd ⁻¹' A) = A := by ext z; simp
  unfold polarLift
  rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_add,
    integral_add_measure hip.integrableOn hin.integrableOn,
    setIntegral_map (measurable_snd hA) hg.aestronglyMeasurable hTp.aemeasurable,
    setIntegral_map (measurable_snd hA) hg.aestronglyMeasurable hTn.aemeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le, smul_eq_mul, ep, en]

/-- Integrals against the lift. -/
theorem integral_polarLift (hγ : γ ≠ 0) {g : ℝ × Z → ℝ} (hg : Measurable g)
    (hp : Integrable (fun z => g (γ.massNorm, z)) γ.toJordanDecomposition.posPart)
    (hn : Integrable (fun z => g (-γ.massNorm, z)) γ.toJordanDecomposition.negPart) :
    ∫ θ, g θ ∂polarLift γ = γ.massNorm⁻¹ *
      (∫ z, g (γ.massNorm, z) ∂γ.toJordanDecomposition.posPart +
        ∫ z, g (-γ.massNorm, z) ∂γ.toJordanDecomposition.negPart) := by
  have := setIntegral_polarLift hγ hg hp hn MeasurableSet.univ
  simpa only [Set.preimage_univ, Measure.restrict_univ] using this

/-- The lift of a nonzero signed measure is a probability measure. -/
theorem polarLift_univ (hγ : γ ≠ 0) : polarLift γ Set.univ = 1 := by
  have hc := SignedMeasure.massNorm_pos_of_ne_zero hγ
  unfold polarLift
  rw [Measure.smul_apply, Measure.add_apply,
    Measure.map_apply (measurable_const_prodMk _) MeasurableSet.univ,
    Measure.map_apply (measurable_const_prodMk _) MeasurableSet.univ, Set.preimage_univ,
    Set.preimage_univ, ← Measure.add_apply, smul_eq_mul]
  change (ENNReal.ofReal γ.massNorm)⁻¹ * γ.totalVariation Set.univ = 1
  rw [SignedMeasure.totalVariation_univ_eq,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

/-- The lift of a nonzero signed measure is a probability measure. -/
theorem isProbabilityMeasure_polarLift (hγ : γ ≠ 0) : IsProbabilityMeasure (polarLift γ) :=
  ⟨polarLift_univ hγ⟩

/-- The coefficient measure of the lift is the signed measure itself: `Π ρ̄ = γ`. -/
theorem coeffMeasure_polarLift (hγ : γ ≠ 0) : coeffMeasure (polarLift γ) = γ := by
  have hc := SignedMeasure.massNorm_pos_of_ne_zero hγ
  have hfst : Integrable (fun θ : ℝ × Z => θ.1) (polarLift γ) :=
    integrable_polarLift hγ measurable_fst (integrable_const _) (integrable_const _)
  refine VectorMeasure.ext fun A hA => ?_
  rw [coeffMeasure, VectorMeasure.map_apply _ measurable_snd hA,
    withDensityᵥ_apply hfst (measurable_snd hA),
    setIntegral_polarLift hγ measurable_fst (integrable_const _) (integrable_const _) hA,
    γ.apply_eq_sub_real hA]
  simp only [setIntegral_const, smul_eq_mul]
  field_simp
  ring

/-- The second amplitude moment of the lift is `‖γ‖²_ℳ`. -/
theorem integral_fst_sq_polarLift (hγ : γ ≠ 0) :
    ∫ θ, θ.1 ^ 2 ∂polarLift γ = γ.massNorm ^ 2 := by
  have hc := SignedMeasure.massNorm_pos_of_ne_zero hγ
  rw [integral_polarLift hγ (measurable_fst.pow_const 2) (integrable_const (γ.massNorm ^ 2))
    (integrable_const ((-γ.massNorm) ^ 2))]
  simp only [integral_const, smul_eq_mul, neg_sq]
  rw [← add_mul, ← γ.massNorm_eq_add]
  field_simp

/-- `a² ∈ L¹(ρ̄)`. -/
theorem integrable_fst_sq_polarLift (hγ : γ ≠ 0) :
    Integrable (fun θ : ℝ × Z => θ.1 ^ 2) (polarLift γ) :=
  integrable_polarLift hγ (measurable_fst.pow_const 2) (integrable_const (γ.massNorm ^ 2))
    (integrable_const ((-γ.massNorm) ^ 2))

end PolarLift

section DiracProd

variable (ν : Measure Z) [IsProbabilityMeasure ν]

/-- The coefficient measure of `δ_0 ⊗ ν` is `0`. -/
theorem coeffMeasure_dirac_zero_prod : coeffMeasure ((Measure.dirac (0 : ℝ)).prod ν) = 0 := by
  rw [Measure.dirac_prod]
  have hfst : Integrable (fun θ : ℝ × Z => θ.1) (ν.map (Prod.mk (0 : ℝ))) :=
    (integrable_map_measure measurable_fst.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).2 (integrable_const _)
  refine VectorMeasure.ext fun A hA => ?_
  rw [coeffMeasure, VectorMeasure.map_apply _ measurable_snd hA,
    withDensityᵥ_apply hfst (measurable_snd hA),
    setIntegral_map (measurable_snd hA) measurable_fst.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable]
  simp

/-- The second amplitude moment of `δ_0 ⊗ ν` is `0`. -/
theorem integral_fst_sq_dirac_zero_prod :
    ∫ θ, θ.1 ^ 2 ∂((Measure.dirac (0 : ℝ)).prod ν) = 0 := by
  rw [Measure.dirac_prod, MeasureTheory.integral_map measurable_prodMk_left.aemeasurable
    (measurable_fst.pow_const 2).aestronglyMeasurable]
  simp

/-- `a² ∈ L¹(δ_0 ⊗ ν)`. -/
theorem integrable_fst_sq_dirac_zero_prod :
    Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ((Measure.dirac (0 : ℝ)).prod ν) := by
  rw [Measure.dirac_prod]
  exact (integrable_map_measure (measurable_fst.pow_const 2).aestronglyMeasurable
    measurable_prodMk_left.aemeasurable).2 (integrable_const ((0 : ℝ) ^ 2))

end DiracProd

section AmplitudeMinimizer

variable (ν : Measure Z) [IsProbabilityMeasure ν] (γ : SignedMeasure Z)

include ν

/-- `ρ̄ ∈ 𝒫₂`. -/
theorem amplitudeMinimizer_mem_P₂ : amplitudeMinimizer ν γ ∈ P₂ Z := by
  unfold amplitudeMinimizer
  split_ifs with h
  · exact ⟨inferInstance, integrable_fst_sq_dirac_zero_prod ν⟩
  · exact ⟨isProbabilityMeasure_polarLift h, integrable_fst_sq_polarLift h⟩

/-- `Π ρ̄ = γ`. -/
theorem coeffMeasure_amplitudeMinimizer : coeffMeasure (amplitudeMinimizer ν γ) = γ := by
  unfold amplitudeMinimizer
  split_ifs with h
  · rw [coeffMeasure_dirac_zero_prod, h]
  · exact coeffMeasure_polarLift h

/-- `∫ a² dρ̄ = ‖γ‖²_ℳ`. -/
theorem integral_fst_sq_amplitudeMinimizer :
    ∫ θ, θ.1 ^ 2 ∂amplitudeMinimizer ν γ = γ.massNorm ^ 2 := by
  unfold amplitudeMinimizer
  split_ifs with h
  · rw [integral_fst_sq_dirac_zero_prod, h, SignedMeasure.massNorm_zero]
    ring
  · exact integral_fst_sq_polarLift h

/-- **`lem:amplitude-energy`, attainment.** `ρ̄ ∈ 𝒫₂`, `Π ρ̄ = γ` and `∫ a² dρ̄ = ‖γ‖²_ℳ`. -/
@[blueprint "lem:amplitude-energy-attained"
  (statement := /-- The measure $\bar\rho$ of \eqref{eq:amplitude-minimizer} is a probability
    measure in $\calP_2$ with $\Pi\bar\rho=\gamma$ and $\int a^2\dd\bar\rho=\|\gamma\|^2_\calM$;
    for $\gamma=0$ the same holds for $\delta_0\otimes\nu$. -/)]
theorem amplitudeMinimizer_spec :
    amplitudeMinimizer ν γ ∈ P₂ Z ∧ coeffMeasure (amplitudeMinimizer ν γ) = γ ∧
      ∫ θ, θ.1 ^ 2 ∂amplitudeMinimizer ν γ = γ.massNorm ^ 2 :=
  ⟨amplitudeMinimizer_mem_P₂ ν γ, coeffMeasure_amplitudeMinimizer ν γ,
    integral_fst_sq_amplitudeMinimizer ν γ⟩

/-- **Lemma `lem:amplitude-energy`.** `‖γ‖²_ℳ` is the least value of `∫ a² dρ` over
`ρ ∈ 𝒫₂` with `Πρ = γ`: the infimum equals `‖γ‖²_ℳ` and is attained (at `ρ̄`). -/
@[blueprint "lem:amplitude-energy"
  (statement := /-- Let $\gamma$ be a finite signed measure on $Z$ (and $\nu\in\calP(Z)$
    arbitrary, used only when $\gamma=0$). Then
    $\inf\bigl\{\int a^2\dd\rho:\rho\in\calP_2,\ \Pi\rho=\gamma\bigr\}=\|\gamma\|^2_\calM$ and the
    infimum is attained, at $\bar\rho$ of \eqref{eq:amplitude-minimizer}. -/)]
theorem isLeast_amplitude_energy :
    IsLeast ((fun ρ : Measure (ℝ × Z) => ∫ θ, θ.1 ^ 2 ∂ρ) ''
      {ρ | ρ ∈ P₂ Z ∧ coeffMeasure ρ = γ}) (γ.massNorm ^ 2) := by
  refine ⟨⟨amplitudeMinimizer ν γ, ⟨amplitudeMinimizer_mem_P₂ ν γ,
    coeffMeasure_amplitudeMinimizer ν γ⟩, integral_fst_sq_amplitudeMinimizer ν γ⟩, ?_⟩
  rintro _ ⟨ρ, ⟨hρ, hγ⟩, rfl⟩
  exact massNorm_sq_le_of_mem_P₂ hρ hγ

/-- **Lemma `lem:amplitude-energy`, as an infimum.** -/
@[blueprint "lem:amplitude-energy-sInf"
  (statement := /-- $\inf\bigl\{\int a^2\dd\rho:\rho\in\calP_2,\ \Pi\rho=\gamma\bigr\}
    =\|\gamma\|^2_\calM$. -/)]
theorem sInf_amplitude_energy :
    sInf ((fun ρ : Measure (ℝ × Z) => ∫ θ, θ.1 ^ 2 ∂ρ) ''
      {ρ | ρ ∈ P₂ Z ∧ coeffMeasure ρ = γ}) = γ.massNorm ^ 2 :=
  (isLeast_amplitude_energy ν γ).csInf_eq

end AmplitudeMinimizer

/-! ### The `β = 0` problem and its reduction (`prop:tv-reduction`) -/

section TVReduction

variable (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) (lam : ℝ)

/-- `ℰ₀ ≥ 0` for `λ ≥ 0`. -/
theorem zeroTempEnergy_nonneg (hlam : 0 ≤ lam) (ρ : Measure (ℝ × Z)) :
    0 ≤ zeroTempEnergy Φ P f lam ρ :=
  add_nonneg (populationRisk_nonneg Φ P f ρ)
    (mul_nonneg (by positivity) (integral_nonneg fun θ => sq_nonneg _))

/-- `ℰ_TV ≥ 0` for `λ ≥ 0`. -/
theorem tvEnergy_nonneg (hlam : 0 ≤ lam) (γ : SignedMeasure Z) : 0 ≤ tvEnergy Φ P f lam γ :=
  add_nonneg (signedRisk_nonneg Φ P f γ) (mul_nonneg (by positivity) (sq_nonneg _))

/-- For `ρ ∈ 𝒫₂`, `ℰ_TV(Πρ) ≤ ℰ₀(ρ)` (the lower bound of `lem:amplitude-energy`). -/
@[blueprint "lem:tv-reduction-lower"
  (statement := /-- For $\rho\in\calP_2$ and $\lambda\ge0$,
    $L(\rho)+\frac\lambda2\int a^2\dd\rho\ge L(\Pi\rho)+\frac\lambda2\|\Pi\rho\|^2_\calM$. -/)]
theorem tvEnergy_coeffMeasure_le (hlam : 0 ≤ lam) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ P₂ Z) :
    tvEnergy Φ P f lam (coeffMeasure ρ) ≤ zeroTempEnergy Φ P f lam ρ := by
  obtain ⟨hprob, hsq⟩ := hρ
  unfold tvEnergy zeroTempEnergy
  rw [← populationRisk_eq_signedRisk Φ P f ρ (integrable_fst_of_integrable_sq ρ hsq)]
  have := massNorm_coeffMeasure_sq_le ρ hsq
  have h2 : 0 ≤ lam / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h2]

/-- `ℰ₀(ρ̄) = ℰ_TV(γ)` (attainment in `lem:amplitude-energy`). -/
@[blueprint "lem:tv-reduction-attained"
  (statement := /-- For every $\gamma\in\calM(Z)$ the measure $\bar\rho$ of
    \eqref{eq:amplitude-minimizer} satisfies
    $L(\bar\rho)+\frac\lambda2\int a^2\dd\bar\rho=L(\gamma)+\frac\lambda2\|\gamma\|^2_\calM$. -/)]
theorem zeroTempEnergy_amplitudeMinimizer (ν : Measure Z) [IsProbabilityMeasure ν]
    (γ : SignedMeasure Z) :
    zeroTempEnergy Φ P f lam (amplitudeMinimizer ν γ) = tvEnergy Φ P f lam γ := by
  obtain ⟨⟨hprob, hsq⟩, hcoeff, hsq'⟩ := amplitudeMinimizer_spec ν γ
  unfold zeroTempEnergy tvEnergy
  rw [populationRisk_eq_signedRisk Φ P f _ (integrable_fst_of_integrable_sq _ hsq), hcoeff, hsq']

/-- **Proposition `prop:tv-reduction`, the equality of infima.**
`inf_{ρ ∈ 𝒫₂} L(ρ) + (λ/2) ∫ a² dρ = inf_γ L(γ) + (λ/2) ‖γ‖²_ℳ`. -/
@[blueprint "prop:tv-reduction"
  (statement := /-- Let $\lambda\ge0$, $P$ a measure on $\calX$, $f\colon\calX\to\R$ and
    $\nu\in\calP(Z)$ (so that $\calP_2\ne\emptyset$). Then
    $\inf_{\rho\in\calP_2}\bigl\{L(\rho)+\frac\lambda2\int a^2\dd\rho\bigr\}
    =\inf_{\gamma\in\calM(Z)}\bigl\{L(\gamma)+\frac\lambda2\|\gamma\|^2_\calM\bigr\}$,
    both sides being infima of nonnegative sets. -/)]
theorem sInf_zeroTempEnergy_eq_iInf_tvEnergy (hlam : 0 ≤ lam) (ν : Measure Z)
    [IsProbabilityMeasure ν] :
    sInf (zeroTempEnergy Φ P f lam '' P₂ Z) = ⨅ γ : SignedMeasure Z, tvEnergy Φ P f lam γ := by
  have hbdd₁ : BddBelow (zeroTempEnergy Φ P f lam '' P₂ Z) :=
    ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact zeroTempEnergy_nonneg Φ P f lam hlam ρ⟩
  have hbdd₂ : BddBelow (Set.range (tvEnergy Φ P f lam)) :=
    ⟨0, by rintro _ ⟨γ, rfl⟩; exact tvEnergy_nonneg Φ P f lam hlam γ⟩
  have hne : (zeroTempEnergy Φ P f lam '' P₂ Z).Nonempty :=
    ⟨_, amplitudeMinimizer ν 0, amplitudeMinimizer_mem_P₂ ν 0, rfl⟩
  refine le_antisymm ?_ ?_
  · /-- `≤`: for every `γ`, `ρ̄ ∈ 𝒫₂` has `ℰ₀(ρ̄) = ℰ_TV(γ)`. -/
    refine le_ciInf fun γ => ?_
    rw [← zeroTempEnergy_amplitudeMinimizer Φ P f lam ν γ]
    exact csInf_le hbdd₁ ⟨_, amplitudeMinimizer_mem_P₂ ν γ, rfl⟩
  · /-- `≥`: for every `ρ ∈ 𝒫₂`, `ℰ_TV(Πρ) ≤ ℰ₀(ρ)`. -/
    refine le_csInf hne ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact (ciInf_le hbdd₂ (coeffMeasure ρ)).trans (tvEnergy_coeffMeasure_le Φ P f lam hlam hρ)

/-- **`prop:tv-reduction`, minimizers (i).** If `ρ ∈ 𝒫₂` minimizes `ℰ₀` on `𝒫₂` then `Πρ`
minimizes `ℰ_TV` on `ℳ(Z)`. -/
@[blueprint "prop:tv-reduction-minimizers"
  (statement := /-- If $\rho\in\calP_2$ minimizes $L(\rho)+\frac\lambda2\int a^2\dd\rho$ over
    $\calP_2$ then $\Pi\rho$ minimizes $L(\gamma)+\frac\lambda2\|\gamma\|^2_\calM$ over
    $\calM(Z)$. -/)]
theorem isMinOn_tvEnergy_coeffMeasure (hlam : 0 ≤ lam) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ P₂ Z)
    (hmin : IsMinOn (zeroTempEnergy Φ P f lam) (P₂ Z) ρ) :
    IsMinOn (tvEnergy Φ P f lam) Set.univ (coeffMeasure ρ) := by
  haveI : IsProbabilityMeasure ρ := hρ.1
  haveI : IsProbabilityMeasure (hiddenMarginal ρ) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  refine isMinOn_iff.2 fun γ _ => ?_
  calc tvEnergy Φ P f lam (coeffMeasure ρ) ≤ zeroTempEnergy Φ P f lam ρ :=
        tvEnergy_coeffMeasure_le Φ P f lam hlam hρ
    _ ≤ zeroTempEnergy Φ P f lam (amplitudeMinimizer (hiddenMarginal ρ) γ) :=
        isMinOn_iff.1 hmin _ (amplitudeMinimizer_mem_P₂ _ γ)
    _ = tvEnergy Φ P f lam γ := zeroTempEnergy_amplitudeMinimizer Φ P f lam _ γ

/-- **`prop:tv-reduction`, minimizers (ii).** If `γ` minimizes `ℰ_TV` on `ℳ(Z)` then `ρ̄`
minimizes `ℰ₀` on `𝒫₂`. -/
@[blueprint "prop:tv-reduction-minimizers-lift"
  (statement := /-- If $\gamma$ minimizes $L(\gamma)+\frac\lambda2\|\gamma\|^2_\calM$ over
    $\calM(Z)$ then $\bar\rho$ of \eqref{eq:amplitude-minimizer} lies in $\calP_2$ and minimizes
    $L(\rho)+\frac\lambda2\int a^2\dd\rho$ over $\calP_2$. -/)]
theorem isMinOn_zeroTempEnergy_amplitudeMinimizer (hlam : 0 ≤ lam) (ν : Measure Z)
    [IsProbabilityMeasure ν] {γ : SignedMeasure Z}
    (hmin : IsMinOn (tvEnergy Φ P f lam) Set.univ γ) :
    amplitudeMinimizer ν γ ∈ P₂ Z ∧
      IsMinOn (zeroTempEnergy Φ P f lam) (P₂ Z) (amplitudeMinimizer ν γ) := by
  refine ⟨amplitudeMinimizer_mem_P₂ ν γ, isMinOn_iff.2 fun ρ hρ => ?_⟩
  calc zeroTempEnergy Φ P f lam (amplitudeMinimizer ν γ) = tvEnergy Φ P f lam γ :=
        zeroTempEnergy_amplitudeMinimizer Φ P f lam ν γ
    _ ≤ tvEnergy Φ P f lam (coeffMeasure ρ) := isMinOn_iff.1 hmin _ (Set.mem_univ _)
    _ ≤ zeroTempEnergy Φ P f lam ρ := tvEnergy_coeffMeasure_le Φ P f lam hlam hρ

/-! #### Convexity of the total-variation regularized functional -/

/-- The risk `L(γ) = ½ ‖Sγ − f‖²` is convex on `ℳ(Z)`: `γ ↦ Sγ` is linear and `t ↦ ½ (t − f)²`
is convex. -/
@[blueprint "lem:signed-risk-convex"
  (statement := /-- For $f\in L^2(P_X)$ the functional $\gamma\mapsto L(\gamma)
    =\frac12\|S\gamma-f\|^2_{L^2(P_X)}$ is convex on $\calM(Z)$. -/)]
theorem convexOn_signedRisk [IsFiniteMeasure P] (hf : MemLp f 2 P) :
    ConvexOn ℝ Set.univ (signedRisk Φ P f) := by
  refine ⟨convex_univ, fun γ₁ _ γ₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  /-- Step 1: `(Sγ − f)² ∈ L¹(P)` for every `γ`, since `Sγ` is bounded and `f ∈ L²`. -/
  have hint : ∀ γ : SignedMeasure Z, Integrable (fun x => (signedSynthesis Φ γ x - f x) ^ 2) P :=
    fun γ => by
      have hs : MemLp (signedSynthesis Φ γ) 2 P :=
        MemLp.of_bound (measurable_signedSynthesis Φ γ).aestronglyMeasurable γ.massNorm
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_signedSynthesis_le Φ γ x)
      exact (memLp_two_iff_integrable_sq (hs.sub hf).aestronglyMeasurable).1 (hs.sub hf)
  /-- Step 2: the pointwise convexity inequality
  `(a s₁ + b s₂ − f)² ≤ a (s₁ − f)² + b (s₂ − f)²`, integrated. -/
  have key : ∫ x, (signedSynthesis Φ (a • γ₁ + b • γ₂) x - f x) ^ 2 ∂P ≤
      a * ∫ x, (signedSynthesis Φ γ₁ x - f x) ^ 2 ∂P +
        b * ∫ x, (signedSynthesis Φ γ₂ x - f x) ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint γ₁).const_mul a) ((hint γ₂).const_mul b)]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (((hint γ₁).const_mul a).add ((hint γ₂).const_mul b)) (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [signedSynthesis_add, signedSynthesis_smul, signedSynthesis_smul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (signedSynthesis Φ γ₁ x - signedSynthesis Φ γ₂ x))]
  unfold signedRisk
  calc 1 / 2 * ∫ x, (signedSynthesis Φ (a • γ₁ + b • γ₂) x - f x) ^ 2 ∂P
      ≤ 1 / 2 * (a * ∫ x, (signedSynthesis Φ γ₁ x - f x) ^ 2 ∂P +
          b * ∫ x, (signedSynthesis Φ γ₂ x - f x) ^ 2 ∂P) := by gcongr
    _ = _ := by ring

/-- `‖·‖²_ℳ` is convex on `ℳ(Z)`: `‖·‖_ℳ` is a norm (subadditive and homogeneous) and
`t ↦ t²` is convex and increasing on `[0, ∞)`. -/
@[blueprint "lem:mass-norm-sq-convex"
  (statement := /-- $\gamma\mapsto\|\gamma\|^2_\calM$ is convex on $\calM(Z)$, since
    $\|\cdot\|_\calM$ is a norm. -/)]
theorem convexOn_massNorm_sq :
    ConvexOn ℝ Set.univ (fun γ : SignedMeasure Z => γ.massNorm ^ 2) := by
  refine ⟨convex_univ, fun γ₁ _ γ₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : (a • γ₁ + b • γ₂).massNorm ≤ a * γ₁.massNorm + b * γ₂.massNorm := by
    refine (SignedMeasure.massNorm_add_le _ _).trans (le_of_eq ?_)
    rw [SignedMeasure.massNorm_smul, SignedMeasure.massNorm_smul, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have h2 : (a • γ₁ + b • γ₂).massNorm ^ 2 ≤ (a * γ₁.massNorm + b * γ₂.massNorm) ^ 2 :=
    pow_le_pow_left₀ (SignedMeasure.massNorm_nonneg _) h1 2
  refine h2.trans ?_
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (γ₁.massNorm - γ₂.massNorm))]

/-- **`prop:tv-reduction`, convexity.** `ℰ_TV = L + (λ/2) ‖·‖²_ℳ` is convex on `ℳ(Z)`. -/
@[blueprint "prop:tv-reduction-convex"
  (statement := /-- For $f\in L^2(P_X)$ and $\lambda\ge0$ the functional
    $\gamma\mapsto L(\gamma)+\frac\lambda2\|\gamma\|^2_\calM$ is convex on $\calM(Z)$. -/)]
theorem convexOn_tvEnergy [IsFiniteMeasure P] (hf : MemLp f 2 P) (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (tvEnergy Φ P f lam) := by
  have h2 : 0 ≤ lam / 2 := by positivity
  have h3 : ConvexOn ℝ Set.univ (fun γ : SignedMeasure Z => lam / 2 * γ.massNorm ^ 2) := by
    have := (convexOn_massNorm_sq (Z := Z)).smul h2
    simpa only [smul_eq_mul] using this
  exact (convexOn_signedRisk Φ P f hf).add h3

end TVReduction

end LeanTends2Ridgelet
