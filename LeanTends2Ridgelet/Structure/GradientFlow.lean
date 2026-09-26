import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature
import LeanTends2Ridgelet.Setting.Tanh
import LeanTends2Ridgelet.Setting.Measures
import LeanTends2Ridgelet.Setting.FiniteWidth
import LeanTends2Ridgelet.ToMathlib.Tanh

/-!
# Gradient of the finite-width objective and stationary points of the gradient flow

Section 3.2 of the paper (`lem:gradient`, `thm:m1prime`): for a feature map `Φ` that is
differentiable in the hidden parameter (assumption (A3); `tanhFeature` is an instance,
`differentiable_tanhFeature`) and a differentiable potential `V` (assumption (A6)),

* `J_N = finiteObjective Φ x y lam V` is differentiable and its Fréchet derivative in the
  direction `v` is (`fderiv_finiteObjective_apply'`, Lemma `lem:gradient`)
  `(1/M) ∑_ℓ [(S_N* r)(z_ℓ) + λ a_ℓ] v_ℓ^a + [a_ℓ ∇(S_N* r)(z_ℓ) + ∇V(z_ℓ)] v_ℓ^z`,
  with `r = residual Φ x y θ` the residual `F_θ(x_i) − y_i`;
* at a stationary point `θ°` the amplitudes are `a_ℓ° = −(S_N* r°)(z_ℓ°)/λ`
  (`stationary_amplitude`), the coefficient measure of `ρ_M°` is `−λ⁻¹ s° ν_M°`
  (`stationary_coeffMeasure`), each `z_ℓ°` is a critical point of `Ψ° = s°²/(2λ) − V`
  (`stationary_hidden`), and the residual solves the kernel ridge regression normal equation
  `(K° + λ) r° = −λ y` of the learned empirical kernel `K° = K_{N,ν_M°}`
  (`stationary_normal_equation`, `stationary_residual_eq`), with the off-sample predictor
  formula (`stationary_predictor`) and the training loss (`stationary_loss`);
* the gradient flow `θ̇ = −M ∇J_N(θ)` (`IsGradientFlow`, on a hidden-parameter space that is a
  Hilbert space) makes `J_N` nonincreasing (`IsGradientFlow.finiteObjective_antitoneOn`) and
  keeps `(λ/2M) ∑ a_ℓ² + (1/M) ∑ V(z_ℓ)` below `J_N(θ_0)` (`IsGradientFlow.energy_le`).  The
  convergence to a stationary point (Łojasiewicz) is stated in `gradientFlow_convergence`
  with `sorry`.

The definitions used here (`residual`, `gradientFlowField`, `IsGradientFlow`, the resolvent
`particleResolvent` of the empirical kernel operator of the empirical hidden law
`ν_M = (1/M) ∑ δ_{z_ℓ}`, with `empKernel_particle`) are in
`LeanTends2Ridgelet.Setting.FiniteWidth`, and the integration lemmas for the empirical particle
measure in `LeanTends2Ridgelet.Setting.Measures`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

/-! ## Differentiability of the tanh feature -/

/-- The tanh feature `z ↦ tanh(⟪w, x⟫ − b)` is differentiable in the hidden parameter
`z = (w, b)` (assumption (A3)). -/
@[blueprint "lem:tanh-feature-differentiable"
  (statement := /-- Under (A3), for every $x\in\R^m$ the map $z=(w,b)\mapsto\varphi_z(x)
    =\tanh(w^\top x-b)$ is differentiable on $Z=\R^m\times\R$. -/)]
theorem differentiable_tanhFeature (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ fun z : EuclideanSpace ℝ (Fin m) × ℝ => tanhFeature m z x₀ := by
  simp only [tanhFeature_apply]
  exact Real.differentiable_tanh.comp
    ((differentiable_fst.inner ℝ (differentiable_const x₀)).sub differentiable_snd)

/-! ## The gradient of the finite-width objective (Lemma `lem:gradient`) -/

section Gradient

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) (lam : ℝ) (V : Z → ℝ)

open ContinuousLinearMap in
/-- The Fréchet derivative of `θ ↦ F_θ(x₀)`, as an explicit continuous linear map. -/
theorem hasFDerivAt_finiteRealization (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀) (x₀ : X)
    (θ : Fin M → ℝ × Z) :
    HasFDerivAt (fun θ : Fin M → ℝ × Z => finiteRealization Φ θ x₀)
      ((1 / (M : ℝ)) • ∑ ℓ, ((θ ℓ).1 •
        (fderiv ℝ (fun z => Φ z x₀) (θ ℓ).2).comp ((snd ℝ ℝ Z).comp (proj ℓ)) +
        Φ (θ ℓ).2 x₀ • (fst ℝ ℝ Z).comp (proj ℓ))) θ := by
  have h : ∀ ℓ : Fin M, HasFDerivAt (fun θ : Fin M → ℝ × Z => (θ ℓ).1 * Φ (θ ℓ).2 x₀)
      ((θ ℓ).1 • (fderiv ℝ (fun z => Φ z x₀) (θ ℓ).2).comp ((snd ℝ ℝ Z).comp (proj ℓ)) +
        Φ (θ ℓ).2 x₀ • (fst ℝ ℝ Z).comp (proj ℓ)) θ := fun ℓ => by
    have h1 : HasFDerivAt (fun θ : Fin M → ℝ × Z => (θ ℓ).1) ((fst ℝ ℝ Z).comp (proj ℓ)) θ :=
      (hasFDerivAt_apply (𝕜 := ℝ) ℓ θ).fst
    have h2 : HasFDerivAt (fun θ : Fin M → ℝ × Z => Φ (θ ℓ).2 x₀)
        ((fderiv ℝ (fun z => Φ z x₀) (θ ℓ).2).comp ((snd ℝ ℝ Z).comp (proj ℓ))) θ :=
      HasFDerivAt.comp (g := fun z => Φ z x₀) θ ((hΦ x₀) (θ ℓ).2).hasFDerivAt
        (hasFDerivAt_apply (𝕜 := ℝ) ℓ θ).snd
    exact h1.mul h2
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun ℓ _ => h ℓ
  have hsum' : HasFDerivAt (fun θ : Fin M → ℝ × Z => ∑ ℓ, (θ ℓ).1 * Φ (θ ℓ).2 x₀) _ θ :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => by simp [Finset.sum_apply])
  exact hsum'.const_mul (1 / (M : ℝ))

/-- `θ ↦ F_θ(x₀)` is differentiable. -/
theorem differentiable_finiteRealization (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (x₀ : X) : Differentiable ℝ fun θ : Fin M → ℝ × Z => finiteRealization Φ θ x₀ :=
  fun θ => (hasFDerivAt_finiteRealization Φ hΦ x₀ θ).differentiableAt

/-- The derivative of `θ ↦ F_θ(x₀)` in the direction `v`:
`(1/M) ∑_ℓ [v_ℓ^a φ_{z_ℓ}(x₀) + a_ℓ ∂_z φ_z(x₀)|_{z_ℓ} v_ℓ^z]`. -/
theorem fderiv_finiteRealization_apply (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀) (x₀ : X)
    (θ v : Fin M → ℝ × Z) :
    fderiv ℝ (fun θ : Fin M → ℝ × Z => finiteRealization Φ θ x₀) θ v =
      (1 / M) * ∑ ℓ, ((v ℓ).1 * Φ (θ ℓ).2 x₀ +
        (θ ℓ).1 * fderiv ℝ (fun z => Φ z x₀) (θ ℓ).2 (v ℓ).2) := by
  rw [(hasFDerivAt_finiteRealization Φ hΦ x₀ θ).fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- The Fréchet derivative of the empirical analysis map `z ↦ (S_N* r)(z)`. -/
theorem hasFDerivAt_empAnalysis (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀) (r : Fin N → ℝ)
    (z : Z) :
    HasFDerivAt (empAnalysis Φ x r)
      ((1 / (N : ℝ)) • ∑ i, r i • fderiv ℝ (fun z => Φ z (x i)) z) z := by
  have h : ∀ i, HasFDerivAt (fun z => Φ z (x i) * r i) (r i • fderiv ℝ (fun z => Φ z (x i)) z) z :=
    fun i => (hΦ (x i) z).hasFDerivAt.mul_const (r i)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ => h i
  have hsum' : HasFDerivAt (fun z => ∑ i, Φ z (x i) * r i) _ z :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [Finset.sum_apply])
  exact hsum'.const_mul (1 / (N : ℝ))

/-- `z ↦ (S_N* r)(z)` is differentiable. -/
theorem differentiable_empAnalysis (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (r : Fin N → ℝ) : Differentiable ℝ (empAnalysis Φ x r) :=
  fun z => (hasFDerivAt_empAnalysis Φ x hΦ r z).differentiableAt

/-- `∂_z (S_N* r)(z) w = (1/N) ∑_i (∂_z φ_z(x_i) w) r_i`. -/
theorem fderiv_empAnalysis_apply (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀) (r : Fin N → ℝ)
    (z w : Z) :
    fderiv ℝ (empAnalysis Φ x r) z w = (1 / N) * ∑ i, fderiv ℝ (fun z => Φ z (x i)) z w * r i := by
  rw [(hasFDerivAt_empAnalysis Φ x hΦ r z).fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The finite-width objective `J_N` is differentiable (first half of Lemma `lem:gradient`). -/
@[blueprint "lem:gradient-differentiable"
  (statement := /-- Under (A3) and (A6), $J_N\in C^1(\Theta^M)$; in Lean: $J_N$ is
    (Fréchet) differentiable on $\Theta^M=(\R\times Z)^M$ whenever $z\mapsto\varphi_z(x)$ and
    $V$ are differentiable. -/)]
theorem differentiable_finiteObjective (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) :
    Differentiable ℝ (finiteObjective Φ x y lam V : (Fin M → ℝ × Z) → ℝ) := by
  unfold finiteObjective
  refine Differentiable.add (Differentiable.const_mul ?_ _) (Differentiable.const_mul ?_ _)
  · have h := Differentiable.sum (u := Finset.univ)
      (A := fun i (θ : Fin M → ℝ × Z) => (finiteRealization Φ θ (x i) - y i) ^ 2) fun i _ =>
      ((differentiable_finiteRealization Φ hΦ (x i)).sub_const (y i)).pow 2
    have e : (fun θ : Fin M → ℝ × Z => ∑ i, (finiteRealization Φ θ (x i) - y i) ^ 2) =
        ∑ i, fun θ : Fin M → ℝ × Z => (finiteRealization Φ θ (x i) - y i) ^ 2 := by
      funext θ; simp only [Finset.sum_apply]
    rw [e]; exact h
  · have hproj : ∀ ℓ : Fin M, Differentiable ℝ fun θ : Fin M → ℝ × Z => θ ℓ :=
      fun ℓ => differentiable_apply (𝕜 := ℝ) (F' := fun _ : Fin M => ℝ × Z) ℓ
    have h := Differentiable.sum (u := Finset.univ)
      (A := fun ℓ (θ : Fin M → ℝ × Z) => lam / 2 * (θ ℓ).1 ^ 2 + V (θ ℓ).2) fun ℓ _ =>
      ((((hproj ℓ).fst).pow 2).const_mul _).add (hV.comp (hproj ℓ).snd)
    have e : (fun θ : Fin M → ℝ × Z => ∑ ℓ, (lam / 2 * (θ ℓ).1 ^ 2 + V (θ ℓ).2)) =
        ∑ ℓ, fun θ : Fin M → ℝ × Z => lam / 2 * (θ ℓ).1 ^ 2 + V (θ ℓ).2 := by
      funext θ; simp only [Finset.sum_apply]
    rw [e]; exact h

/-- The derivative of `J_N` in the direction `v`, in terms of the derivative of the network:
`(1/N) ∑_i r_i ∂_θ F_θ(x_i) v + (1/M) ∑_ℓ [λ a_ℓ v_ℓ^a + ∇V(z_ℓ) v_ℓ^z]`. -/
theorem fderiv_finiteObjective_apply (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (θ v : Fin M → ℝ × Z) :
    fderiv ℝ (finiteObjective Φ x y lam V) θ v =
      (1 / N) * ∑ i, residual Φ x y θ i *
          fderiv ℝ (fun θ : Fin M → ℝ × Z => finiteRealization Φ θ (x i)) θ v +
        (1 / M) * ∑ ℓ, (lam * (θ ℓ).1 * (v ℓ).1 + fderiv ℝ V (θ ℓ).2 (v ℓ).2) := by
  have hL : ∀ i, HasFDerivAt (fun θ : Fin M → ℝ × Z => (finiteRealization Φ θ (x i) - y i) ^ 2)
      _ θ := fun i => ((hasFDerivAt_finiteRealization Φ hΦ (x i) θ).sub_const (y i)).pow 2
  have hR : ∀ ℓ : Fin M, HasFDerivAt
      (fun θ : Fin M → ℝ × Z => lam / 2 * (θ ℓ).1 ^ 2 + V (θ ℓ).2) _ θ := fun ℓ =>
    (((hasFDerivAt_apply (𝕜 := ℝ) ℓ θ).fst.pow 2).const_mul (lam / 2)).add
      (HasFDerivAt.comp (g := V) θ (hV (θ ℓ).2).hasFDerivAt (hasFDerivAt_apply (𝕜 := ℝ) ℓ θ).snd)
  have hL' : HasFDerivAt
      (fun θ : Fin M → ℝ × Z => ∑ i, (finiteRealization Φ θ (x i) - y i) ^ 2) _ θ :=
    (HasFDerivAt.sum (u := Finset.univ) fun i _ => hL i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ => by simp [Finset.sum_apply])
  have hR' : HasFDerivAt
      (fun θ : Fin M → ℝ × Z => ∑ ℓ, (lam / 2 * (θ ℓ).1 ^ 2 + V (θ ℓ).2)) _ θ :=
    (HasFDerivAt.sum (u := Finset.univ) fun ℓ _ => hR ℓ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ => by simp [Finset.sum_apply])
  have hJ : HasFDerivAt (finiteObjective Φ x y lam V) _ θ :=
    (hL'.const_mul (1 / (2 * (N : ℝ)))).add (hR'.const_mul (1 / (M : ℝ)))
  rw [hJ.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    smul_eq_mul, (hasFDerivAt_finiteRealization Φ hΦ _ θ).fderiv, residual_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring

/-- **Lemma `lem:gradient`** (gradient of `J_N`), in Fréchet form: for every direction
`v = (v_ℓ^a, v_ℓ^z)_ℓ`,
`∂J_N(θ) v = (1/M) ∑_ℓ ([(S_N* r)(z_ℓ) + λ a_ℓ] v_ℓ^a + [a_ℓ ∂(S_N* r)(z_ℓ) + ∂V(z_ℓ)] v_ℓ^z)`,
i.e. `∂_{a_ℓ} J_N = (1/M)[(S_N* r)(z_ℓ) + λ a_ℓ]` and
`∇_{z_ℓ} J_N = (1/M)[a_ℓ ∇(S_N* r)(z_ℓ) + ∇V(z_ℓ)]`. -/
@[blueprint "lem:gradient"
  (statement := /-- (Gradient of $J_N$.) Under (A3) and (A6), $J_N\in C^1(\Theta^M)$ and,
    with $r_i=F_\theta(x_i)-y_i$,
    $\partial_{a_\ell}J_N(\theta)=\frac1M\bigl[(S_N^*r)(z_\ell)+\lambda a_\ell\bigr]$,
    $\nabla_{z_\ell}J_N(\theta)=\frac1M\bigl[a_\ell\nabla_z(S_N^*r)(z_\ell)+\nabla V(z_\ell)\bigr]$.
    In Lean the two partial derivatives are packaged as the Fréchet derivative applied to a
    direction $v=(v^a_\ell,v^z_\ell)_\ell$:
    $\partial J_N(\theta)v=\frac1M\sum_\ell\bigl([(S_N^*r)(z_\ell)+\lambda a_\ell]v^a_\ell
    +[a_\ell\,\partial(S_N^*r)(z_\ell)+\partial V(z_\ell)]v^z_\ell\bigr)$. -/)]
theorem fderiv_finiteObjective_apply' (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (θ v : Fin M → ℝ × Z) :
    fderiv ℝ (finiteObjective Φ x y lam V) θ v =
      (1 / M) * ∑ ℓ, ((empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2 + lam * (θ ℓ).1) * (v ℓ).1 +
        ((θ ℓ).1 * fderiv ℝ (empAnalysis Φ x (residual Φ x y θ)) (θ ℓ).2 (v ℓ).2 +
          fderiv ℝ V (θ ℓ).2 (v ℓ).2)) := by
  rw [fderiv_finiteObjective_apply Φ x y lam V hΦ hV θ v]
  simp only [fderiv_finiteRealization_apply Φ hΦ, fderiv_empAnalysis_apply Φ x hΦ]
  rw [mul_sum_mul_sum_comm, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  set r := residual Φ x y θ
  have e1 : ∑ i, r i * ((v ℓ).1 * Φ (θ ℓ).2 (x i) +
      (θ ℓ).1 * fderiv ℝ (fun z => Φ z (x i)) (θ ℓ).2 (v ℓ).2) =
      (v ℓ).1 * ∑ i, Φ (θ ℓ).2 (x i) * r i +
        (θ ℓ).1 * ∑ i, fderiv ℝ (fun z => Φ z (x i)) (θ ℓ).2 (v ℓ).2 * r i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  unfold empAnalysis
  ring

end Gradient

/-! ## Stationary points (Theorem `thm:m1prime` (a), (a′), (b)) -/

section Stationary

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) {lam : ℝ} (V : Z → ℝ)

/-- The amplitude component of `∂J_N(θ) = 0`: `(S_N* r)(z_ℓ) + λ a_ℓ = 0`. -/
theorem stationary_amplitude_eq_zero (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) :
    empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2 + lam * (θ ℓ).1 = 0 := by
  have h := fderiv_finiteObjective_apply' Φ x y lam V hΦ hV θ (Pi.single ℓ ((1 : ℝ), (0 : Z)))
  rw [hθ, zero_apply, Finset.sum_eq_single ℓ
    (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (fun h => absurd (Finset.mem_univ ℓ) h)] at h
  simp only [Pi.single_eq_same, mul_one, mul_zero, map_zero, add_zero] at h
  have hM : (1 / (M : ℝ)) ≠ 0 := by
    have := Fin.pos ℓ
    positivity
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · exact absurd h0 hM
  · exact h0

/-- The hidden component of `∂J_N(θ) = 0`: `a_ℓ ∂(S_N* r)(z_ℓ) + ∂V(z_ℓ) = 0`. -/
theorem stationary_hidden_eq_zero (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) (w : Z) :
    (θ ℓ).1 * fderiv ℝ (empAnalysis Φ x (residual Φ x y θ)) (θ ℓ).2 w +
      fderiv ℝ V (θ ℓ).2 w = 0 := by
  have h := fderiv_finiteObjective_apply' Φ x y lam V hΦ hV θ (Pi.single ℓ ((0 : ℝ), w))
  rw [hθ, zero_apply, Finset.sum_eq_single ℓ
    (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (fun h => absurd (Finset.mem_univ ℓ) h)] at h
  simp only [Pi.single_eq_same, mul_zero, zero_add] at h
  have hM : (1 / (M : ℝ)) ≠ 0 := by
    have := Fin.pos ℓ
    positivity
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · exact absurd h0 hM
  · exact h0

/-- **Theorem `thm:m1prime` (a)** (amplitude identification): at a stationary point of `J_N`,
`a_ℓ° = −(S_N* r°)(z_ℓ°)/λ`. -/
@[blueprint "thm:m1prime-amplitude"
  (statement := /-- Let $\theta^\circ$ be a stationary point of $J_N$
    ($\nabla J_N(\theta^\circ)=0$),
    $r^\circ_i:=F_{\theta^\circ}(x_i)-y_i$ and $s^\circ:=S_N^*r^\circ$. Then
    $a_\ell^\circ=-s^\circ(z_\ell^\circ)/\lambda$ for $\ell=1,\dots,M$. -/)]
theorem stationary_amplitude (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) :
    (θ ℓ).1 = -(empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2) / lam := by
  have h := stationary_amplitude_eq_zero Φ x y V hΦ hV hθ ℓ
  rw [eq_div_iff hlam.ne']
  linarith

open Classical in
/-- **Theorem `thm:m1prime` (a)** (coefficient measure): at a stationary point,
`Πρ_M° = −λ⁻¹ s° ν_M°`, i.e. `Πρ_M°(A) = −λ⁻¹ (1/M) ∑_{z_ℓ° ∈ A} s°(z_ℓ°)` for measurable `A`. -/
@[blueprint "thm:m1prime-coefficient"
  (statement := /-- In the setting of \ref{thm:m1prime-amplitude}, with
    $\rho_M^\circ=\frac1M\sum_\ell\delta_{\theta_\ell^\circ}$ and
    $\nu_M^\circ=\frac1M\sum_\ell\delta_{z_\ell^\circ}$,
    $\Pi\rho_M^\circ=\frac1M\sum_\ell a_\ell^\circ\delta_{z_\ell^\circ}
    =-\lambda^{-1}s^\circ\,\nu_M^\circ$;
    in Lean: for every measurable $A\subset Z$,
    $\Pi\rho_M^\circ(A)=-\lambda^{-1}\frac1M\sum_{\ell:z_\ell^\circ\in A}
    s^\circ(z_\ell^\circ)$. -/)]
theorem stationary_coeffMeasure (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) {A : Set Z} (hA : MeasurableSet A) :
    coeffMeasure (particleMeasure θ) A =
      -(1 / lam) * ((1 / M) * ∑ ℓ,
        if (θ ℓ).2 ∈ A then empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2 else 0) := by
  rw [coeffMeasure_particleMeasure_apply θ hA, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [stationary_amplitude Φ x y V hΦ hV hlam hθ ℓ]
  split_ifs
  · field_simp
  · simp

/-- **Theorem `thm:m1prime` (a′)** (hidden-parameter identification): each `z_ℓ°` is a critical
point of `Ψ°(z) = s°(z)²/(2λ) − V(z)`. -/
@[blueprint "thm:m1prime-hidden"
  (statement := /-- In the setting of \ref{thm:m1prime-amplitude}, each $z_\ell^\circ$ is a
    critical point of $\Psi^\circ(z):=\frac{s^\circ(z)^2}{2\lambda}-V(z)$:
    $\nabla\Psi^\circ(z_\ell^\circ)=\frac{s^\circ(z_\ell^\circ)\nabla s^\circ(z_\ell^\circ)}\lambda
    -\nabla V(z_\ell^\circ)=0$. -/)]
theorem stationary_hidden (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) :
    fderiv ℝ (fun z => empAnalysis Φ x (residual Φ x y θ) z ^ 2 / (2 * lam) - V z) (θ ℓ).2
      = 0 := by
  set r := residual Φ x y θ with hr
  have hs := hasFDerivAt_empAnalysis Φ x hΦ r (θ ℓ).2
  have hΨ : HasFDerivAt (fun z => empAnalysis Φ x r z ^ 2 / (2 * lam) - V z) _ (θ ℓ).2 :=
    ((hs.pow 2).mul_const (2 * lam)⁻¹).sub (hV (θ ℓ).2).hasFDerivAt
  rw [hΨ.fderiv]
  ext w
  have h1 := stationary_hidden_eq_zero Φ x y V hΦ hV hθ ℓ w
  have h2 := stationary_amplitude Φ x y V hΦ hV hlam hθ ℓ
  rw [← hr] at h1 h2
  rw [← hs.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, zero_apply]
  have hE : fderiv ℝ V (θ ℓ).2 w =
      empAnalysis Φ x r (θ ℓ).2 / lam * fderiv ℝ (empAnalysis Φ x r) (θ ℓ).2 w := by
    rw [h2] at h1
    linear_combination h1
  rw [hE]
  field_simp
  ring

/-- The normal equation `(K° + λ) r° = −λ y` of kernel ridge regression at a stationary point,
`K° = K_{N,ν_M°}`. -/
@[blueprint "lem:m1prime-normal-equation"
  (statement := /-- In the setting of \ref{thm:m1prime-amplitude}, with
    $K^\circ:=K_{N,\nu_M^\circ}$, the residual satisfies $(K^\circ+\lambda)r^\circ=-\lambda y$. -/)]
theorem stationary_normal_equation (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) :
    empKernel Φ x (hiddenMarginal (particleMeasure θ)) (residual Φ x y θ) +
      lam • residual Φ x y θ = -(lam • y) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, empKernel_particle]
  have hF : finiteRealization Φ θ (x i) =
      -(1 / lam) * ((1 / M) * ∑ ℓ, Φ (θ ℓ).2 (x i) *
        empInner (fun j => Φ (θ ℓ).2 (x j)) (residual Φ x y θ)) := by
    unfold finiteRealization
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [stationary_amplitude Φ x y V hΦ hV hlam hθ ℓ, ← empAnalysis_eq_empInner]
    field_simp
  have hr : residual Φ x y θ i = finiteRealization Φ θ (x i) - y i := rfl
  rw [hr, hF]
  field_simp
  ring

/-- **Theorem `thm:m1prime` (b)** (kernel ridge regression): at a stationary point,
`r° = −λ (K° + λ)⁻¹ y`. -/
@[blueprint "thm:m1prime-krr"
  (statement := /-- In the setting of \ref{thm:m1prime-amplitude}, with
    $K^\circ:=K_{N,\nu_M^\circ}$, $r^\circ=-\lambda(K^\circ+\lambda)^{-1}y$. -/)]
theorem stationary_residual_eq (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) :
    residual Φ x y θ = -(lam • (particleResolvent Φ x hlam θ).symm y) := by
  apply empKernel_particle_add_smul_id_injective Φ x hlam θ
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_neg, map_smul,
    particleResolvent_symm_spec Φ x hlam θ y]
  rw [stationary_normal_equation Φ x y V hΦ hV hlam hθ]

/-- **Theorem `thm:m1prime` (b)**: the fitted values are `(F_{θ°}(x_i))_i = K°(K° + λ)⁻¹ y`. -/
@[blueprint "thm:m1prime-krr-realization"
  (statement := /-- In the setting of \ref{thm:m1prime-krr},
    $(F_{\theta^\circ}(x_i))_i=y+r^\circ=K^\circ(K^\circ+\lambda)^{-1}y$. -/)]
theorem stationary_realization_eq (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (i : Fin N) :
    finiteRealization Φ θ (x i) =
      empKernel Φ x (hiddenMarginal (particleMeasure θ)) ((particleResolvent Φ x hlam θ).symm y)
        i := by
  have h1 : finiteRealization Φ θ (x i) = y i + residual Φ x y θ i := by
    rw [residual_apply]; ring
  have h2 := congrFun (particleResolvent_symm_spec Φ x hlam θ y) i
  rw [h1, stationary_residual_eq Φ x y V hΦ hV hlam hθ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **Theorem `thm:m1prime` (b)**: the amplitudes are the values of the regularized empirical
ridgelet transform `S_N*(K° + λ)⁻¹ y` at the particle positions. -/
@[blueprint "thm:m1prime-krr-amplitude"
  (statement := /-- In the setting of \ref{thm:m1prime-krr},
    $a_\ell^\circ=\bigl[S_N^*(K^\circ+\lambda)^{-1}y\bigr](z_\ell^\circ)$, the value at
    $z_\ell^\circ$ of $R^{(N)}_{\lambda,\nu_M^\circ}y:=S_N^*(K^\circ+\lambda)^{-1}y$. -/)]
theorem stationary_amplitude_eq_empAnalysis (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (ℓ : Fin M) :
    (θ ℓ).1 = empAnalysis Φ x ((particleResolvent Φ x hlam θ).symm y) (θ ℓ).2 := by
  rw [stationary_amplitude Φ x y V hΦ hV hlam hθ ℓ, stationary_residual_eq Φ x y V hΦ hV hlam hθ,
    empAnalysis_neg, empAnalysis_smul]
  field_simp

/-- **Theorem `thm:m1prime` (b)** (off-sample predictor): `F_{θ°}(x) = (1/N) ∑_i k°(x, x_i) α_i°`
with `α° = (K° + λ)⁻¹ y` and `k°(x, x') = (1/M) ∑_ℓ φ_{z_ℓ°}(x) φ_{z_ℓ°}(x')`. -/
@[blueprint "thm:m1prime-predictor"
  (statement := /-- In the setting of \ref{thm:m1prime-krr}, for every $x\in\calX$,
    $F_{\theta^\circ}(x)=\frac1N\sum_{i=1}^Nk_{\nu_M^\circ}(x,x_i)\,\alpha_i^\circ$ with
    $\alpha^\circ:=(K^\circ+\lambda)^{-1}y$ and
    $k_{\nu_M^\circ}(x,x'):=\frac1M\sum_\ell\varphi_{z_\ell^\circ}(x)
    \varphi_{z_\ell^\circ}(x')$. -/)]
theorem stationary_predictor (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) (x' : X) :
    finiteRealization Φ θ x' =
      (1 / N) * ∑ i, ((1 / M) * ∑ ℓ, Φ (θ ℓ).2 x' * Φ (θ ℓ).2 (x i)) *
        (particleResolvent Φ x hlam θ).symm y i := by
  unfold finiteRealization
  simp only [stationary_amplitude_eq_empAnalysis Φ x y V hΦ hV hlam hθ]
  unfold empAnalysis
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ℓ _ => by ring

/-- **Theorem `thm:m1prime` (b)** (training loss): `L_N(θ°) = (λ²/2) ‖(K° + λ)⁻¹ y‖_N²`. -/
@[blueprint "thm:m1prime-loss"
  (statement := /-- In the setting of \ref{thm:m1prime-krr},
    $L_N(\theta^\circ)=\frac{\lambda^2}2\bigl\|(K^\circ+\lambda)^{-1}y\bigr\|_N^2$. -/)]
theorem stationary_loss (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) (hlam : 0 < lam) {θ : Fin M → ℝ × Z}
    (hθ : fderiv ℝ (finiteObjective Φ x y lam V) θ = 0) :
    (1 / (2 * N)) * ∑ i, (finiteRealization Φ θ (x i) - y i) ^ 2 =
      lam ^ 2 / 2 * empNorm ((particleResolvent Φ x hlam θ).symm y) ^ 2 := by
  rw [empNorm_sq]
  have h : ∀ i, finiteRealization Φ θ (x i) - y i =
      -(lam * (particleResolvent Φ x hlam θ).symm y i) := fun i => by
    have := congrFun (stationary_residual_eq Φ x y V hΦ hV hlam hθ) i
    simpa [residual_apply] using this
  simp only [h]
  unfold empInner
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact Fin.elim0 (hN ▸ i)
  · field_simp

end Stationary

/-! ## The gradient flow (Theorem `thm:m1prime` (c))

For the flow `θ̇ = −M ∇J_N(θ)` the hidden-parameter space `Z` is taken to be a real Hilbert
space (in the paper `Z = ℝ^m × ℝ`), so that the gradient `∇_z` of `S_N* r` and of `V` is
Mathlib's `gradient` (the Riesz representative of `fderiv`). -/

section GradientFlowODE

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) (lam : ℝ) (V : Z → ℝ)

/-- The amplitude equation `ȧ_ℓ = −[(S_N* r_t)(z_ℓ) + λ a_ℓ]` of a gradient-flow solution. -/
theorem IsGradientFlow.amplitude {θ : ℝ → Fin M → ℝ × Z} (hθ : IsGradientFlow Φ x y lam V θ)
    {t : ℝ} (ht : 0 ≤ t) (ℓ : Fin M) :
    HasDerivWithinAt (fun t => (θ t ℓ).1)
      (-(empAnalysis Φ x (residual Φ x y (θ t)) (θ t ℓ).2 + lam * (θ t ℓ).1)) (Set.Ici 0) t :=
  (hasDerivWithinAt_pi.mp (hθ t ht) ℓ).fst

/-- The hidden-parameter equation `ż_ℓ = −[a_ℓ ∇_z(S_N* r_t)(z_ℓ) + ∇V(z_ℓ)]` of a gradient-flow
solution. -/
theorem IsGradientFlow.hidden {θ : ℝ → Fin M → ℝ × Z} (hθ : IsGradientFlow Φ x y lam V θ)
    {t : ℝ} (ht : 0 ≤ t) (ℓ : Fin M) :
    HasDerivWithinAt (fun t => (θ t ℓ).2)
      (-((θ t ℓ).1 • gradient (empAnalysis Φ x (residual Φ x y (θ t))) (θ t ℓ).2 +
        gradient V (θ t ℓ).2)) (Set.Ici 0) t :=
  (hasDerivWithinAt_pi.mp (hθ t ht) ℓ).snd

/-- Along the flow direction, `∂J_N(θ)(−M ∇J_N(θ)) = −M ‖∇J_N(θ)‖² ≤ 0`, explicitly
`−(1/M) ∑_ℓ ([(S_N* r)(z_ℓ) + λ a_ℓ]² + ‖a_ℓ ∇(S_N* r)(z_ℓ) + ∇V(z_ℓ)‖²)`. -/
theorem fderiv_finiteObjective_gradientFlowField
    (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀) (hV : Differentiable ℝ V)
    (θ : Fin M → ℝ × Z) :
    fderiv ℝ (finiteObjective Φ x y lam V) θ (gradientFlowField Φ x y lam V θ) =
      -((1 / M) * ∑ ℓ, ((empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2 + lam * (θ ℓ).1) ^ 2 +
        ‖(θ ℓ).1 • gradient (empAnalysis Φ x (residual Φ x y θ)) (θ ℓ).2 +
          gradient V (θ ℓ).2‖ ^ 2)) := by
  rw [fderiv_finiteObjective_apply' Φ x y lam V hΦ hV, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [gradientFlowField, ← inner_gradient_left, inner_neg_right]
  set s := empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2
  set G := (θ ℓ).1 • gradient (empAnalysis Φ x (residual Φ x y θ)) (θ ℓ).2 +
    gradient V (θ ℓ).2
  have hG : ‖G‖ ^ 2 = (θ ℓ).1 * inner ℝ (gradient (empAnalysis Φ x (residual Φ x y θ)) (θ ℓ).2) G
      + inner ℝ (gradient V (θ ℓ).2) G := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, real_inner_smul_left]
  rw [hG]
  ring

/-- Along a gradient-flow solution, `J_N(θ_t)` is nonincreasing. -/
@[blueprint "thm:m1prime-monotone"
  (statement := /-- Along a solution of the gradient flow \eqref{eq:gradient-flow},
    $t\mapsto J_N(\theta_t)$ is nonincreasing on $[0,\infty)$, since
    $\frac{\dd}{\dd t}J_N(\theta_t)=-M\|\nabla J_N(\theta_t)\|^2\le0$. -/)]
theorem IsGradientFlow.finiteObjective_antitoneOn
    (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀) (hV : Differentiable ℝ V)
    {θ : ℝ → Fin M → ℝ × Z} (hθ : IsGradientFlow Φ x y lam V θ) :
    AntitoneOn (fun t => finiteObjective Φ x y lam V (θ t)) (Set.Ici 0) := by
  have hJ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t => finiteObjective Φ x y lam V (θ t))
      (fderiv ℝ (finiteObjective Φ x y lam V) (θ t) (gradientFlowField Φ x y lam V (θ t)))
      (Set.Ici 0) t := fun t ht =>
    (differentiable_finiteObjective Φ x y lam V hΦ hV (θ t)).hasFDerivAt.comp_hasDerivWithinAt t
      (hθ t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun t =>
      fderiv ℝ (finiteObjective Φ x y lam V) (θ t) (gradientFlowField Φ x y lam V (θ t)))
    (fun t ht => (hJ t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht ⊢
    exact ((hJ t (Set.Ioi_subset_Ici_self ht)).hasDerivAt (Ici_mem_nhds ht)).hasDerivWithinAt
  · rw [fderiv_finiteObjective_gradientFlowField Φ x y lam V hΦ hV, neg_nonpos]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => by positivity)

/-- **Theorem `thm:m1prime` (c)** (boundedness): along a gradient-flow solution,
`(λ/2M) ∑_ℓ a_ℓ(t)² + (1/M) ∑_ℓ V(z_ℓ(t)) ≤ J_N(θ_0)` for all `t ≥ 0`. -/
@[blueprint "thm:m1prime-bounded"
  (statement := /-- Along a solution of the gradient flow \eqref{eq:gradient-flow}, for all
    $t\ge0$,
    $\frac\lambda{2M}\sum_\ell a_\ell(t)^2+\frac1M\sum_\ell V(z_\ell(t))\le J_N(\theta_0)$.
    (With $V\ge0$ and (A6) this bounds the trajectory in a compact set.) -/)]
theorem IsGradientFlow.energy_le (hΦ : ∀ x₀, Differentiable ℝ fun z => Φ z x₀)
    (hV : Differentiable ℝ V) {θ : ℝ → Fin M → ℝ × Z} (hθ : IsGradientFlow Φ x y lam V θ)
    {t : ℝ} (ht : 0 ≤ t) :
    lam / (2 * M) * ∑ ℓ, (θ t ℓ).1 ^ 2 + (1 / M) * ∑ ℓ, V (θ t ℓ).2 ≤
      finiteObjective Φ x y lam V (θ 0) := by
  have h1 := hθ.finiteObjective_antitoneOn Φ x y lam V hΦ hV Set.self_mem_Ici ht ht
  refine le_trans ?_ h1
  unfold finiteObjective
  have h2 : 0 ≤ (1 / (2 * (N : ℝ))) * ∑ i, (finiteRealization Φ (θ t) (x i) - y i) ^ 2 := by
    positivity
  have e : lam / (2 * M) * ∑ ℓ, (θ t ℓ).1 ^ 2 + (1 / M) * ∑ ℓ, V (θ t ℓ).2 =
      (1 / M) * ∑ ℓ, (lam / 2 * (θ t ℓ).1 ^ 2 + V (θ t ℓ).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  linarith

/-- **Theorem `thm:m1prime` (c)** (convergence of the gradient flow): under (A3), (A6), (A7),
for every initial value the gradient flow has a unique global solution, which is bounded, has
finite length and converges to a stationary point of `J_N`. -/
@[blueprint "thm:m1prime-convergence"
  (statement := /-- Assume (A3), (A6) and (A7): $z\mapsto\varphi_z(x)$ and $V$ are real
    analytic, $V\ge0$ is coercive and $Z$ is finite dimensional. For every
    $\theta_0\in\Theta^M$ the gradient flow \eqref{eq:gradient-flow} has a unique solution
    on $[0,\infty)$, which is bounded, has finite length and converges to a stationary point
    $\theta^\circ$: $\int_0^\infty\|\dot\theta_t\|\dd t<\infty$,
    $\lim_{t\to\infty}\theta_t=\theta^\circ$, $\nabla J_N(\theta^\circ)=0$. -/)]
theorem gradientFlow_convergence [FiniteDimensional ℝ Z]
    (hΦ : ∀ x₀, AnalyticOnNhd ℝ (fun z => Φ z x₀) Set.univ)
    (hV : AnalyticOnNhd ℝ V Set.univ) (hV0 : ∀ z, 0 ≤ V z)
    (hVcoer : Filter.Tendsto V (Filter.cocompact Z) Filter.atTop) (hlam : 0 < lam)
    (θ₀ : Fin M → ℝ × Z) :
    ∃ θ : ℝ → Fin M → ℝ × Z, θ 0 = θ₀ ∧ IsGradientFlow Φ x y lam V θ ∧
      (∀ θ' : ℝ → Fin M → ℝ × Z, θ' 0 = θ₀ → IsGradientFlow Φ x y lam V θ' →
        ∀ t, 0 ≤ t → θ' t = θ t) ∧
      (∃ C : ℝ, ∀ t, 0 ≤ t → ‖θ t‖ ≤ C) ∧
      IntegrableOn (fun t => ‖gradientFlowField Φ x y lam V (θ t)‖) (Set.Ici 0) ∧
      ∃ θlim : Fin M → ℝ × Z, Filter.Tendsto θ Filter.atTop (nhds θlim) ∧
        fderiv ℝ (finiteObjective Φ x y lam V) θlim = 0 := by
  -- TODO(thm:m1prime-convergence): Łojasiewicz inequality for real-analytic J_N not in
  -- Mathlib (nor the Picard–Lindelöf global existence argument of the paper).
  sorry

end GradientFlowODE

end LeanTends2Ridgelet
