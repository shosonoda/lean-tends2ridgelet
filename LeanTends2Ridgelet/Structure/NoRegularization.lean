import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature
import LeanTends2Ridgelet.Setting.FiniteWidth
import LeanTends2Ridgelet.Setting.FixedFeature
import LeanTends2Ridgelet.Structure.GradientFlow
import LeanTends2Ridgelet.ToMathlib.LinearODE

/-!
# Without amplitude regularization the null-space component survives

Section 3.3 of the paper (`prop:no-regularization`, `cor:necessity-amplitude`): the hidden
parameters `z_1, …, z_M` are frozen, the amplitudes `γ ∈ ℝ^M` follow the fixed-feature
gradient flow with weight decay `λ ≥ 0`,

  `γ̇_t = −S_N*(S_N γ_t − y) − λ γ_t`,

where `S_N = fixedFeatureSynthesis Φ x z : (ℝ^M, ⟪·,·⟫_M) → (ℝ^N, ⟪·,·⟫_N)` and `S_N*` is its
adjoint for the weighted inner products `⟪γ, γ'⟫_M = (1/M) ∑ γ_ℓ γ'_ℓ` and
`⟪u, v⟫_N = (1/N) ∑ u_i v_i` (`fixedFeatureAdjoint`, `empInner_fixedFeatureSynthesis`).

Since `⟪·,·⟫_M` is a constant multiple of the Euclidean inner product, the orthogonal
projections onto `ker S_N` and `(ker S_N)^⊥` are the Euclidean ones.  We therefore transport
`S_N`, `S_N*` and `B = S_N* S_N` to the Euclidean spaces `EuclideanSpace ℝ (Fin M)`,
`EuclideanSpace ℝ (Fin N)` (`synthE`, `adjE`, `gramE`) and use Mathlib's
`Submodule.starProjection`; the Moore–Penrose solution `S_N† y` is the unique
`u ∈ (ker S_N)^⊥` with `B u = S_N* y` (`pseudoInverse`).

* `λ = 0`: `P_{ker S_N} γ_t = P_{ker S_N} γ_0` is conserved (`flow_ker_projection_const`),
  `γ_t = S_N† y + P_{ker S_N} γ_0 + e^{−tB}(P_{(ker S_N)^⊥} γ_0 − S_N† y)`
  (`flow_closed_form_zero`), `γ_t → γ_∞ = S_N† y + P_{ker S_N} γ_0` exponentially at the rate
  of the spectral gap of `B` on `(ker S_N)^⊥` (`flow_rate_zero`, `exists_spectral_gap`),
  `S_N γ_∞ = P_{ran S_N} y` and `‖γ_∞ − S_N† y‖ = ‖P_{ker S_N} γ_0‖`
  (`flow_endpoint_synth`, `flow_endpoint_dist`, `flow_endpoint_eq_iff`);
* `λ > 0`: `γ_λ = (B + λ)⁻¹ S_N* y ∈ (ker S_N)^⊥` (`ridgeSolution`),
  `γ_t = γ_λ + e^{−t(B+λ)}(γ_0 − γ_λ)` (`flow_closed_form`),
  `P_{ker S_N} γ_t = e^{−λt} P_{ker S_N} γ_0` (`flow_ker_projection_decay`),
  `‖γ_t − γ_λ‖ ≤ e^{−λt} ‖γ_0 − γ_λ‖` (`flow_rate`), and `‖γ_λ − S_N† y‖ ≤ C λ`
  (`ridgeSolution_sub_pseudoInverse_le`);
* overparameterization: `dim ker S_N ≥ M − N` (`finrank_ker_synthE_ge`), and for an
  initialization with uncorrelated centered coordinates of variance `τ²`,
  `𝔼‖P_{ker S_N} γ_0‖_M² = τ² dim(ker S_N)/M` and
  `𝔼⟪q, P_{ker S_N} γ_0⟫_M² = (τ²/M) ‖P_{ker S_N} q‖_M²` (`integral_norm_sq_ker_projection`,
  `integral_inner_ker_projection_sq`).

The flow is taken on all of `ℝ` (`IsFixedFeatureFlow`): it is a linear ODE with constant
coefficients, so a solution on `[0, ∞)` extends uniquely to `ℝ`, and all conclusions of the
paper concern `t ≥ 0`.  The general linear ODE lemmas (uniqueness, closed form by the
operator exponential, exponential decay under coercivity) are in
`LeanTends2Ridgelet.ToMathlib.LinearODE`.

The definitions (`particleInner`, `fixedFeatureAdjoint`, `synthE`, `adjE`, `gramE`,
`pseudoInverse`, `IsFixedFeatureFlow`, `flowClm`, `ridgeResolvent`, `ridgeSolution`,
`kerProjMatrix`) are in `LeanTends2Ridgelet.Setting.FixedFeature`; this module contains the
theorems.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

/-! ## Properties of the Moore–Penrose solution -/

section Euclidean

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- `S_N† y ∈ (ker S_N)^⊥`. -/
theorem pseudoInverse_mem_orthogonal (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N)) :
    pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y ∈ (LinearMap.ker (synthE Φ x z))ᗮ :=
  Subtype.mem _

/-- `B (S_N† y) = S_N* y`. -/
theorem gramE_pseudoInverse (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N)) :
    gramE Φ x z (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y) = adjE Φ x z y := by
  have h := congrArg Subtype.val ((LinearEquiv.ofBijective _
    (gramE_restrict_bijective (Φ := Φ) (x := x) (z := z) hM hN)).apply_symm_apply
    ⟨adjE Φ x z y, adjE_mem_orthogonal hM y⟩)
  exact h

/-- Uniqueness: `u ∈ (ker S_N)^⊥` with `B u = S_N* y` is `S_N† y`. -/
theorem eq_pseudoInverse (hM : 0 < M) (hN : 0 < N) {y : EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin M)} (hu : u ∈ (LinearMap.ker (synthE Φ x z))ᗮ)
    (h : gramE Φ x z u = adjE Φ x z y) :
    u = pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y := by
  have h1 : gramE Φ x z (u - pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y) = 0 := by
    rw [map_sub, h, gramE_pseudoInverse, sub_self]
  have h2 := gramE_eq_zero_imp hM hN
    (Submodule.sub_mem _ hu (pseudoInverse_mem_orthogonal Φ x z hM hN y)) h1
  exact sub_eq_zero.mp h2

/-- `ker S_N* = (ran S_N)^⊥`: `S_N* r = 0` iff `⟪S_N γ, r⟫ = 0` for all `γ`. -/
theorem adjE_eq_zero_iff (hM : 0 < M) (hN : 0 < N) (r : EuclideanSpace ℝ (Fin N)) :
    adjE Φ x z r = 0 ↔ r ∈ (LinearMap.range (synthE Φ x z))ᗮ := by
  constructor
  · intro h
    refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
    obtain ⟨γ, rfl⟩ := LinearMap.mem_range.mp hv
    have := inner_synthE Φ x z γ r
    rw [h, inner_zero_right, mul_zero] at this
    have hN' : (1 / (N : ℝ)) ≠ 0 := by positivity
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hN'
    · exact h0
  · intro h
    have h1 : inner ℝ (adjE Φ x z r) (adjE Φ x z r) = 0 := by
      have := inner_synthE Φ x z (adjE Φ x z r) r
      rw [Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) h,
        mul_zero] at this
      have hM' : (1 / (M : ℝ)) ≠ 0 := by positivity
      rcases mul_eq_zero.mp this.symm with h0 | h0
      · exact absurd h0 hM'
      · exact h0
    exact inner_self_eq_zero.mp h1

/-- `S_N S_N† y = P_{ran S_N} y` (a property of the Moore–Penrose inverse). -/
@[blueprint "lem:pseudo-inverse-range-projection"
  (statement := /-- $S_NS_N^\dagger y=P_{\ran S_N}y$. -/)]
theorem synthE_pseudoInverse (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N)) :
    synthE Φ x z (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y) =
      (LinearMap.range (synthE Φ x z)).starProjection y := by
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _) ?_
  rw [← adjE_eq_zero_iff Φ x z hM hN, map_sub, ← gramE_apply, gramE_pseudoInverse, sub_self]

end Euclidean

/-! ## The fixed-feature gradient flow -/

section Flow

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- The vector field of the flow is `−(B + λ) γ + S_N* y`. -/
theorem flow_field_eq (lam : ℝ) (y : EuclideanSpace ℝ (Fin N)) (γ : EuclideanSpace ℝ (Fin M)) :
    -(adjE Φ x z (synthE Φ x z γ - y)) - lam • γ = -(flowClm Φ x z lam γ) + adjE Φ x z y := by
  rw [flowClm_apply, map_sub, gramE_apply]
  abel

variable {Φ x z}

/-- A fixed-feature flow solves `γ' = −(B + λ) γ + S_N* y`. -/
theorem IsFixedFeatureFlow.hasDerivAt' {lam : ℝ} {y : EuclideanSpace ℝ (Fin N)}
    {γ : ℝ → EuclideanSpace ℝ (Fin M)} (hγ : IsFixedFeatureFlow Φ x z lam y γ) (t : ℝ) :
    HasDerivAt γ (-(flowClm Φ x z lam (γ t)) + adjE Φ x z y) t :=
  (hγ t).congr_deriv (flow_field_eq Φ x z lam y (γ t))

/-- `P_{ker S_N} γ_t` solves `p' = −λ p`. -/
theorem IsFixedFeatureFlow.hasDerivAt_ker_projection (hM : 0 < M) {lam : ℝ}
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z lam y γ) (t : ℝ) :
    HasDerivAt (fun t => (LinearMap.ker (synthE Φ x z)).starProjection (γ t))
      (-(lam • (LinearMap.ker (synthE Φ x z)).starProjection (γ t))) t := by
  have h := ((LinearMap.ker (synthE Φ x z)).starProjection.hasFDerivAt).comp_hasDerivAt t (hγ t)
  refine h.congr_deriv ?_
  have hP : ∀ r, (LinearMap.ker (synthE Φ x z)).starProjection (adjE Φ x z r) = 0 := fun r => by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact adjE_mem_orthogonal hM r
  simp only [map_sub, map_neg, map_smul, hP, sub_zero, neg_zero, zero_sub]

/-- **`prop:no-regularization` (2)** (null-space component): along the flow with weight decay
`λ ≥ 0`, `P_{ker S_N} γ_t = e^{−λt} P_{ker S_N} γ_0`. -/
@[blueprint "prop:no-regularization-lambda-nullspace"
  (statement := /-- For $\lambda\ge0$ and a solution $\gamma_t$ of
    \eqref{eq:fixed-feature-flow}, $P_{\ker S_N}\gamma_t=e^{-\lambda t}P_{\ker S_N}\gamma_0$
    for all $t$. -/)]
theorem IsFixedFeatureFlow.ker_projection_eq (hM : 0 < M) {lam : ℝ}
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z lam y γ) (t : ℝ) :
    (LinearMap.ker (synthE Φ x z)).starProjection (γ t) =
      Real.exp (-lam * t) • (LinearMap.ker (synthE Φ x z)).starProjection (γ 0) := by
  set P := (LinearMap.ker (synthE Φ x z)).starProjection
  set δ : ℝ → EuclideanSpace ℝ (Fin M) := fun t => P (γ t) - Real.exp (-lam * t) • P (γ 0)
    with hδdef
  have hq : ∀ t, HasDerivAt (fun t => Real.exp (-lam * t) • P (γ 0))
      (-(lam • (Real.exp (-lam * t) • P (γ 0)))) t := fun t => by
    have h1 : HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam)) t := by
      have := ((hasDerivAt_id t).const_mul (-lam)).exp
      simpa using this
    refine (h1.smul_const (P (γ 0))).congr_deriv ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    ring
  have hδ : ∀ t, HasDerivAt δ (-((lam • (1 : EuclideanSpace ℝ (Fin M) →L[ℝ]
      EuclideanSpace ℝ (Fin M))) (δ t))) t := fun t => by
    refine ((hγ.hasDerivAt_ker_projection hM t).sub (hq t)).congr_deriv ?_
    change _ = -(lam • (P (γ t) - Real.exp (-lam * t) • P (γ 0)))
    rw [smul_sub]
    abel
  have h0 : δ 0 = 0 := by
    simp [hδdef]
  have := eq_zero_of_hasDerivAt_neg_clm _ hδ h0 t
  rw [hδdef] at this
  exact sub_eq_zero.mp this

/-- **`prop:no-regularization` (1)** (conservation of the null-space component): for `λ = 0`,
`P_{ker S_N} γ_t = P_{ker S_N} γ_0`. -/
@[blueprint "lem:no-regularization-lambda0"
  (statement := /-- For $\lambda=0$ and a solution $\gamma_t$ of \eqref{eq:fixed-feature-flow},
    $P_{\ker S_N}\gamma_t=P_{\ker S_N}\gamma_0$ for all $t\ge0$: the null-space component is
    conserved by the flow. -/)]
theorem IsFixedFeatureFlow.ker_projection_const (hM : 0 < M) {y : EuclideanSpace ℝ (Fin N)}
    {γ : ℝ → EuclideanSpace ℝ (Fin M)} (hγ : IsFixedFeatureFlow Φ x z 0 y γ) (t : ℝ) :
    (LinearMap.ker (synthE Φ x z)).starProjection (γ t) =
      (LinearMap.ker (synthE Φ x z)).starProjection (γ 0) := by
  rw [hγ.ker_projection_eq hM t]
  simp

end Flow

/-! ## Closed forms, endpoints and rates -/

section Endpoints

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- `(B + λ) γ_λ = S_N* y`. -/
theorem gramE_ridgeSolution {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin N)) :
    gramE Φ x z (ridgeSolution Φ x z hlam y) + lam • ridgeSolution Φ x z hlam y = adjE Φ x z y :=
  (ridgeResolvent Φ x z hlam).apply_symm_apply (adjE Φ x z y)

/-- `flowClm λ γ_λ = S_N* y`. -/
theorem flowClm_ridgeSolution {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin N)) :
    flowClm Φ x z lam (ridgeSolution Φ x z hlam y) = adjE Φ x z y := by
  rw [flowClm_apply, gramE_ridgeSolution]

/-- `γ_λ ∈ (ker S_N)^⊥`. -/
theorem ridgeSolution_mem_orthogonal (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin N)) :
    ridgeSolution Φ x z hlam y ∈ (LinearMap.ker (synthE Φ x z))ᗮ := by
  have h : lam • ridgeSolution Φ x z hlam y ∈ (LinearMap.ker (synthE Φ x z))ᗮ := by
    have := gramE_ridgeSolution Φ x z hlam y
    rw [show lam • ridgeSolution Φ x z hlam y =
      adjE Φ x z y - gramE Φ x z (ridgeSolution Φ x z hlam y) by rw [← this]; abel]
    exact Submodule.sub_mem _ (adjE_mem_orthogonal hM y) (gramE_mem_orthogonal hM _)
  exact (Submodule.smul_mem_iff _ hlam.ne').mp h

/-- **`prop:no-regularization` (2)** (closed form, `λ > 0`):
`γ_t = γ_λ + e^{−t(B+λ)}(γ_0 − γ_λ)`. -/
@[blueprint "prop:no-regularization-lambda"
  (statement := /-- For $\lambda>0$ and a solution $\gamma_t$ of \eqref{eq:fixed-feature-flow},
    $\gamma_t=\gamma_\lambda+e^{-t(B+\lambda)}(\gamma_0-\gamma_\lambda)$ with
    $\gamma_\lambda=(B+\lambda)^{-1}S_N^*y\in(\ker S_N)^\perp$; the endpoint does not depend
    on $\gamma_0$. -/)]
theorem IsFixedFeatureFlow.closed_form {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z lam y γ) (t : ℝ) :
    γ t = ridgeSolution Φ x z hlam y +
      NormedSpace.exp (-(t • flowClm Φ x z lam)) (γ 0 - ridgeSolution Φ x z hlam y) :=
  hasDerivAt_neg_clm_add_closed_form (flowClm Φ x z lam) (adjE Φ x z y) hγ.hasDerivAt'
    (flowClm_ridgeSolution Φ x z hlam y) t

/-- **`prop:no-regularization` (2)** (rate, `λ > 0`): `‖γ_t − γ_λ‖ ≤ e^{−λt} ‖γ_0 − γ_λ‖`. -/
@[blueprint "prop:no-regularization-lambda-rate"
  (statement := /-- For $\lambda>0$ and a solution $\gamma_t$ of \eqref{eq:fixed-feature-flow},
    $\|\gamma_t-\gamma_\lambda\|_M\le e^{-\lambda t}\|\gamma_0-\gamma_\lambda\|_M$ for
    $t\ge0$. -/)]
theorem IsFixedFeatureFlow.norm_sub_ridgeSolution_le {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z lam y γ) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t - ridgeSolution Φ x z hlam y‖ ≤
      Real.exp (-lam * t) * ‖γ 0 - ridgeSolution Φ x z hlam y‖ := by
  set γs := ridgeSolution Φ x z hlam y
  have hδ : ∀ t, HasDerivAt (fun t => γ t - γs) (-(flowClm Φ x z lam (γ t - γs))) t :=
    fun t => by
    refine ((hγ.hasDerivAt' t).sub (hasDerivAt_const t γs)).congr_deriv ?_
    rw [map_sub, flowClm_ridgeSolution]
    abel
  refine norm_le_exp_mul_of_hasDerivAt_neg (A := flowClm Φ x z lam) (σ := lam) hδ
    (fun t => ?_) ht
  rw [flowClm_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have := inner_gramE_nonneg (Φ := Φ) (x := x) (z := z) (γ t - γs)
  linarith

/-- The spectral gap of `B` on `(ker S_N)^⊥`: there is `σ > 0` with `σ ‖u‖² ≤ ⟪u, B u⟫` for all
`u ∈ (ker S_N)^⊥` (`σ_min`, the smallest positive eigenvalue of `B`, is the best constant). -/
@[blueprint "lem:spectral-gap"
  (statement := /-- $B=S_N^*S_N$ is invertible on $(\ker S_N)^\perp$: there is
    $\sigma>0$ (the smallest positive eigenvalue $\sigma_{\min}$ of $B$ is the largest such)
    with $\sigma\|u\|^2\le\langle u,Bu\rangle$ for all $u\in(\ker S_N)^\perp$. -/)]
theorem exists_spectral_gap (hM : 0 < M) (hN : 0 < N) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ u ∈ (LinearMap.ker (synthE Φ x z))ᗮ,
      σ * ‖u‖ ^ 2 ≤ inner ℝ u (gramE Φ x z u) := by
  set K := LinearMap.ker (synthE Φ x z)
  set f : EuclideanSpace ℝ (Fin M) → ℝ := fun u => inner ℝ u (gramE Φ x z u)
  have hf : Continuous f :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional (gramE Φ x z))
  set S : Set (EuclideanSpace ℝ (Fin M)) := (Kᗮ : Set _) ∩ Metric.sphere 0 1
  by_cases hne : S.Nonempty
  · have hS : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin M)) 1).inter_left
        (Submodule.closed_of_finiteDimensional Kᗮ)
    obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
    have hu₀K : u₀ ∈ Kᗮ := hu₀.1
    have hu₀n : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀.2
    refine ⟨f u₀, ?_, fun u hu => ?_⟩
    · rcases (inner_gramE_nonneg (Φ := Φ) (x := x) (z := z) u₀).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 := synthE_eq_zero_of_inner_gramE_eq_zero hM hN h.symm
        have h2 : u₀ = 0 := inner_self_eq_zero.mp
          (Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_ker.mpr h1) hu₀K)
        rw [h2, norm_zero] at hu₀n
        exact zero_ne_one hu₀n
    · by_cases hu0 : u = 0
      · simp [hu0]
      · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        set v := ‖u‖⁻¹ • u
        have hvS : v ∈ S := ⟨Submodule.smul_mem _ _ hu, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
        have hfv : f v = ‖u‖⁻¹ ^ 2 * f u := by
          simp only [f, v, map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        have h1 : f u₀ ≤ f v := hmin hvS
        rw [hfv] at h1
        have h2 : f u₀ * ‖u‖ ^ 2 ≤ ‖u‖⁻¹ ^ 2 * f u * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        rw [show ‖u‖⁻¹ ^ 2 * f u * ‖u‖ ^ 2 = f u by field_simp] at h2
        exact h2
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · exfalso
      apply hne
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      exact ⟨‖u‖⁻¹ • u, Submodule.smul_mem _ _ hu, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩

/-- `e^{−tB} v = v` for `v ∈ ker S_N`. -/
theorem exp_flowClm_zero_apply_of_mem_ker (t : ℝ) {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ∈ LinearMap.ker (synthE Φ x z)) :
    NormedSpace.exp (-(t • flowClm Φ x z 0)) v = v := by
  set A := flowClm Φ x z 0
  have hAv : A v = 0 := by
    rw [flowClm_apply, zero_smul, add_zero, gramE_apply, LinearMap.mem_ker.mp hv, map_zero]
  have hexp : ∀ t, HasDerivAt (fun t => NormedSpace.exp (t • (-A)) v)
      (-(A (NormedSpace.exp (t • (-A)) v))) t := fun t => by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t).clm_apply (hasDerivAt_const t v)
    refine h.congr_deriv ?_
    change (-A) (NormedSpace.exp (t • (-A)) v) + NormedSpace.exp (t • (-A)) 0 = _
    rw [map_zero, add_zero]
    rfl
  have hδ : ∀ t, HasDerivAt (fun t => NormedSpace.exp (t • (-A)) v - v)
      (-(A (NormedSpace.exp (t • (-A)) v - v))) t := fun t => by
    refine ((hexp t).sub (hasDerivAt_const t v)).congr_deriv ?_
    rw [map_sub, hAv, sub_zero, sub_zero]
  have h0 : NormedSpace.exp ((0 : ℝ) • (-A)) v - v = 0 := by
    simp
  have := eq_zero_of_hasDerivAt_neg_clm A hδ h0 t
  rw [smul_neg] at this
  exact sub_eq_zero.mp this

/-- **`prop:no-regularization` (1)** (closed form, `λ = 0`):
`γ_t = S_N† y + P_{ker S_N} γ_0 + e^{−tB}(P_{(ker S_N)^⊥} γ_0 − S_N† y)`. -/
@[blueprint "prop:no-regularization-closed-form"
  (statement := /-- For $\lambda=0$ and a solution $\gamma_t$ of \eqref{eq:fixed-feature-flow},
    $\gamma_t=S_N^\dagger y+P_{\ker S_N}\gamma_0
    +e^{-tB}\bigl(P_{(\ker S_N)^\perp}\gamma_0-S_N^\dagger y\bigr)$
    \eqref{eq:fixed-feature-lambda0}. -/)]
theorem IsFixedFeatureFlow.closed_form_zero (hM : 0 < M) (hN : 0 < N)
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z 0 y γ) (t : ℝ) :
    γ t = pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
      (LinearMap.ker (synthE Φ x z)).starProjection (γ 0) +
      NormedSpace.exp (-(t • flowClm Φ x z 0))
        ((LinearMap.ker (synthE Φ x z))ᗮ.starProjection (γ 0) -
          pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y) := by
  set K := LinearMap.ker (synthE Φ x z)
  set u := pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y
  have hs : flowClm Φ x z 0 u = adjE Φ x z y := by
    rw [flowClm_apply, zero_smul, add_zero, gramE_pseudoInverse]
  have h := hasDerivAt_neg_clm_add_closed_form (flowClm Φ x z 0) (adjE Φ x z y)
    hγ.hasDerivAt' hs t
  rw [h]
  have hdec : γ 0 - u = K.starProjection (γ 0) + (Kᗮ.starProjection (γ 0) - u) := by
    rw [← add_sub_assoc, Submodule.starProjection_add_starProjection_orthogonal]
  rw [hdec, map_add, exp_flowClm_zero_apply_of_mem_ker Φ x z t
    (Submodule.starProjection_apply_mem K (γ 0))]
  abel

/-- **`prop:no-regularization` (1)** (rate, `λ = 0`): for a spectral-gap constant `σ` of `B` on
`(ker S_N)^⊥`, `‖γ_t − γ_∞‖ ≤ e^{−σt} ‖P_{(ker S_N)^⊥} γ_0 − S_N† y‖` with
`γ_∞ = S_N† y + P_{ker S_N} γ_0`. -/
@[blueprint "prop:no-regularization-rate"
  (statement := /-- For $\lambda=0$, a solution $\gamma_t$ of \eqref{eq:fixed-feature-flow},
    $\gamma_\infty:=S_N^\dagger y+P_{\ker S_N}\gamma_0$ and any $\sigma>0$ with
    $\sigma\|u\|^2\le\langle u,Bu\rangle$ on $(\ker S_N)^\perp$ (in particular
    $\sigma=\sigma_{\min}$),
    $\|\gamma_t-\gamma_\infty\|_M\le e^{-\sigma t}\|P_{(\ker S_N)^\perp}\gamma_0-S_N^\dagger y\|_M$
    for $t\ge0$. -/)]
theorem IsFixedFeatureFlow.norm_sub_endpoint_le (hM : 0 < M) (hN : 0 < N) {σ : ℝ}
    (hσ : ∀ u ∈ (LinearMap.ker (synthE Φ x z))ᗮ, σ * ‖u‖ ^ 2 ≤ inner ℝ u (gramE Φ x z u))
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z 0 y γ) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t - (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection (γ 0))‖ ≤
      Real.exp (-σ * t) * ‖(LinearMap.ker (synthE Φ x z))ᗮ.starProjection (γ 0) -
        pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y‖ := by
  set K := LinearMap.ker (synthE Φ x z)
  set u := pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y
  set δ : ℝ → EuclideanSpace ℝ (Fin M) := fun t => γ t - (u + K.starProjection (γ 0)) with hδdef
  have hδmem : ∀ t, δ t ∈ Kᗮ := fun t => by
    have : δ t = Kᗮ.starProjection (γ t) - u := by
      simp only [hδdef]
      rw [Submodule.starProjection_orthogonal_val, hγ.ker_projection_const hM t]
      abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (pseudoInverse_mem_orthogonal Φ x z hM hN y)
  have hBP : gramE Φ x z (K.starProjection (γ 0)) = 0 := by
    rw [gramE_apply, LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K (γ 0)), map_zero]
  have hu : gramE Φ x z u = adjE Φ x z y := gramE_pseudoInverse Φ x z hM hN y
  have hδ : ∀ t, HasDerivAt δ (-(gramE Φ x z (δ t))) t := fun t => by
    refine ((hγ.hasDerivAt' t).sub (hasDerivAt_const t (u + K.starProjection (γ 0)))).congr_deriv
      ?_
    simp only [hδdef, flowClm_apply, zero_smul, add_zero, map_sub, map_add, hBP, hu]
    abel
  have h0 : δ 0 = Kᗮ.starProjection (γ 0) - u := by
    simp only [hδdef]
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have := norm_le_exp_mul_of_hasDerivAt_neg (A := gramE Φ x z) (σ := σ) hδ
    (fun t => hσ _ (hδmem t)) ht
  rw [h0] at this
  exact this

/-- **`prop:no-regularization` (1)** (convergence, `λ = 0`): `γ_t → γ_∞ = S_N† y + P_{ker S_N} γ_0`
as `t → ∞`. -/
@[blueprint "prop:no-regularization-endpoint"
  (statement := /-- For $\lambda=0$ and a solution $\gamma_t$ of \eqref{eq:fixed-feature-flow},
    $\gamma_\infty:=\lim_{t\to\infty}\gamma_t=S_N^\dagger y+P_{\ker S_N}\gamma_0$. -/)]
theorem IsFixedFeatureFlow.tendsto_endpoint (hM : 0 < M) (hN : 0 < N)
    {y : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hγ : IsFixedFeatureFlow Φ x z 0 y γ) :
    Filter.Tendsto γ Filter.atTop (nhds (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
      (LinearMap.ker (synthE Φ x z)).starProjection (γ 0))) := by
  obtain ⟨σ, hσ, hgap⟩ := exists_spectral_gap Φ x z hM hN
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C := ‖(LinearMap.ker (synthE Φ x z))ᗮ.starProjection (γ 0) -
    pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y‖
  have hlim : Filter.Tendsto (fun t : ℝ => Real.exp (-σ * t) * C) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-(σ * t))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop hσ
        Filter.tendsto_id)
    have h2 := h1.mul_const C
    rw [zero_mul] at h2
    refine h2.congr fun t => ?_
    simp only [neg_mul]
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact hγ.norm_sub_endpoint_le Φ x z hM hN hgap ht

/-- **`prop:no-regularization` (1)**: `S_N γ_∞ = P_{ran S_N} y`. -/
@[blueprint "prop:no-regularization-endpoint-synth"
  (statement := /-- For $\gamma_\infty=S_N^\dagger y+P_{\ker S_N}\gamma_0$,
    $S_N\gamma_\infty=P_{\ran S_N}y$. -/)]
theorem synthE_endpoint (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N))
    (γ₀ : EuclideanSpace ℝ (Fin M)) :
    synthE Φ x z (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection γ₀) =
      (LinearMap.range (synthE Φ x z)).starProjection y := by
  rw [map_add, LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ γ₀), add_zero,
    synthE_pseudoInverse]

/-- **`prop:no-regularization` (1)** (null-space distance): `‖γ_∞ − S_N† y‖ = ‖P_{ker S_N} γ_0‖`,
and `γ_∞ = S_N† y` iff `P_{ker S_N} γ_0 = 0`. -/
@[blueprint "prop:no-regularization-nullspace"
  (statement := /-- For $\gamma_\infty=S_N^\dagger y+P_{\ker S_N}\gamma_0$,
    $\|\gamma_\infty-S_N^\dagger y\|_M=\|P_{\ker S_N}\gamma_0\|_M$, and
    $\gamma_\infty=S_N^\dagger y$ if and only if $P_{\ker S_N}\gamma_0=0$. -/)]
theorem endpoint_sub_pseudoInverse (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N))
    (γ₀ : EuclideanSpace ℝ (Fin M)) :
    ‖pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection γ₀ -
        pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y‖ =
      ‖(LinearMap.ker (synthE Φ x z)).starProjection γ₀‖ ∧
    (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection γ₀ =
      pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y ↔
      (LinearMap.ker (synthE Φ x z)).starProjection γ₀ = 0) := by
  constructor
  · rw [add_sub_cancel_left]
  · exact add_eq_left

/-- **`prop:no-regularization` (2)** (`λ ↓ 0`): `‖γ_λ − S_N† y‖ ≤ λ ‖S_N† y‖ / σ` for a
spectral-gap constant `σ`, so `γ_λ → S_N† y` as `λ ↓ 0`. -/
@[blueprint "prop:no-regularization-lambda-limit"
  (statement := /-- For $\sigma>0$ with $\sigma\|u\|^2\le\langle u,Bu\rangle$ on
    $(\ker S_N)^\perp$ and $\lambda>0$,
    $\|\gamma_\lambda-S_N^\dagger y\|_M\le\lambda\|S_N^\dagger y\|_M/\sigma$; in particular
    $\gamma_\lambda\to S_N^\dagger y$ as $\lambda\downarrow0$. -/)]
theorem ridgeSolution_sub_pseudoInverse_le (hM : 0 < M) (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hgap : ∀ u ∈ (LinearMap.ker (synthE Φ x z))ᗮ, σ * ‖u‖ ^ 2 ≤ inner ℝ u (gramE Φ x z u))
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin N)) :
    ‖ridgeSolution Φ x z hlam y - pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y‖ ≤
      lam * ‖pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y‖ / σ := by
  set u := pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y
  set d := ridgeSolution Φ x z hlam y - u with hd
  have hdmem : d ∈ (LinearMap.ker (synthE Φ x z))ᗮ :=
    Submodule.sub_mem _ (ridgeSolution_mem_orthogonal Φ x z hM hlam y)
      (pseudoInverse_mem_orthogonal Φ x z hM hN y)
  have heq : gramE Φ x z d + lam • d = -(lam • u) := by
    have h1 := gramE_ridgeSolution Φ x z hlam y
    have h2 := gramE_pseudoInverse Φ x z hM hN y
    rw [hd, map_sub, smul_sub, h2]
    rw [show gramE Φ x z (ridgeSolution Φ x z hlam y) - adjE Φ x z y +
      (lam • ridgeSolution Φ x z hlam y - lam • u) = (gramE Φ x z (ridgeSolution Φ x z hlam y) +
      lam • ridgeSolution Φ x z hlam y) - adjE Φ x z y - lam • u by abel, h1]
    abel
  have h3 := congrArg (fun v => inner ℝ d v) heq
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq] at h3
  have h4 := hgap d hdmem
  have h5 : -(‖d‖ * ‖u‖) ≤ inner ℝ d u := neg_le_of_abs_le (abs_real_inner_le_norm d u)
  have h6 : σ * ‖d‖ ^ 2 ≤ lam * ‖u‖ * ‖d‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h5 hlam.le, mul_nonneg hlam.le (sq_nonneg ‖d‖)]
  rw [le_div_iff₀ hσ]
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0, zero_mul]
    positivity
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have : σ * ‖d‖ * ‖d‖ ≤ lam * ‖u‖ * ‖d‖ := by nlinarith
    have := le_of_mul_le_mul_right this hpos
    linarith

end Endpoints

/-! ## Link with the empirical kernel: `γ_λ = S_N*(K_{N,ν_M} + λ)⁻¹ y` -/

section PushThrough

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- `K_{N,ν_M} = S_N S_N*` for the empirical hidden law `ν_M = (1/M) ∑ δ_{z_ℓ}` (realized as the
hidden marginal of the particles `(0, z_ℓ)`). -/
theorem empKernel_eq_synth_adj (h : Fin N → ℝ) :
    empKernel Φ x (hiddenMarginal (particleMeasure fun ℓ => ((0 : ℝ), z ℓ))) h =
      fixedFeatureSynthesis Φ x z (fixedFeatureAdjoint Φ x z h) := by
  funext i
  rw [empKernel_particle, fixedFeatureSynthesis_apply]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ => by
    rw [fixedFeatureAdjoint_apply, empAnalysis_eq_empInner, mul_comm]

/-- **Push-through identity** (`prop:no-regularization` (2)):
`γ_λ = (B + λ)⁻¹ S_N* y = S_N*(K_{N,ν_M} + λ)⁻¹ y`, the values at the particle positions of the
regularized empirical ridgelet transform of Theorem `thm:m1prime` (b). -/
@[blueprint "prop:no-regularization-lambda-krr"
  (statement := /-- For $\lambda>0$,
    $\gamma_\lambda=(B+\lambda)^{-1}S_N^*y=S_N^*(K_{N,\nu_M}+\lambda)^{-1}y$, the values at
    the particle positions of $R^{(N)}_{\lambda,\nu_M}y$. -/)]
theorem ridgeSolution_eq_adjE_particleResolvent {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin N)) :
    ridgeSolution Φ x z hlam y = adjE Φ x z (WithLp.toLp 2
      ((particleResolvent Φ x hlam fun ℓ => ((0 : ℝ), z ℓ)).symm (WithLp.ofLp y))) := by
  set θ : Fin M → ℝ × Z := fun ℓ => ((0 : ℝ), z ℓ)
  set α := (particleResolvent Φ x hlam θ).symm (WithLp.ofLp y)
  have hα := particleResolvent_symm_spec Φ x hlam θ (WithLp.ofLp y)
  apply gramE_add_smul_id_injective Φ x z hlam
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, gramE_ridgeSolution]
  simp only [gramE_apply, synthE_apply, adjE_apply]
  rw [← empKernel_eq_synth_adj, ← WithLp.toLp_smul, ← WithLp.toLp_add, ← map_smul, ← map_add, hα]

end PushThrough

/-! ## Overparameterization and random initialization -/

section Random

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- **`prop:no-regularization` (3)**: `dim ker S_N ≥ M − N`. -/
@[blueprint "prop:no-regularization-overparameterized"
  (statement := /-- $\operatorname{rank}S_N\le N$, hence $\dim\ker S_N\ge M-N$; in particular
    $\dim\ker S_N\ge1$ if $M>N$. -/)]
theorem finrank_ker_synthE_ge : M - N ≤ Module.finrank ℝ (LinearMap.ker (synthE Φ x z)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (synthE Φ x z)
  have h2 := Submodule.finrank_le (LinearMap.range (synthE Φ x z))
  rw [finrank_euclideanSpace_fin] at h1 h2
  omega

/-- `(P γ)_i = ∑_j P_{ij} γ_j`. -/
theorem starProjection_ker_apply_eq_sum (γ : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    (LinearMap.ker (synthE Φ x z)).starProjection γ i = ∑ j, kerProjMatrix Φ x z i j * γ j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin M) ℝ).sum_repr γ]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    kerProjMatrix]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `tr P = dim ker S_N`. -/
theorem sum_kerProjMatrix_diag :
    ∑ i, kerProjMatrix Φ x z i i = Module.finrank ℝ (LinearMap.ker (synthE Φ x z)) := by
  set K := LinearMap.ker (synthE Φ x z)
  have hproj : LinearMap.IsProj K (K.starProjection : EuclideanSpace ℝ (Fin M) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin M)) :=
    ⟨fun v => Submodule.starProjection_apply_mem K v,
      fun v hv => Submodule.starProjection_eq_self_iff.mpr hv⟩
  have h1 := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin M) ℝ).toBasis] at h1
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] at h1
  exact h1

/-- `‖P γ‖² = ⟪γ, P γ⟫`. -/
theorem norm_sq_starProjection_ker (γ : EuclideanSpace ℝ (Fin M)) :
    ‖(LinearMap.ker (synthE Φ x z)).starProjection γ‖ ^ 2 =
      inner ℝ γ ((LinearMap.ker (synthE Φ x z)).starProjection γ) := by
  rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

/-- **`prop:no-regularization` (3)** (null-space mass): for an initialization `γ_0 ∼ μ` with
centered, uncorrelated coordinates of variance `τ²`,
`𝔼 ‖P_{ker S_N} γ_0‖_M² = τ² dim(ker S_N)/M`. -/
@[blueprint "prop:no-regularization-random"
  (statement := /-- If the components of $\gamma_0$ are centered, pairwise uncorrelated with
    variance $\tau^2$ (e.g. i.i.d.) and independent of $z_1,\dots,z_M$, then
    $\E\bigl[\|P_{\ker S_N}\gamma_0\|_M^2\,\big|\,z\bigr]=\frac{\tau^2\dim\ker S_N}{M}
    \ge\tau^2\bigl(1-\frac NM\bigr)$ \eqref{eq:nullspace-mass}. -/)]
theorem integral_norm_sq_ker_projection (μ : Measure (EuclideanSpace ℝ (Fin M))) {τ : ℝ}
    (hint : ∀ i j, Integrable (fun γ : EuclideanSpace ℝ (Fin M) => γ i * γ j) μ)
    (hcov : ∀ i j, ∫ γ, γ i * γ j ∂μ = if i = j then τ ^ 2 else 0) :
    ∫ γ, (1 / M) * ‖(LinearMap.ker (synthE Φ x z)).starProjection γ‖ ^ 2 ∂μ =
      τ ^ 2 * Module.finrank ℝ (LinearMap.ker (synthE Φ x z)) / M := by
  have hP : ∀ γ : EuclideanSpace ℝ (Fin M),
      (1 / M) * ‖(LinearMap.ker (synthE Φ x z)).starProjection γ‖ ^ 2 =
        ∑ i, ∑ j, ((1 / M) * kerProjMatrix Φ x z i j) * (γ i * γ j) := by
    intro γ
    rw [norm_sq_starProjection_ker, inner_euclid]
    simp only [starProjection_ker_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hP]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hint _ j).const_mul _, integral_const_mul, hcov]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show (∑ i, (1 / (M : ℝ)) * kerProjMatrix Φ x z i i * τ ^ 2) =
    τ ^ 2 * (∑ i, kerProjMatrix Φ x z i i) / M by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring, sum_kerProjMatrix_diag]

/-- **`prop:no-regularization` (3)** (weak null-space bound): for every test vector `q`,
`𝔼 ⟪q, P_{ker S_N} γ_0⟫_M² = (τ²/M) ‖P_{ker S_N} q‖_M²`. -/
@[blueprint "prop:no-regularization-random-weak"
  (statement := /-- Under the assumptions of \ref{prop:no-regularization-random}, for every
    fixed test vector $q\in\calH_M$,
    $\E\bigl[\langle q,P_{\ker S_N}\gamma_0\rangle_M^2\,\big|\,z\bigr]
    =\frac{\tau^2}M\|P_{\ker S_N}q\|_M^2\le\frac{\tau^2\|q\|_M^2}M$
    \eqref{eq:nullspace-weak}. -/)]
theorem integral_inner_ker_projection_sq (μ : Measure (EuclideanSpace ℝ (Fin M))) {τ : ℝ}
    (hint : ∀ i j, Integrable (fun γ : EuclideanSpace ℝ (Fin M) => γ i * γ j) μ)
    (hcov : ∀ i j, ∫ γ, γ i * γ j ∂μ = if i = j then τ ^ 2 else 0)
    (q : EuclideanSpace ℝ (Fin M)) :
    ∫ γ, ((1 / M) * inner ℝ q ((LinearMap.ker (synthE Φ x z)).starProjection γ)) ^ 2 ∂μ =
      τ ^ 2 / M * ((1 / M) * ‖(LinearMap.ker (synthE Φ x z)).starProjection q‖ ^ 2) := by
  set a := (LinearMap.ker (synthE Φ x z)).starProjection q
  have hq : ∀ γ : EuclideanSpace ℝ (Fin M),
      ((1 / M) * inner ℝ q ((LinearMap.ker (synthE Φ x z)).starProjection γ)) ^ 2 =
        ∑ i, ∑ j, ((1 / M) ^ 2 * (a i * a j)) * (γ i * γ j) := by
    intro γ
    rw [← Submodule.inner_starProjection_left_eq_right, inner_euclid, mul_pow, sq (∑ i, a i * γ i),
      Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hint _ j).const_mul _, integral_const_mul, hcov]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Random

/-! ## Corollary: necessity of amplitude regularization -/

section Corollary

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- **Corollary `cor:necessity-amplitude`**: without weight decay (`λ = 0`) the fixed-feature
flow converges to `S_N† y + P_{ker S_N} γ_0`, the canonical empirical ridgelet transform plus
the conserved, data-independent null-space component of the initialization; with weight decay
`λ > 0` the null-space component decays like `e^{−λt}`. -/
@[blueprint "cor:necessity-amplitude"
  (statement := /-- (Necessity of amplitude regularization.) For $\lambda=0$, $\beta=0$ and
    frozen hidden parameters, the endpoint of the fixed-feature flow is
    $\gamma_\infty=S_N^\dagger y+P_{\ker S_N}\gamma_0$: the canonical empirical ridgelet
    transform plus the $\ker S_N$ component of the initialization, which is data independent,
    invisible to the training loss and conserved by the flow. With amplitude regularization
    $\lambda>0$ the $\ker S_N$ component decays like $e^{-\lambda t}$:
    $P_{\ker S_N}\gamma_t=e^{-\lambda t}P_{\ker S_N}\gamma_0$. -/)]
theorem necessity_amplitude (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N)) :
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin M), IsFixedFeatureFlow Φ x z 0 y γ →
      Filter.Tendsto γ Filter.atTop (nhds (pseudoInverse (Φ := Φ) (x := x) (z := z) hM hN y +
        (LinearMap.ker (synthE Φ x z)).starProjection (γ 0)))) ∧
    (∀ lam : ℝ, 0 < lam → ∀ γ : ℝ → EuclideanSpace ℝ (Fin M),
      IsFixedFeatureFlow Φ x z lam y γ → ∀ t : ℝ,
        (LinearMap.ker (synthE Φ x z)).starProjection (γ t) =
          Real.exp (-lam * t) • (LinearMap.ker (synthE Φ x z)).starProjection (γ 0)) :=
  ⟨fun _ hγ => hγ.tendsto_endpoint Φ x z hM hN, fun _ _ _ hγ t => hγ.ker_projection_eq hM t⟩

end Corollary

end LeanTends2Ridgelet
