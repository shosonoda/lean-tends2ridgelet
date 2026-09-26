import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FiniteWidth

/-!
# Fixed-feature objects: adjoint, Euclidean transport, pseudo-inverse, flow, ridge solution

Section 3.3 of the paper (`prop:no-regularization`, `cor:necessity-amplitude`): the hidden
parameters `z_1, …, z_M` are frozen and the amplitudes `γ ∈ ℝ^M` follow the fixed-feature
gradient flow with weight decay `λ ≥ 0`, `γ̇_t = −S_N*(S_N γ_t − y) − λ γ_t`, where
`S_N = fixedFeatureSynthesis Φ x z : (ℝ^M, ⟪·,·⟫_M) → (ℝ^N, ⟪·,·⟫_N)`.  This module defines

* the inner product `⟪γ, γ'⟫_M = (1/M) ∑ γ_ℓ γ'_ℓ` (`particleInner`) and the adjoint `S_N*`
  (`fixedFeatureAdjoint`, with the adjoint identity `empInner_fixedFeatureSynthesis`);
* the transports `synthE`, `adjE`, `gramE` (`B = S_N* S_N`) of `S_N`, `S_N*` and `B` to the
  Euclidean spaces `EuclideanSpace ℝ (Fin M)`, `EuclideanSpace ℝ (Fin N)`, and the
  Moore–Penrose solution `S_N† y`, the unique `u ∈ (ker S_N)^⊥` with `B u = S_N* y`
  (`pseudoInverse`, through the bijectivity of `B` on `(ker S_N)^⊥`);
* the flow `IsFixedFeatureFlow` (a solution on all of `ℝ`), the operator `B + λ` (`flowClm`),
  the ridge solution `γ_λ = (B + λ)⁻¹ S_N* y` for `λ > 0` (`ridgeResolvent`, `ridgeSolution`);
* the matrix entries of the orthogonal projection onto `ker S_N` (`kerProjMatrix`).

The theorems about these objects are in `LeanTends2Ridgelet.Structure.NoRegularization`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

section Adjoint

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- The inner product `⟪γ, γ'⟫_M = (1/M) ∑_ℓ γ_ℓ γ'_ℓ` on `ℝ^M` (the space `ℋ_M` of the paper). -/
@[blueprint "def:particle-inner"
  (statement := /-- $\calH_M:=(\R^M,\langle\cdot,\cdot\rangle_M)$ with
    $\langle\gamma,\gamma'\rangle_M:=\frac1M\sum_{\ell=1}^M\gamma_\ell\gamma'_\ell$. -/)]
noncomputable def particleInner (γ γ' : Fin M → ℝ) : ℝ :=
  (1 / M) * ∑ ℓ, γ ℓ * γ' ℓ

/-- The adjoint `S_N* : (ℝ^N, ⟪·,·⟫_N) → (ℝ^M, ⟪·,·⟫_M)` of the fixed-feature synthesis
operator, `(S_N* r)_ℓ = (1/N) ∑_i φ_{z_ℓ}(x_i) r_i = (S_N* r)(z_ℓ)`. -/
@[blueprint "def:fixed-feature-adjoint"
  (statement := /-- The adjoint of $S_N$ is
    $S_N^*\colon(\R^N,\langle\cdot,\cdot\rangle_N)\to(\R^M,\langle\cdot,\cdot\rangle_M)$,
    $(S_N^*r)_\ell=\frac1N\sum_i\varphi_{z_\ell}(x_i)r_i=(S_N^*r)(z_\ell)$. -/)]
noncomputable def fixedFeatureAdjoint : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun r ℓ := empAnalysis Φ x r (z ℓ)
  map_add' r r' := by
    funext ℓ
    simp only [empAnalysis, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c r := by
    funext ℓ
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, empAnalysis_smul]

/-- Unfolding `fixedFeatureAdjoint`. -/
theorem fixedFeatureAdjoint_apply (r : Fin N → ℝ) (ℓ : Fin M) :
    fixedFeatureAdjoint Φ x z r ℓ = empAnalysis Φ x r (z ℓ) := rfl

/-- **Adjoint identity**: `⟪S_N γ, r⟫_N = ⟪γ, S_N* r⟫_M`. -/
@[blueprint "lem:fixed-feature-adjoint"
  (statement := /-- For all $\gamma\in\R^M$ and $r\in\R^N$,
    $\langle S_N\gamma,r\rangle_N=\langle\gamma,S_N^*r\rangle_M$. -/)]
theorem empInner_fixedFeatureSynthesis (γ : Fin M → ℝ) (r : Fin N → ℝ) :
    empInner (fixedFeatureSynthesis Φ x z γ) r = particleInner γ (fixedFeatureAdjoint Φ x z r) := by
  unfold empInner particleInner
  simp only [fixedFeatureSynthesis_apply, fixedFeatureAdjoint_apply, empAnalysis]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => by ring

end Adjoint

/-! ## The synthesis operator on Euclidean spaces -/

section Euclidean

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

local notation "E" M => EuclideanSpace ℝ (Fin M)

/-- The fixed-feature synthesis operator `S_N` on the Euclidean spaces
`ℝ^M = EuclideanSpace ℝ (Fin M)`, `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
noncomputable def synthE : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap ∘ₗ fixedFeatureSynthesis Φ x z ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).toLinearMap

/-- The adjoint `S_N*` on the Euclidean spaces. -/
noncomputable def adjE : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm.toLinearMap ∘ₗ fixedFeatureAdjoint Φ x z ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap

/-- `B = S_N* S_N` on `ℝ^M`. -/
noncomputable def gramE : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  adjE Φ x z ∘ₗ synthE Φ x z

/-- Unfolding `synthE`. -/
theorem synthE_apply (γ : EuclideanSpace ℝ (Fin M)) :
    synthE Φ x z γ = WithLp.toLp 2 (fixedFeatureSynthesis Φ x z (WithLp.ofLp γ)) := rfl

/-- Unfolding `adjE`. -/
theorem adjE_apply (r : EuclideanSpace ℝ (Fin N)) :
    adjE Φ x z r = WithLp.toLp 2 (fixedFeatureAdjoint Φ x z (WithLp.ofLp r)) := rfl

/-- Unfolding `gramE`. -/
theorem gramE_apply (γ : EuclideanSpace ℝ (Fin M)) :
    gramE Φ x z γ = adjE Φ x z (synthE Φ x z γ) := rfl

/-- The Euclidean inner product on `EuclideanSpace ℝ (Fin M)` as a sum. -/
theorem inner_euclid {M : ℕ} (γ γ' : EuclideanSpace ℝ (Fin M)) :
    inner ℝ γ γ' = ∑ ℓ, γ ℓ * γ' ℓ := by
  simp [PiLp.inner_apply, mul_comm]

/-- `⟪γ, γ'⟫_M = (1/M) ⟪γ, γ'⟫` (Euclidean). -/
theorem particleInner_eq_inner {M : ℕ} (γ γ' : EuclideanSpace ℝ (Fin M)) :
    particleInner (WithLp.ofLp γ) (WithLp.ofLp γ') = (1 / M) * inner ℝ γ γ' := by
  rw [particleInner, inner_euclid]

/-- `⟪u, v⟫_N = (1/N) ⟪u, v⟫` (Euclidean). -/
theorem empInner_eq_inner {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    empInner (WithLp.ofLp u) (WithLp.ofLp v) = (1 / N) * inner ℝ u v := by
  rw [empInner, inner_euclid]

/-- The adjoint identity on the Euclidean spaces: `(1/N) ⟪S_N γ, r⟫ = (1/M) ⟪γ, S_N* r⟫`. -/
theorem inner_synthE (γ : EuclideanSpace ℝ (Fin M)) (r : EuclideanSpace ℝ (Fin N)) :
    (1 / N) * inner ℝ (synthE Φ x z γ) r = (1 / M) * inner ℝ γ (adjE Φ x z r) := by
  rw [← empInner_eq_inner, ← particleInner_eq_inner, synthE_apply, adjE_apply]
  exact empInner_fixedFeatureSynthesis Φ x z _ _

variable {Φ x z}

/-- `⟪γ, S_N* r⟫ = 0` for `γ ∈ ker S_N`. -/
theorem inner_adjE_eq_zero_of_mem_ker (hM : 0 < M) {γ : EuclideanSpace ℝ (Fin M)}
    (hγ : γ ∈ LinearMap.ker (synthE Φ x z)) (r : EuclideanSpace ℝ (Fin N)) :
    inner ℝ γ (adjE Φ x z r) = 0 := by
  have h := inner_synthE Φ x z γ r
  rw [LinearMap.mem_ker.mp hγ, inner_zero_left, mul_zero] at h
  have hM' : (1 / (M : ℝ)) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · exact absurd h0 hM'
  · exact h0

/-- `ran S_N* ⊆ (ker S_N)^⊥`. -/
theorem adjE_mem_orthogonal (hM : 0 < M) (r : EuclideanSpace ℝ (Fin N)) :
    adjE Φ x z r ∈ (LinearMap.ker (synthE Φ x z))ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hγ => inner_adjE_eq_zero_of_mem_ker hM hγ r

/-- `B u ∈ (ker S_N)^⊥`. -/
theorem gramE_mem_orthogonal (hM : 0 < M) (u : EuclideanSpace ℝ (Fin M)) :
    gramE Φ x z u ∈ (LinearMap.ker (synthE Φ x z))ᗮ :=
  adjE_mem_orthogonal hM _

/-- `⟪u, B u⟫ = (M/N) ‖S_N u‖²`. -/
theorem inner_gramE (u : EuclideanSpace ℝ (Fin M)) :
    inner ℝ u (gramE Φ x z u) = (M / N) * ‖synthE Φ x z u‖ ^ 2 := by
  have h := inner_synthE Φ x z u (synthE Φ x z u)
  rw [real_inner_self_eq_norm_sq] at h
  rw [gramE_apply]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    rw [inner_euclid]
    simp
  · have hM' : (M : ℝ) ≠ 0 := by positivity
    field_simp at h ⊢
    linarith

/-- `⟪u, B u⟫ ≥ 0`. -/
theorem inner_gramE_nonneg (u : EuclideanSpace ℝ (Fin M)) :
    0 ≤ inner ℝ u (gramE Φ x z u) := by
  rw [inner_gramE]
  positivity

/-- `⟪u, B u⟫ = 0` forces `S_N u = 0` (for `M, N > 0`). -/
theorem synthE_eq_zero_of_inner_gramE_eq_zero (hM : 0 < M) (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin M)} (h : inner ℝ u (gramE Φ x z u) = 0) : synthE Φ x z u = 0 := by
  rw [inner_gramE] at h
  have hMN : (M : ℝ) / N ≠ 0 := by positivity
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hMN
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

/-- `B` is injective on `(ker S_N)^⊥`. -/
theorem gramE_eq_zero_imp (hM : 0 < M) (hN : 0 < N) {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ (LinearMap.ker (synthE Φ x z))ᗮ) (h : gramE Φ x z u = 0) : u = 0 := by
  have h1 : synthE Φ x z u = 0 :=
    synthE_eq_zero_of_inner_gramE_eq_zero hM hN (by rw [h, inner_zero_right])
  have h2 : u ∈ LinearMap.ker (synthE Φ x z) := LinearMap.mem_ker.mpr h1
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h2 hu)

/-- `B` restricted to `(ker S_N)^⊥`. -/
noncomputable def gramE_restrict (hM : 0 < M) :
    (LinearMap.ker (synthE Φ x z))ᗮ →ₗ[ℝ] (LinearMap.ker (synthE Φ x z))ᗮ :=
  (gramE Φ x z).restrict fun u _ => gramE_mem_orthogonal hM u

/-- `B` restricted to `(ker S_N)^⊥` is bijective. -/
theorem gramE_restrict_bijective (hM : 0 < M) (hN : 0 < N) :
    Function.Bijective (gramE_restrict (Φ := Φ) (x := x) (z := z) hM) := by
  have hinj : Function.Injective (gramE_restrict (Φ := Φ) (x := x) (z := z) hM) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    have : gramE Φ x z u = 0 := by
      have := congrArg Subtype.val hu
      simpa [gramE_restrict, LinearMap.restrict_apply] using this
    exact gramE_eq_zero_imp hM hN u.2 this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The Moore–Penrose solution `S_N† y`: the unique `u ∈ (ker S_N)^⊥` with `B u = S_N* y`. -/
@[blueprint "def:pseudo-inverse"
  (statement := /-- $S_N$ has finite rank, so $S_N^\dagger$ is the Moore--Penrose inverse and
    $S_N^\dagger y=(S_N^*S_N)^\dagger S_N^*y\in(\ker S_N)^\perp$; in Lean $S_N^\dagger y$ is
    the unique $u\in(\ker S_N)^\perp$ with $S_N^*S_Nu=S_N^*y$. -/)]
noncomputable def pseudoInverse (hM : 0 < M) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin M) :=
  ((LinearEquiv.ofBijective _ (gramE_restrict_bijective (Φ := Φ) (x := x) (z := z) hM hN)).symm
    ⟨adjE Φ x z y, adjE_mem_orthogonal hM y⟩ : (LinearMap.ker (synthE Φ x z))ᗮ)

end Euclidean

/-! ## The fixed-feature gradient flow -/

section Flow

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- The fixed-feature gradient flow with weight decay `λ ≥ 0`:
`γ̇_t = −S_N*(S_N γ_t − y) − λ γ_t` (a solution on all of `ℝ`). -/
@[blueprint "def:fixed-feature-flow"
  (statement := /-- The fixed-feature gradient flow with weight decay $\lambda\ge0$ and no noise
    is $\dot\gamma_t=-S_N^*(S_N\gamma_t-y)-\lambda\gamma_t$, $\gamma_{t=0}=\gamma_0$
    \eqref{eq:fixed-feature-flow}. -/)]
def IsFixedFeatureFlow (lam : ℝ) (y : EuclideanSpace ℝ (Fin N))
    (γ : ℝ → EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ t, HasDerivAt γ (-(adjE Φ x z (synthE Φ x z (γ t) - y)) - lam • γ t) t

/-- `B + λ` as a continuous linear map on `ℝ^M`. -/
noncomputable def flowClm (lam : ℝ) : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap (gramE Φ x z + lam • LinearMap.id)

/-- Unfolding `flowClm`. -/
theorem flowClm_apply (lam : ℝ) (γ : EuclideanSpace ℝ (Fin M)) :
    flowClm Φ x z lam γ = gramE Φ x z γ + lam • γ := by
  simp [flowClm]

end Flow

/-! ## The ridge solution -/

section Endpoints

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- `B + λ` is injective on `ℝ^M` for `λ > 0`. -/
theorem gramE_add_smul_id_injective {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (gramE Φ x z + lam • (LinearMap.id :
      EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hu
  have h1 := congrArg (fun v => inner ℝ u v) hu
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at h1
  have h2 := inner_gramE_nonneg (Φ := Φ) (x := x) (z := z) u
  have h3 : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)

/-- `(B + λ)⁻¹` for `λ > 0`, as a linear equivalence. -/
noncomputable def ridgeResolvent {lam : ℝ} (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin M) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearEquiv.ofBijective _ ⟨gramE_add_smul_id_injective Φ x z hlam,
    LinearMap.injective_iff_surjective.mp (gramE_add_smul_id_injective Φ x z hlam)⟩

/-- The ridge solution `γ_λ = (B + λ)⁻¹ S_N* y` (`λ > 0`). -/
@[blueprint "def:ridge-solution"
  (statement := /-- For $\lambda>0$, $\gamma_\lambda:=(B+\lambda)^{-1}S_N^*y$, where
    $B=S_N^*S_N$. -/)]
noncomputable def ridgeSolution {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin M) :=
  (ridgeResolvent Φ x z hlam).symm (adjE Φ x z y)

end Endpoints

/-! ## The projection onto the null space -/

section Random

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (z : Fin M → Z)

/-- The matrix entries `P_{ij} = (P e_j)_i` of the orthogonal projection onto `ker S_N`. -/
noncomputable def kerProjMatrix (i j : Fin M) : ℝ :=
  (LinearMap.ker (synthE Φ x z)).starProjection (EuclideanSpace.single j 1) i

end Random

end LeanTends2Ridgelet
