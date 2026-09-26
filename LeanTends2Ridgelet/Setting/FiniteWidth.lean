import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature
import LeanTends2Ridgelet.Setting.Measures

/-!
# Finite-width and finite-sample objects

Section 2 (Notation) and Section 3 of the paper, in mean-field scaling: for `M` particles
`θ_ℓ = (a_ℓ, z_ℓ)` and a sample `(x_i, y_i)_{i ≤ N}`,

* the finite-width network `F_θ(x) = (1/M) ∑_ℓ a_ℓ φ_{z_ℓ}(x)` (`finiteRealization`);
* the finite-width objective `J_N(θ) = L_N(θ) + (1/M) ∑_ℓ U(θ_ℓ)` with
  `U(a, z) = λa²/2 + V(z)` (`finiteObjective`);
* the empirical inner product `⟪u, v⟫_N = (1/N) ∑_i u_i v_i` and norm (`empInner`, `empNorm`);
* the empirical analysis map `(S_N* r)(z) = (1/N) ∑_i φ_z(x_i) r_i` (`empAnalysis`);
* the empirical kernel operator `K_{N,ν}` on `ℝ^N` (`empKernel`);
* the fixed-feature synthesis `S_N : ℝ^M → ℝ^N`, `(S_N γ)_i = (1/M) ∑_ℓ γ_ℓ φ_{z_ℓ}(x_i)`
  (`fixedFeatureSynthesis`, Section 3.3);
* the residual `r_i = F_θ(x_i) − y_i` on the sample (`residual`, Section 3.2);
* the empirical kernel operator of the empirical hidden law `ν_M = (1/M) ∑ δ_{z_ℓ}`,
  `(K_{N,ν_M} h)_i = (1/M) ∑_ℓ φ_{z_ℓ}(x_i) ⟪φ_{z_ℓ}, h⟫_N` (`empKernel_particle`), which is
  positive semidefinite for `⟪·,·⟫_N`, so that `K_{N,ν_M} + λ` is bijective for `λ > 0`
  (`particleResolvent`);
* the velocity field `−M ∇J_N(θ)` of the gradient flow and its solutions
  (`gradientFlowField`, `IsGradientFlow`, on a hidden-parameter space that is a Hilbert space).

`finiteRealization Φ θ` parallels `OperatorRidgelet.Sampling.sampledNetwork` (a sampled
network `(V/N) ∑_j β(⟪a_j, x⟫ + c_j) h(θ_j)`), with the abstract feature `Φ` in place of the
ridge activation and the amplitudes `a_ℓ` as outer weights.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The finite-width network `F_θ(x) = (1/M) ∑_ℓ a_ℓ φ_{z_ℓ}(x)` of the particles
`θ_ℓ = (a_ℓ, z_ℓ)` (mean-field scaling). -/
@[blueprint "def:finite-realization"
  (statement := /-- For particles $\theta=(\theta_\ell)_{\ell=1}^M$, $\theta_\ell=(a_\ell,z_\ell)$,
    the \emph{finite-width network} (mean-field scaling) is
    $F_\theta(x):=\frac1M\sum_{\ell=1}^Ma_\ell\varphi_{z_\ell}(x)$. -/)]
noncomputable def finiteRealization (Φ : Feature X Z) {M : ℕ} (θ : Fin M → ℝ × Z) : X → ℝ :=
  fun x => (1 / M) * ∑ ℓ, (θ ℓ).1 * Φ (θ ℓ).2 x

/-- The finite-width objective `J_N(θ) = (1/2N) ∑_i (F_θ(x_i) − y_i)² + (1/M) ∑_ℓ U(θ_ℓ)` with
`U(a, z) = λa²/2 + V(z)`. -/
@[blueprint "def:finite-objective"
  (statement := /-- For a sample $(x_i,y_i)_{i=1}^N$, $\lambda\ge0$ and a potential
    $V\colon Z\to\R$, the \emph{finite-width objective} is
    $J_N(\theta):=L_N(\theta)+\frac1M\sum_{\ell=1}^MU(\theta_\ell)$, where
    $L_N(\theta)=\frac1{2N}\sum_{i=1}^N(F_\theta(x_i)-y_i)^2$ and
    $U(a,z)=\frac\lambda2a^2+V(z)$. -/)]
noncomputable def finiteObjective (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ)
    (lam : ℝ) (V : Z → ℝ) (θ : Fin M → ℝ × Z) : ℝ :=
  (1 / (2 * N)) * ∑ i, (finiteRealization Φ θ (x i) - y i) ^ 2 +
    (1 / M) * ∑ ℓ, (lam / 2 * (θ ℓ).1 ^ 2 + V (θ ℓ).2)

/-- The empirical inner product `⟪u, v⟫_N = (1/N) ∑_i u_i v_i` on `ℝ^N`. -/
@[blueprint "def:empirical-inner"
  (statement := /-- The \emph{empirical inner product} on $\R^N$ is
    $\langle u,v\rangle_N:=\frac1N\sum_{i=1}^Nu_iv_i$, with norm
    $\|u\|_N:=\langle u,u\rangle_N^{1/2}$. -/)]
noncomputable def empInner {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  (1 / N) * ∑ i, u i * v i

/-- The empirical norm `‖u‖_N = ⟪u, u⟫_N^{1/2}`. -/
noncomputable def empNorm {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  Real.sqrt (empInner u u)

/-- The empirical inner product is additive in its second argument. -/
theorem empInner_add_right {N : ℕ} (u v w : Fin N → ℝ) :
    empInner u (v + w) = empInner u v + empInner u w := by
  simp only [empInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The empirical inner product is homogeneous in its second argument. -/
theorem empInner_smul_right {N : ℕ} (c : ℝ) (u v : Fin N → ℝ) :
    empInner u (c • v) = c * empInner u v := by
  simp only [empInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The empirical inner product as a sum of multiples of the first argument. -/
theorem empInner_eq_sum {N : ℕ} (u v : Fin N → ℝ) :
    empInner u v = ∑ i, (1 / N * v i) * u i := by
  simp only [empInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The empirical analysis map `(S_N* r)(z) = (1/N) ∑_i φ_z(x_i) r_i = ⟪φ_z, r⟫_N` for
`r ∈ ℝ^N`; it does not depend on the hidden law `ν`. -/
@[blueprint "def:empirical-analysis"
  (statement := /-- For $r\in\R^N$ the \emph{empirical analysis map} is
    $(S_N^*r)(z):=\frac1N\sum_{i=1}^N\varphi_z(x_i)r_i=\langle\varphi_z,r\rangle_N$
    (independent of $\nu$). -/)]
noncomputable def empAnalysis (Φ : Feature X Z) {N : ℕ} (x : Fin N → X) (r : Fin N → ℝ) :
    Z → ℝ :=
  fun z => (1 / N) * ∑ i, Φ z (x i) * r i

section EmpKernel

variable (Φ : Feature X Z) {N : ℕ} (x : Fin N → X) {ν : Measure Z} [IsFiniteMeasure ν]

/-- A constant multiple of a feature is integrable over a finite measure. -/
theorem integrable_const_mul_feature (c : ℝ) (x₀ : X) :
    Integrable (fun z => c * Φ z x₀) ν :=
  (integrable_const c).mul_bdd (c := 1) (Φ.measurable_swap x₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => Φ.norm_apply_le_one z x₀)

/-- The integrand of the empirical kernel operator is integrable over a finite measure. -/
theorem integrable_empKernel_integrand (i : Fin N) (h : Fin N → ℝ) :
    Integrable (fun z => Φ z (x i) * empInner (fun j => Φ z (x j)) h) ν := by
  have hsum : Integrable (fun z => ∑ j, (1 / N * h j) * Φ z (x j)) ν :=
    integrable_finsetSum _ fun j _ => integrable_const_mul_feature Φ (1 / N * h j) (x j)
  have h2 := hsum.bdd_mul (c := 1) (Φ.measurable_swap (x i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => Φ.norm_apply_le_one z (x i))
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [empInner_eq_sum]

/-- The empirical kernel operator `K_{N,ν}` on `(ℝ^N, ⟪·,·⟫_N)`,
`(K_{N,ν} h)_i = ∫ φ_z(x_i) ⟪φ_z, h⟫_N ν(dz)`, as a linear map (the hidden law `ν` is taken
finite so that the integral is linear in `h`).  For the empirical hidden law
`ν_M = (1/M) ∑_ℓ δ_{z_ℓ}` it is `(1/M) ∑_ℓ φ_{z_ℓ}(x_i) ⟪φ_{z_ℓ}, h⟫_N` (a later theorem). -/
@[blueprint "def:empirical-kernel"
  (statement := /-- For a finite measure $\nu$ on $Z$ (in the paper $\nu\in\calP(Z)$) the
    \emph{empirical kernel operator} $K_{N,\nu}$ on $(\R^N,\langle\cdot,\cdot\rangle_N)$ is
    $(K_{N,\nu}h)_i:=\int_Z\varphi_z(x_i)\langle\varphi_z,h\rangle_N\,\nu(\dd z)$; for
    $\nu_M=\frac1M\sum_\ell\delta_{z_\ell}$,
    $(K_{N,\nu_M}h)_i=\frac1M\sum_\ell\varphi_{z_\ell}(x_i)\langle\varphi_{z_\ell},h\rangle_N$. -/)]
noncomputable def empKernel (ν : Measure Z) [IsFiniteMeasure ν] :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun h i := ∫ z, Φ z (x i) * empInner (fun j => Φ z (x j)) h ∂ν
  map_add' h h' := by
    funext i
    simp only [Pi.add_apply, empInner_add_right, mul_add]
    exact integral_add (integrable_empKernel_integrand Φ x i h)
      (integrable_empKernel_integrand Φ x i h')
  map_smul' c h := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, empInner_smul_right, mul_left_comm]
    exact integral_const_mul c _

/-- Unfolding `empKernel`. -/
theorem empKernel_apply (ν : Measure Z) [IsFiniteMeasure ν] (h : Fin N → ℝ) (i : Fin N) :
    empKernel Φ x ν h i = ∫ z, Φ z (x i) * empInner (fun j => Φ z (x j)) h ∂ν := rfl

end EmpKernel

/-- The fixed-feature synthesis operator `S_N : (ℝ^M, ⟪·,·⟫_M) → (ℝ^N, ⟪·,·⟫_N)`,
`(S_N γ)_i = (1/M) ∑_ℓ γ_ℓ φ_{z_ℓ}(x_i)`, for frozen hidden parameters `z_ℓ` (Section 3.3). -/
@[blueprint "def:fixed-feature-synthesis"
  (statement := /-- For fixed hidden parameters $z_1,\dots,z_M\in Z$ and the sample
    $(x_i)_{i=1}^N$, the \emph{fixed-feature synthesis operator} is
    $S_N\colon(\R^M,\langle\cdot,\cdot\rangle_M)\to(\R^N,\langle\cdot,\cdot\rangle_N)$,
    $(S_N\gamma)_i:=\frac1M\sum_{\ell=1}^M\gamma_\ell\varphi_{z_\ell}(x_i)$, with adjoint
    $(S_N^*r)_\ell=\frac1N\sum_i\varphi_{z_\ell}(x_i)r_i=(S_N^*r)(z_\ell)$. -/)]
noncomputable def fixedFeatureSynthesis (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X)
    (z : Fin M → Z) : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun γ i := (1 / M) * ∑ ℓ, γ ℓ * Φ (z ℓ) (x i)
  map_add' γ γ' := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c γ := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- Unfolding `fixedFeatureSynthesis`. -/
theorem fixedFeatureSynthesis_apply (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X)
    (z : Fin M → Z) (γ : Fin M → ℝ) (i : Fin N) :
    fixedFeatureSynthesis Φ x z γ i = (1 / M) * ∑ ℓ, γ ℓ * Φ (z ℓ) (x i) := rfl

/-! ### Auxiliary sums and the empirical inner product -/

/-- Exchanging two finite sums with constants:
`c ∑_i a_i (d ∑_ℓ T_{iℓ}) = d ∑_ℓ c ∑_i a_i T_{iℓ}`. -/
theorem mul_sum_mul_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (c d : ℝ) (a : ι → ℝ)
    (T : ι → κ → ℝ) :
    c * ∑ i, a i * (d * ∑ ℓ, T i ℓ) = d * ∑ ℓ, c * ∑ i, a i * T i ℓ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => by ring

/-- The empirical inner product is odd in its second argument. -/
theorem empInner_neg_right {N : ℕ} (u v : Fin N → ℝ) : empInner u (-v) = -empInner u v := by
  simp only [empInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- `⟪u, u⟫_N ≥ 0`. -/
theorem empInner_self_nonneg {N : ℕ} (u : Fin N → ℝ) : 0 ≤ empInner u u := by
  unfold empInner
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))

/-- `⟪u, u⟫_N = 0` forces `u = 0`. -/
theorem eq_zero_of_empInner_self_eq_zero {N : ℕ} {u : Fin N → ℝ} (h : empInner u u = 0) :
    u = 0 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact funext fun i => Fin.elim0 i
  have hN' : (1 / (N : ℝ)) ≠ 0 := by positivity
  unfold empInner at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hN'
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h0
  exact funext fun i => mul_self_eq_zero.mp (this i (Finset.mem_univ i))

/-- `‖u‖_N² = ⟪u, u⟫_N`. -/
theorem empNorm_sq {N : ℕ} (u : Fin N → ℝ) : empNorm u ^ 2 = empInner u u :=
  Real.sq_sqrt (empInner_self_nonneg u)

section Residual

variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ)

/-- The residual `r_i = F_θ(x_i) − y_i` of the finite-width network on the sample. -/
@[blueprint "def:residual"
  (statement := /-- For particles $\theta\in\Theta^M$ and the sample $(x_i,y_i)_{i=1}^N$ the
    \emph{residual} is $r_i:=F_\theta(x_i)-y_i$, $r=(r_i)_i\in\R^N$. -/)]
noncomputable def residual (θ : Fin M → ℝ × Z) : Fin N → ℝ :=
  fun i => finiteRealization Φ θ (x i) - y i

/-- Unfolding `residual`. -/
theorem residual_apply (θ : Fin M → ℝ × Z) (i : Fin N) :
    residual Φ x y θ i = finiteRealization Φ θ (x i) - y i := rfl

/-- `(S_N* r)(z) = ⟪φ_z, r⟫_N`. -/
theorem empAnalysis_eq_empInner (r : Fin N → ℝ) (z : Z) :
    empAnalysis Φ x r z = empInner (fun j => Φ z (x j)) r := rfl

/-- The empirical analysis map is homogeneous in `r`. -/
theorem empAnalysis_smul (c : ℝ) (r : Fin N → ℝ) (z : Z) :
    empAnalysis Φ x (c • r) z = c * empAnalysis Φ x r z := by
  rw [empAnalysis_eq_empInner, empAnalysis_eq_empInner, empInner_smul_right]

/-- The empirical analysis map is odd in `r`. -/
theorem empAnalysis_neg (r : Fin N → ℝ) (z : Z) :
    empAnalysis Φ x (-r) z = -empAnalysis Φ x r z := by
  rw [empAnalysis_eq_empInner, empAnalysis_eq_empInner, empInner_neg_right]

end Residual

/-! ### The empirical kernel operator of the empirical hidden law -/

section EmpKernelParticle

variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X)

/-- The integrand of the empirical kernel operator is measurable in the hidden parameter. -/
theorem measurable_empKernel_integrand (i : Fin N) (h : Fin N → ℝ) :
    Measurable fun z => Φ z (x i) * empInner (fun j => Φ z (x j)) h := by
  refine (Φ.measurable_swap (x i)).mul ?_
  unfold empInner
  exact (Finset.measurable_sum _ fun j _ => (Φ.measurable_swap (x j)).mul_const _).const_mul _

/-- The empirical kernel operator of the empirical hidden law `ν_M = (1/M) ∑_ℓ δ_{z_ℓ}` is the
finite sum `(K_{N,ν_M} h)_i = (1/M) ∑_ℓ φ_{z_ℓ}(x_i) ⟪φ_{z_ℓ}, h⟫_N`. -/
@[blueprint "lem:empKernel-particle"
  (statement := /-- For $\theta\in\Theta^M$ with hidden empirical law
    $\nu_M=\frac1M\sum_\ell\delta_{z_\ell}$ and $h\in\R^N$,
    $(K_{N,\nu_M}h)_i=\frac1M\sum_{\ell=1}^M\varphi_{z_\ell}(x_i)
    \langle\varphi_{z_\ell},h\rangle_N$. -/)]
theorem empKernel_particle (θ : Fin M → ℝ × Z) (h : Fin N → ℝ) (i : Fin N) :
    empKernel Φ x (hiddenMarginal (particleMeasure θ)) h i =
      (1 / M) * ∑ ℓ, Φ (θ ℓ).2 (x i) * empInner (fun j => Φ (θ ℓ).2 (x j)) h := by
  have hg := (measurable_empKernel_integrand Φ x i h).stronglyMeasurable
  rw [empKernel_apply, hiddenMarginal, integral_map measurable_snd.aemeasurable
    hg.aestronglyMeasurable]
  exact integral_particleMeasure
    (f := fun p : ℝ × Z => Φ p.2 (x i) * empInner (fun j => Φ p.2 (x j)) h)
    (hg.comp_measurable measurable_snd) θ

/-- `⟪h, K_{N,ν_M} h⟫_N = (1/M) ∑_ℓ ⟪φ_{z_ℓ}, h⟫_N²`. -/
theorem empInner_empKernel_particle (θ : Fin M → ℝ × Z) (h : Fin N → ℝ) :
    empInner h (empKernel Φ x (hiddenMarginal (particleMeasure θ)) h) =
      (1 / M) * ∑ ℓ, empInner (fun j => Φ (θ ℓ).2 (x j)) h ^ 2 := by
  have e : empInner h (empKernel Φ x (hiddenMarginal (particleMeasure θ)) h) =
      (1 / (N : ℝ)) * ∑ i, h i * ((1 / (M : ℝ)) * ∑ ℓ, Φ (θ ℓ).2 (x i) *
        empInner (fun j => Φ (θ ℓ).2 (x j)) h) := by
    unfold empInner
    simp only [empKernel_particle]
    rfl
  rw [e, mul_sum_mul_sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have : (1 / (N : ℝ)) * ∑ i, h i * (Φ (θ ℓ).2 (x i) * empInner (fun j => Φ (θ ℓ).2 (x j)) h) =
      empInner (fun j => Φ (θ ℓ).2 (x j)) h * ((1 / (N : ℝ)) * ∑ i, Φ (θ ℓ).2 (x i) * h i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, sq]
  rfl

/-- The empirical kernel operator of the empirical hidden law is positive semidefinite for
`⟪·,·⟫_N`. -/
theorem empInner_empKernel_particle_nonneg (θ : Fin M → ℝ × Z) (h : Fin N → ℝ) :
    0 ≤ empInner h (empKernel Φ x (hiddenMarginal (particleMeasure θ)) h) := by
  rw [empInner_empKernel_particle]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => sq_nonneg _)

/-- For a linear map `K` that is positive semidefinite for `⟪·,·⟫_N` and `λ > 0`, `K + λ` is
injective on `ℝ^N`. -/
theorem injective_add_smul_id_of_empInner_nonneg {lam : ℝ} (hlam : 0 < lam)
    {K : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)} (hK : ∀ h, 0 ≤ empInner h (K h)) :
    Function.Injective (K + lam • (LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hh
  have h1 : K h = -(lam • h) := eq_neg_of_add_eq_zero_left hh
  have h2 := hK h
  rw [h1, empInner_neg_right, empInner_smul_right] at h2
  have h3 := empInner_self_nonneg h
  exact eq_zero_of_empInner_self_eq_zero (by nlinarith)

/-- `K_{N,ν_M} + λ` is injective for `λ > 0`. -/
@[blueprint "lem:empKernel-particle-injective"
  (statement := /-- For $\lambda>0$ the operator $K_{N,\nu_M}+\lambda$ is injective (hence
    bijective) on $\R^N$, since $K_{N,\nu_M}$ is symmetric positive semidefinite for
    $\langle\cdot,\cdot\rangle_N$. -/)]
theorem empKernel_particle_add_smul_id_injective {lam : ℝ} (hlam : 0 < lam)
    (θ : Fin M → ℝ × Z) :
    Function.Injective (empKernel Φ x (hiddenMarginal (particleMeasure θ)) +
      lam • (LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) :=
  injective_add_smul_id_of_empInner_nonneg hlam (empInner_empKernel_particle_nonneg Φ x θ)

/-- The resolvent `(K_{N,ν_M} + λ)` of the empirical kernel operator of the empirical hidden
law, as a linear equivalence of `ℝ^N` (`λ > 0`); its inverse is `(K_{N,ν_M} + λ)⁻¹`. -/
@[blueprint "def:particle-resolvent"
  (statement := /-- For $\lambda>0$, $K_{N,\nu_M}+\lambda\colon\R^N\to\R^N$ is a linear
    bijection; $(K_{N,\nu_M}+\lambda)^{-1}$ denotes its inverse. -/)]
noncomputable def particleResolvent {lam : ℝ} (hlam : 0 < lam) (θ : Fin M → ℝ × Z) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  LinearEquiv.ofBijective (empKernel Φ x (hiddenMarginal (particleMeasure θ)) +
      lam • (LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)))
    ⟨empKernel_particle_add_smul_id_injective Φ x hlam θ,
      LinearMap.injective_iff_surjective.mp (empKernel_particle_add_smul_id_injective Φ x hlam θ)⟩

/-- `(K + λ)(K + λ)⁻¹ y = y`, spelled out. -/
theorem particleResolvent_symm_spec {lam : ℝ} (hlam : 0 < lam) (θ : Fin M → ℝ × Z)
    (y : Fin N → ℝ) :
    empKernel Φ x (hiddenMarginal (particleMeasure θ)) ((particleResolvent Φ x hlam θ).symm y) +
      lam • (particleResolvent Φ x hlam θ).symm y = y := by
  exact (particleResolvent Φ x hlam θ).apply_symm_apply y

end EmpKernelParticle

/-! ### The gradient flow of the finite-width objective -/

section GradientFlowField

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable (Φ : Feature X Z) {M N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) (lam : ℝ) (V : Z → ℝ)

/-- The velocity field `−M ∇J_N(θ)` of the gradient flow, componentwise
`ȧ_ℓ = −[(S_N* r)(z_ℓ) + λ a_ℓ]`, `ż_ℓ = −[a_ℓ ∇_z(S_N* r)(z_ℓ) + ∇V(z_ℓ)]`. -/
@[blueprint "def:gradient-flow-field"
  (statement := /-- The vector field of the gradient flow $\dot\theta=-M\nabla J_N(\theta)$ is,
    with $r=(F_\theta(x_i)-y_i)_i$,
    $\theta\mapsto\bigl(-[(S_N^*r)(z_\ell)+\lambda a_\ell],\,
    -[a_\ell\nabla_z(S_N^*r)(z_\ell)+\nabla V(z_\ell)]\bigr)_{\ell=1}^M$. -/)]
noncomputable def gradientFlowField (θ : Fin M → ℝ × Z) : Fin M → ℝ × Z :=
  fun ℓ => (-(empAnalysis Φ x (residual Φ x y θ) (θ ℓ).2 + lam * (θ ℓ).1),
    -((θ ℓ).1 • gradient (empAnalysis Φ x (residual Φ x y θ)) (θ ℓ).2 + gradient V (θ ℓ).2))

/-- A solution of the gradient flow `θ̇_t = −M ∇J_N(θ_t)` on `[0, ∞)`. -/
@[blueprint "def:gradient-flow"
  (statement := /-- A curve $\theta\colon[0,\infty)\to\Theta^M$ is a solution of the gradient
    flow \eqref{eq:gradient-flow}, $\dot\theta_t=-M\nabla J_N(\theta_t)$, if it is
    differentiable on $[0,\infty)$ with
    $\dot a_\ell=-[(S_N^*r_t)(z_\ell)+\lambda a_\ell]$ and
    $\dot z_\ell=-[a_\ell\nabla_z(S_N^*r_t)(z_\ell)+\nabla V(z_\ell)]$. -/)]
def IsGradientFlow (θ : ℝ → Fin M → ℝ × Z) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (gradientFlowField Φ x y lam V (θ t)) (Set.Ici 0) t

end GradientFlowField

end LeanTends2Ridgelet
