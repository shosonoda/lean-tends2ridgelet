import Mathlib
import Architect
import FoML.Defs
import LeanTends2Ridgelet.Setting.FiniteWidth
import LeanTends2Ridgelet.Setting.Sample

/-!
# Rademacher complexities

Section 5 of the paper (`def:rademacher`).  The Rademacher complexities are those of the
dependency FoML (lean-rademacher): for a function class `f : ι → 𝒳 → ℝ` indexed by `ι` and
points `S : Fin N → 𝒳`,

* `empiricalRademacherComplexity N f S = 2^{-N} ∑_σ sup_i |(1/N) ∑_k σ_k f_i(S_k)|`
  (the *absolute* convention),
* `empiricalRademacherComplexity_without_abs N f S = 2^{-N} ∑_σ sup_i (1/N) ∑_k σ_k f_i(S_k)`
  (the *one-sided* convention of the paper, "without absolute value"),
* `rademacherComplexity N f μ X = 𝔼_{ω ∼ μ^{⊗N}} empiricalRademacherComplexity N f (X ∘ ω)`.

The paper defines `\hatRad_N` without absolute value and notes that for a class `𝒢 = −𝒢` the two
conventions agree.  The feature class `Φ = {φ_z : z ∈ Z}` of the paper is closed under negation
(`φ_{(−w,−b)} = −φ_{(w,b)}` for `tanh`), and FoML's
`empiricalRademacherComplexity_eq_without_abs_of_neg_closed` gives the agreement.  We *define*
`\hatRad_N(Φ)` with the absolute value (`featureRademacher`), which is the quantity that enters
the bounds of the paper (`sup_z |(1/N)∑_i σ_i φ_z(x_i)|` in the proof of
`lem:uniform-deviation`); for a general feature map it dominates the one-sided version, so all
bounds stated with it remain valid.

This module contains definitions only (thin wrappers around FoML), so that the statements of
Section 5 can be written importing definitions alone, together with two elementary facts about
the empirical inner product of `Setting/FiniteWidth.lean` used by the theorem modules of
Section 5 (`abs_empInner_le`, Cauchy–Schwarz, and `empNorm_sub_comm`).

The last part collects the auxiliary definitions of the proof of `lem:uniform-deviation`
(`SampleThreshold/UniformDeviation.lean`): the clipped loss class and the clipped deviations,
the countable subclass `𝒫_B⁰`, the reweighted law `ρ̃`, the auxiliary measure of the Maurey
sampling argument, the discrepancy of two particle measures and the residual class of
`lem:GN`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal

section General

variable {ι 𝒳 Ω : Type*} [MeasurableSpace Ω]

/-- The empirical Rademacher complexity of the class `f : ι → 𝒳 → ℝ` on the points
`S : Fin N → 𝒳`, `\hatRad_N(f) = 𝔼_σ sup_i |(1/N) ∑_k σ_k f_i(S_k)|` (absolute convention;
FoML's `empiricalRademacherComplexity`). -/
@[blueprint "def:rademacher-empirical"
  (statement := /-- For a class $\mathcal G=\{g_i:i\in\iota\}$ of functions on $\Xi$ and points
    $\xi_1,\dots,\xi_N\in\Xi$, with i.i.d.\ Rademacher signs $\sigma_k\in\{\pm1\}$, the
    \emph{empirical Rademacher complexity} is
    $\hatRad_N(\mathcal G):=\E_\sigma\sup_{i}\bigl|\tfrac1N\sum_{k=1}^N\sigma_kg_i(\xi_k)\bigr|$
    (absolute convention, FoML's `empiricalRademacherComplexity`); the one-sided version
    $\E_\sigma\sup_i\frac1N\sum_k\sigma_kg_i(\xi_k)$ of the paper is
    `empiricalRademacherOneSided`. For $\mathcal G=-\mathcal G$ the two agree. -/)]
noncomputable abbrev empiricalRademacher (N : ℕ) (f : ι → 𝒳 → ℝ) (S : Fin N → 𝒳) : ℝ :=
  empiricalRademacherComplexity N f S

/-- The one-sided empirical Rademacher complexity
`𝔼_σ sup_i (1/N) ∑_k σ_k f_i(S_k)` (the convention of the paper, FoML's
`empiricalRademacherComplexity_without_abs`). -/
@[blueprint "def:rademacher-empirical-one-sided"
  (statement := /-- The one-sided empirical Rademacher complexity
    $\E_\sigma\sup_i\frac1N\sum_{k=1}^N\sigma_kg_i(\xi_k)$ (without absolute value), FoML's
    `empiricalRademacherComplexity\_without\_abs`. -/)]
noncomputable abbrev empiricalRademacherOneSided (N : ℕ) (f : ι → 𝒳 → ℝ) (S : Fin N → 𝒳) :
    ℝ :=
  empiricalRademacherComplexity_without_abs N f S

/-- The (expected) Rademacher complexity `\Rad_N(f) = 𝔼 \hatRad_N(f)` for `N` i.i.d. points
`X(ω_k)`, `ω_k ∼ μ` (FoML's `rademacherComplexity`). -/
@[blueprint "def:rademacher"
  (statement := /-- The \emph{Rademacher complexity} is the expectation of the empirical one
    over $N$ i.i.d.\ points, $\Rad_N(\mathcal G):=\E\,\hatRad_N(\mathcal G)$ (FoML's
    `rademacherComplexity`). -/)]
noncomputable abbrev rademacher (N : ℕ) (f : ι → 𝒳 → ℝ) (μ : Measure Ω) (X : Ω → 𝒳) : ℝ :=
  rademacherComplexity N f μ X

end General

/-! ### Elementary facts about the empirical inner product -/

section EmpInner

/-- The Cauchy–Schwarz inequality for the empirical inner product,
`|⟪u, v⟫_N| ≤ ‖u‖_N ‖v‖_N`. -/
theorem abs_empInner_le {N : ℕ} (u v : Fin N → ℝ) : |empInner u v| ≤ empNorm u * empNorm v := by
  simp only [empInner, empNorm]
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have huu : 0 ≤ ∑ i, u i * u i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hvv : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.sqrt_mul (mul_nonneg hN huu)]
  refine Real.abs_le_sqrt ?_
  calc (1 / N * ∑ i, u i * v i) ^ 2 = (1 / N) * (1 / N) * (∑ i, u i * v i) ^ 2 := by ring
    _ ≤ (1 / N) * (1 / N) * ((∑ i, u i ^ 2) * ∑ i, v i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / N * ∑ i, u i * u i) * (1 / N * ∑ i, v i * v i) := by
        simp only [sq]
        ring

/-- The empirical norm is symmetric under exchanging the two vectors. -/
theorem empNorm_sub_comm {N : ℕ} (u v : Fin N → ℝ) :
    empNorm (fun i => u i - v i) = empNorm (fun i => v i - u i) := by
  unfold empNorm empInner
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end EmpInner

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The feature class `Φ = {φ_z : z ∈ Z}` of a feature map, as a function class indexed by
`Z`. -/
@[blueprint "def:feature-class"
  (statement := /-- The \emph{feature class} of a feature map $\varphi$ is
    $\Phi:=\{\varphi_z:z\in Z\}$, a class of functions on $\calX$ indexed by $Z$. -/)]
def featureClass (Φ : Feature X Z) : Z → X → ℝ := Φ.φ

@[simp] theorem featureClass_apply (Φ : Feature X Z) (z : Z) (x : X) :
    featureClass Φ z x = Φ z x := rfl

/-- The empirical Rademacher complexity of the feature class on the points `x : Fin N → X`,
`\hatRad_N(Φ) = 𝔼_σ sup_z |(1/N) ∑_k σ_k φ_z(x_k)|`. -/
@[blueprint "def:feature-rademacher"
  (statement := /-- For points $x_1,\dots,x_N\in\calX$,
    $\hatRad_N(\Phi):=\E_\sigma\sup_{z\in Z}\bigl|\tfrac1N\sum_{k=1}^N\sigma_k\varphi_z(x_k)\bigr|$.
    For $\Phi=-\Phi$ (as for $\tanh$) this is the one-sided complexity of the paper. -/)]
noncomputable abbrev featureRademacher (Φ : Feature X Z) (N : ℕ) (x : Fin N → X) : ℝ :=
  empiricalRademacherComplexity N Φ.φ x

/-- The Rademacher complexity `\Rad_N(Φ) = 𝔼 \hatRad_N(Φ)` of the feature class for the inputs
of an i.i.d. sample `(x_k, y_k) ∼ Q`: the expectation of `featureRademacher Φ N x` over
`ω ∼ Q^{⊗N}`, `x_k = (ω_k).1`. -/
@[blueprint "def:feature-rademacher-expected"
  (statement := /-- For the law $Q$ of $(X,Y)$, $\Rad_N(\Phi):=\E\,\hatRad_N(\Phi)$, the
    expectation over the inputs $x_1,\dots,x_N$ of an i.i.d.\ sample of size $N$ from $Q$. -/)]
noncomputable abbrev expectedFeatureRademacher (Φ : Feature X Z) (N : ℕ) (Q : Measure (X × ℝ)) :
    ℝ :=
  rademacherComplexity N Φ.φ Q Prod.fst

/-- Unfolding `expectedFeatureRademacher` as an integral over the sample law. -/
theorem expectedFeatureRademacher_eq (Φ : Feature X Z) (N : ℕ) (Q : Measure (X × ℝ))
    [SigmaFinite Q] :
    expectedFeatureRademacher Φ N Q =
      ∫ ω, featureRademacher Φ N (fun k => (ω k).1) ∂sampleLaw N Q := rfl

/-- The product class `Ψ = {φ_z φ_{z'} : z, z' ∈ Z}` of a feature map, indexed by `Z × Z`
(Section 5.3 of the paper). -/
@[blueprint "def:product-class"
  (statement := /-- The \emph{product class} of the feature map is
    $\Psi:=\{\varphi_z\varphi_{z'}:z,z'\in Z\}$, indexed by $Z\times Z$; its members are bounded
    by one. -/)]
def productClass (Φ : Feature X Z) : Z × Z → X → ℝ := fun p x => Φ p.1 x * Φ p.2 x

@[simp] theorem productClass_apply (Φ : Feature X Z) (p : Z × Z) (x : X) :
    productClass Φ p x = Φ p.1 x * Φ p.2 x := rfl

/-- The empirical Rademacher complexity `\hatRad_N(Ψ)` of the product class on the points
`x : Fin N → X`. -/
@[blueprint "def:product-rademacher"
  (statement := /-- $\hatRad_N(\Psi):=\E_\sigma\sup_{z,z'\in Z}
    \bigl|\tfrac1N\sum_{k=1}^N\sigma_k\varphi_z(x_k)\varphi_{z'}(x_k)\bigr|$, and
    $\Rad_N(\Psi):=\E\,\hatRad_N(\Psi)$ over the inputs of an i.i.d.\ sample from $Q$. -/)]
noncomputable abbrev productRademacher (Φ : Feature X Z) (N : ℕ) (x : Fin N → X) : ℝ :=
  empiricalRademacherComplexity N (productClass Φ) x

/-- The Rademacher complexity `\Rad_N(Ψ) = 𝔼 \hatRad_N(Ψ)` of the product class over the inputs
of an i.i.d. sample from `Q`. -/
@[blueprint "def:product-rademacher-expected"
  (statement := /-- $\Rad_N(\Psi):=\E\,\hatRad_N(\Psi)$, the expectation over the inputs
    $x_1,\dots,x_N$ of an i.i.d.\ sample of size $N$ from $Q$. -/)]
noncomputable abbrev expectedProductRademacher (Φ : Feature X Z) (N : ℕ)
    (Q : Measure (X × ℝ)) : ℝ :=
  rademacherComplexity N (productClass Φ) Q Prod.fst

/-- The class of `B`-bounded particle measures `𝒫_B = {ρ ∈ 𝒫(Θ) : ∫ |a| dρ ≤ B}` (with the
integrability of `a` made explicit, since the Bochner integral of a non-integrable function
is `0`). -/
@[blueprint "def:PB"
  (statement := /-- For $B\ge0$, $\calP_B:=\{\rho\in\calP(\Theta):\int|a|\,\rho(\dd a\dd z)\le B\}$
    (the integrability of $a$ is part of the definition). -/)]
def PB (B : ℝ) : Set (Measure (ℝ × Z)) :=
  {ρ | IsProbabilityMeasure ρ ∧ Integrable (fun θ : ℝ × Z => θ.1) ρ ∧ ∫ θ, |θ.1| ∂ρ ≤ B}

/-! ### The uniform deviations of Section 5 -/

/-- The one-sided uniform deviation `G₊(ω) = sup_{ρ ∈ 𝒫_B} (L̃(ρ) − L_N(ρ))` of the sample
`ω`. -/
@[blueprint "def:uniform-deviation-plus"
  (statement := /-- For a sample $\omega=(x_i,y_i)_{i=1}^N$,
    $G_+(\omega):=\sup_{\rho\in\calP_B}\bigl(\tilde L(\rho)-L_N(\rho)\bigr)$. -/)]
noncomputable def uniformDevPlus (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B : ℝ) {N : ℕ}
    (ω : Fin N → X × ℝ) : ℝ :=
  ⨆ ρ : PB (Z := Z) B, (tildeRisk Φ Q ρ - sampleRisk Φ ω ρ)

/-- The one-sided uniform deviation `G₋(ω) = sup_{ρ ∈ 𝒫_B} (L_N(ρ) − L̃(ρ))`. -/
@[blueprint "def:uniform-deviation-minus"
  (statement := /-- $G_-(\omega):=\sup_{\rho\in\calP_B}\bigl(L_N(\rho)-\tilde L(\rho)\bigr)$. -/)]
noncomputable def uniformDevMinus (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B : ℝ) {N : ℕ}
    (ω : Fin N → X × ℝ) : ℝ :=
  ⨆ ρ : PB (Z := Z) B, (sampleRisk Φ ω ρ - tildeRisk Φ Q ρ)

/-- The uniform deviation `G(ω) = sup_{ρ ∈ 𝒫_B} |L_N(ρ) − L̃(ρ)|`. -/
@[blueprint "def:uniform-deviation"
  (statement := /-- $G(\omega):=\sup_{\rho\in\calP_B}|L_N(\rho)-\tilde L(\rho)|
    =\max(G_+,G_-)$. -/)]
noncomputable def uniformDev (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B : ℝ) {N : ℕ}
    (ω : Fin N → X × ℝ) : ℝ :=
  ⨆ ρ : PB (Z := Z) B, |sampleRisk Φ ω ρ - tildeRisk Φ Q ρ|

/-- The uniform deviation `G_N(ω) = sup_z |(P_N − P)(φ_z e)|` of the class `{φ_z e : z ∈ Z}`
for a bounded function `e` on `X × ℝ` (in the paper `e(x, y) = y − f(x)`). -/
@[blueprint "def:GN"
  (statement := /-- For $e\colon\calX\times\R\to\R$ (in the paper $e(x,y)=y-f(x)$),
    $G_N(\omega):=\sup_{z\in Z}\bigl|\tfrac1N\sum_{i=1}^N\varphi_z(x_i)e(x_i,y_i)
    -\E[\varphi_z(X)e(X,Y)]\bigr|$. -/)]
noncomputable def residualDev (Φ : Feature X Z) (Q : Measure (X × ℝ)) (e : X × ℝ → ℝ) {N : ℕ}
    (ω : Fin N → X × ℝ) : ℝ :=
  ⨆ z : Z, |(N : ℝ)⁻¹ * ∑ k, Φ z (ω k).1 * e (ω k) - ∫ p, Φ z p.1 * e p ∂Q|

/-- The uniform deviation `H_N(ω) = sup_{z,z'} |(P_N − P)(φ_z φ_{z'})|` of the product class. -/
@[blueprint "def:HN"
  (statement := /-- $H_N(\omega):=\sup_{z,z'\in Z}\bigl|\tfrac1N\sum_{i=1}^N
    \varphi_z(x_i)\varphi_{z'}(x_i)-\E[\varphi_z(X)\varphi_{z'}(X)]\bigr|$. -/)]
noncomputable def productDev (Φ : Feature X Z) (Q : Measure (X × ℝ)) {N : ℕ}
    (ω : Fin N → X × ℝ) : ℝ :=
  ⨆ p : Z × Z, |(N : ℝ)⁻¹ * ∑ k, Φ p.1 (ω k).1 * Φ p.2 (ω k).1 - ∫ q, Φ p.1 q.1 * Φ p.2 q.1 ∂Q|


/-! ### Auxiliary definitions of the proof of `lem:uniform-deviation` -/

section Auxiliary

/-- Clipping to `[−Y, Y]`. -/
def clip (Y y : ℝ) : ℝ := max (-Y) (min Y y)

variable (Φ : Feature X Z)

/-- The clipped quadratic loss `ℓ̃_ρ(x, y) = ½ (F_ρ(x) − clip_{[−Ymax, Ymax]}(y))²`, the function
class to which FoML is applied.  It agrees with `½ (F_ρ(x) − y)²` for `|y| ≤ Ymax`. -/
noncomputable def lossClass (Ymax : ℝ) (ρ : Measure (ℝ × Z)) (p : X × ℝ) : ℝ :=
  (1 / 2) * (realization Φ ρ p.1 - clip Ymax p.2) ^ 2

/-- The clipped one-sided deviation `G̃₊(ω) = sup_ρ (Q ℓ̃_ρ − (1/N) ∑_k ℓ̃_ρ(ω_k))`. -/
noncomputable def cdevPlus (Q : Measure (X × ℝ)) (B Ymax : ℝ) {N : ℕ} (ω : Fin N → X × ℝ) :
    ℝ :=
  ⨆ ρ : PB (Z := Z) B,
    (∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k))

/-- The clipped one-sided deviation `G̃₋(ω) = sup_ρ ((1/N) ∑_k ℓ̃_ρ(ω_k) − Q ℓ̃_ρ)`. -/
noncomputable def cdevMinus (Q : Measure (X × ℝ)) (B Ymax : ℝ) {N : ℕ} (ω : Fin N → X × ℝ) :
    ℝ :=
  ⨆ ρ : PB (Z := Z) B,
    ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q)

/-- The clipped deviation `G̃(ω) = sup_ρ |(1/N) ∑_k ℓ̃_ρ(ω_k) − Q ℓ̃_ρ|`. -/
noncomputable def cdev (Q : Measure (X × ℝ)) (B Ymax : ℝ) {N : ℕ} (ω : Fin N → X × ℝ) : ℝ :=
  ⨆ ρ : PB (Z := Z) B,
    |(N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q|

/-- The sign of an amplitude, with `ampSign 0 = 1`: `|a| · ampSign a = a`. -/
noncomputable def ampSign (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

/-- The countable subclass `𝒫_B⁰ ⊆ 𝒫_B`: finitely supported measures
`(1/M) ∑_j δ_{(±q, z_j)}` with rational amplitude `q` and atoms `z_j` in the countable set
`Z₀`. -/
@[blueprint "def:PB0"
  (statement := /-- For a countable $Z_0\subseteq Z$,
    $\calP_B^0:=\bigl\{\tfrac1M\sum_{j=1}^M\delta_{(\epsilon_jq,z_j)}:M\ge1,\
    q\in\Q,\ \epsilon_j\in\{\pm1\},\ z_j\in Z_0\bigr\}\cap\calP_B$, a countable
    subclass of $\calP_B$. -/)]
def PB0 (B : ℝ) (Z₀ : Set Z) : Set (Measure (ℝ × Z)) :=
  Set.range (fun p : (Σ M : ℕ, ℚ × (Fin M → Bool) × (Fin M → Z₀)) =>
    particleMeasure fun j => ((p.2.1 : ℝ) * (if p.2.2.1 j then 1 else -1), (p.2.2.2 j : Z))) ∩
    PB B

/-- The reweighted law `ρ̃ = (|a|/B') ρ`, a probability measure when `B' = ∫ |a| dρ > 0`. -/
noncomputable def tilted (ρ : Measure (ℝ × Z)) (B' : ℝ) : Measure (ℝ × Z) :=
  ρ.withDensity fun θ => ((|θ.1| / B').toNNReal : ℝ≥0∞)

/-- The probability measure `(Q + ∑_k δ_{(x_k, 0)})/(N+1)` on `X × ℝ`, against which the
Monte Carlo error is measured (this controls both the `Q`-mean and the values at the sample
points at once). -/
noncomputable def auxMeasure (Q : Measure (X × ℝ)) {N : ℕ} (x : Fin N → X) : Measure (X × ℝ) :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • (Q + ∑ k, Measure.dirac (x k, (0 : ℝ)))

instance isProbabilityMeasure_auxMeasure (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {N : ℕ}
    (x : Fin N → X) : IsProbabilityMeasure (auxMeasure Q x) := by
  constructor
  unfold auxMeasure
  rw [Measure.smul_apply, Measure.add_apply, measure_univ, Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [add_comm (1 : ℝ≥0∞) (N : ℝ≥0∞), ← Nat.cast_add_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
    (ENNReal.natCast_ne_top _)

/-- The discrepancy `∫ |F_ρ − F_{ρ'}| dQ + ∑_k |F_ρ(x_k) − F_{ρ'}(x_k)|` of two particle
measures, the quantity that controls the deviation functionals. -/
noncomputable def discrepancy (Q : Measure (X × ℝ)) {N : ℕ} (x : Fin N → X)
    (ρ ρ' : Measure (ℝ × Z)) : ℝ :=
  ∫ p, |realization Φ ρ p.1 - realization Φ ρ' p.1| ∂Q +
    ∑ k, |realization Φ ρ (x k) - realization Φ ρ' (x k)|

/-- The class `{(x, y) ↦ φ_z(x) e(x, y) : z ∈ Z}` of `lem:GN`. -/
def residualClass (e : X × ℝ → ℝ) : Z → X × ℝ → ℝ := fun z p => Φ z p.1 * e p

end Auxiliary

end LeanTends2Ridgelet
