import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.Setting.FiniteWidth

/-!
# Samples, empirical features and the risk with labels

Section 5 (Setting) of the paper. The device that puts the empirical objects of the paper
($L_N$, $S_N^*$, $K_{N,\nu}$, $\mathcal F_N$) on the same footing as the population ones is to
regard the sample points as an *index space*: for a sample `x : Fin N → X` the feature
`Φ.sample x : Feature (Fin N) Z`, `(z, i) ↦ φ_z(x_i)`, together with the uniform probability
measure on `Fin N` (`uniformFin N`) and the label vector `y : Fin N → ℝ` reproduces
`(ℝ^N, ⟨·,·⟩_N)`, `S_N^*`, `K_{N,ν}` and `L_N` as instances of `analysis`, `kernelOp` and
`populationRisk`. All results of Sections 2–3 then apply verbatim to the empirical problem
(the paper's `lem:minimizer`(5)).

This module also fixes the data distribution `Q` on `X × ℝ` (law of `(X, Y)`), the risk with
labels `L̃(ρ) = ½ 𝔼(F_ρ(X) − Y)²`, the i.i.d. sample law `Q^{⊗N}` and the notion of regression
function `f = 𝔼[Y ∣ X]`, stated as an orthogonality relation.

The second half of the module is the dictionary `L²(uniformFin N) = (ℝ^N, ⟪·,·⟫_N)`
(`lem:sample-dictionary-*`, through the coercion `toLpFin`), the empirical residual
`r_{N,ρ} = F_ρ|_x − y` (`empResidual`), the free energy with labels `ℱ̃` (`tildeFreeEnergy`) and
the fact that `Q^{⊗N}` is a probability measure; these are the definitions (with the elementary
facts their well-formedness needs) on which the statements of Section 5 are built.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The empirical feature of a sample: the sample points as an index space,
`(Φ.sample x) z i = φ_z(x_i)`. -/
@[blueprint "def:sample-feature"
  (statement := /-- For a sample $x_1,\dots,x_N\in\calX$ the \emph{empirical feature} is the
    feature map $(z,i)\mapsto\varphi_z(x_i)$ on the index space $\{1,\dots,N\}$, so that
    $\Phi_z=(\varphi_z(x_i))_{i=1}^N\in\R^N$. -/)]
def Feature.sample (Φ : Feature X Z) {N : ℕ} (x : Fin N → X) : Feature (Fin N) Z where
  φ z i := Φ z (x i)
  measurable :=
    Φ.measurable.comp (measurable_fst.prodMk ((measurable_of_countable x).comp measurable_snd))
  abs_le_one z i := Φ.abs_le_one z (x i)

@[simp]
theorem Feature.sample_apply (Φ : Feature X Z) {N : ℕ} (x : Fin N → X) (z : Z) (i : Fin N) :
    Φ.sample x z i = Φ z (x i) := rfl

/-- The uniform probability measure on `Fin N`, `N ≠ 0`: integration against it is the
empirical mean `(1/N) ∑ᵢ`, so that `L²(uniformFin N) = (ℝ^N, ⟨·,·⟩_N)`. -/
@[blueprint "def:uniform-fin"
  (statement := /-- The uniform probability measure on $\{1,\dots,N\}$; the empirical inner
    product is $\langle u,v\rangle_N=\frac1N\sum_{i=1}^Nu_iv_i$ and
    $\|u\|_N^2=\langle u,u\rangle_N$. -/)]
noncomputable def uniformFin (N : ℕ) [NeZero N] : Measure (Fin N) :=
  (PMF.uniformOfFintype (Fin N)).toMeasure

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (uniformFin N) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- The risk with labels `L̃(ρ) = ½ 𝔼_Q (F_ρ(X) − Y)²` for the data distribution `Q` on
`X × ℝ`. -/
@[blueprint "def:risk-with-labels"
  (statement := /-- For the law $Q$ of $(X,Y)$ on $\calX\times\R$ the \emph{risk with labels}
    is $\tilde L(\rho):=\tfrac12\,\E\bigl(F_\rho(X)-Y\bigr)^2$. -/)]
noncomputable def tildeRisk (Φ : Feature X Z) (Q : Measure (X × ℝ)) (ρ : Measure (ℝ × Z)) :
    ℝ :=
  (1 / 2) * ∫ p, (realization Φ ρ p.1 - p.2) ^ 2 ∂Q

/-- The empirical risk of the sample `ω = ((x_i, y_i))_i`, `L_N(ρ) = (1/2N) ∑ᵢ (F_ρ(x_i) − y_i)²`,
as a function of the sample. -/
@[blueprint "def:sample-risk"
  (statement := /-- For a sample $\omega=(x_i,y_i)_{i=1}^N\in(\calX\times\R)^N$ the empirical
    risk is $L_N(\rho)=\frac1{2N}\sum_i(F_\rho(x_i)-y_i)^2$, a random functional of the
    sample. -/)]
noncomputable def sampleRisk (Φ : Feature X Z) {N : ℕ} (ω : Fin N → X × ℝ)
    (ρ : Measure (ℝ × Z)) : ℝ :=
  empiricalRisk Φ (fun i => (ω i).1) (fun i => (ω i).2) ρ

/-- The empirical free energy of the sample `ω`: `ℱ_N(ρ) = L_N(ρ) + β KL(ρ‖μ_U)`. -/
@[blueprint "def:sample-free-energy"
  (statement := /-- $\calF_N(\rho):=L_N(\rho)+\beta\,\KL(\rho\|\mu_U)$ (the constant
    $-\beta\log Z_U$ of the paper is dropped). -/)]
noncomputable def sampleFreeEnergy (Φ : Feature X Z) {N : ℕ} (ω : Fin N → X × ℝ)
    (lam β : ℝ) (ν₀ : Measure Z) (ρ : Measure (ℝ × Z)) : ℝ :=
  empiricalFreeEnergy Φ (fun i => (ω i).1) (fun i => (ω i).2) lam β ν₀ ρ

/-- The law `Q^{⊗N}` of an i.i.d. sample of size `N` from the data distribution `Q`. -/
@[blueprint "def:sample-law"
  (statement := /-- The sample $(x_i,y_i)_{i=1}^N$ consists of i.i.d.\ copies of $(X,Y)\sim Q$;
    its law is the product measure $Q^{\otimes N}$ on $(\calX\times\R)^N$. -/)]
noncomputable def sampleLaw (N : ℕ) (Q : Measure (X × ℝ)) [SigmaFinite Q] :
    Measure (Fin N → X × ℝ) :=
  Measure.pi fun _ : Fin N => Q

/-- `f` is a regression function of `Q`, `f(x) = 𝔼[Y ∣ X = x]`: it is measurable and the
residual `Y − f(X)` is orthogonal to every bounded measurable function of `X`. -/
@[blueprint "def:regression-function"
  (statement := /-- $f:\calX\to\R$ is a \emph{regression function} of $Q$, $f(x)=\E[Y\mid X=x]$,
    if $f$ is measurable and $\E\bigl[(Y-f(X))\,g(X)\bigr]=0$ for every bounded measurable
    $g$ (the tower property). -/)]
def IsRegressionFunction (Q : Measure (X × ℝ)) (f : X → ℝ) : Prop :=
  Measurable f ∧ ∀ g : X → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
    ∫ p, (p.2 - f p.1) * g p.1 ∂Q = 0


/-! ### The dictionary: `L²(uniformFin N) = (ℝ^N, ⟪·,·⟫_N)` -/

section Dictionary

variable {N : ℕ} [NeZero N]

/-- The uniform probability on `Fin N` charges every point with mass `1/N`. -/
@[blueprint "lem:sample-dictionary-singleton"
  (statement := /-- The uniform probability on $\{1,\dots,N\}$ gives mass $1/N$ to every
    point. -/)]
theorem uniformFin_apply_singleton (i : Fin N) : uniformFin N {i} = (N : ℝ≥0∞)⁻¹ := by
  unfold uniformFin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformOfFintype_apply,
    Fintype.card_fin]

/-- The real mass of a point under `uniformFin N` is `1/N`. -/
theorem uniformFin_real_singleton (i : Fin N) : (uniformFin N).real {i} = 1 / N := by
  rw [measureReal_def, uniformFin_apply_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- Every function on `Fin N` is integrable against `uniformFin N`. -/
theorem integrable_uniformFin (g : Fin N → ℝ) : Integrable g (uniformFin N) :=
  Integrable.of_finite

/-- Every function on `Fin N` lies in every `Lᵖ(uniformFin N)`. -/
theorem memLp_uniformFin (g : Fin N → ℝ) (p : ℝ≥0∞) : MemLp g p (uniformFin N) :=
  MemLp.of_discrete

/-- Integration against `uniformFin N` is the empirical mean `(1/N) ∑ᵢ`. -/
@[blueprint "lem:sample-dictionary-integral"
  (statement := /-- For $g\colon\{1,\dots,N\}\to\R$,
    $\int g\,\dd(\text{uniform})=\frac1N\sum_{i=1}^Ng_i$. -/)]
theorem integral_uniformFin (g : Fin N → ℝ) :
    ∫ i, g i ∂uniformFin N = (1 / N) * ∑ i, g i := by
  rw [integral_fintype (integrable_uniformFin g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [uniformFin_real_singleton, smul_eq_mul]

/-- Almost-everywhere statements for `uniformFin N` are everywhere statements. -/
theorem uniformFin_ae_iff {p : Fin N → Prop} : (∀ᵐ i ∂uniformFin N, p i) ↔ ∀ i, p i := by
  rw [ae_iff_of_countable]
  refine ⟨fun h i => h i ?_, fun h i _ => h i⟩
  rw [uniformFin_apply_singleton]
  simp

/-- Almost-everywhere equality for `uniformFin N` is equality. -/
theorem uniformFin_ae_eq_iff {u v : Fin N → ℝ} : u =ᵐ[uniformFin N] v ↔ u = v := by
  rw [Filter.EventuallyEq, uniformFin_ae_iff, funext_iff]

/-- The coercion `ℝ^N → L²(uniformFin N)`. -/
@[blueprint "def:sample-dictionary-toLp"
  (statement := /-- The identification of $\R^N$ with $L^2(\text{uniform})$: a vector
    $u\in\R^N$ is the function $i\mapsto u_i$. -/)]
noncomputable def toLpFin (u : Fin N → ℝ) : Lp ℝ 2 (uniformFin N) :=
  (memLp_uniformFin u 2).toLp u

/-- The function underlying `toLpFin u` is `u` itself (not only almost everywhere). -/
theorem coeFn_toLpFin (u : Fin N → ℝ) : ⇑(toLpFin u) = u :=
  uniformFin_ae_eq_iff.mp (MemLp.coeFn_toLp _)

/-- Every element of `L²(uniformFin N)` is the coercion of its underlying function. -/
theorem toLpFin_coeFn (g : Lp ℝ 2 (uniformFin N)) : toLpFin (g : Fin N → ℝ) = g :=
  Lp.toLp_coeFn g _

/-- `toLpFin` is injective. -/
theorem toLpFin_injective : Function.Injective (toLpFin (N := N)) := fun u v h => by
  rw [← coeFn_toLpFin u, ← coeFn_toLpFin v, h]

/-- `toLpFin` is additive. -/
theorem toLpFin_add (u v : Fin N → ℝ) : toLpFin (u + v) = toLpFin u + toLpFin v := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (toLpFin u) (toLpFin v)] with i hi
  rw [hi, coeFn_toLpFin, Pi.add_apply, coeFn_toLpFin, coeFn_toLpFin, Pi.add_apply]

/-- `toLpFin` commutes with subtraction. -/
theorem toLpFin_sub (u v : Fin N → ℝ) : toLpFin (u - v) = toLpFin u - toLpFin v := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (toLpFin u) (toLpFin v)] with i hi
  rw [hi, coeFn_toLpFin, Pi.sub_apply, coeFn_toLpFin, coeFn_toLpFin, Pi.sub_apply]

/-- `toLpFin` is homogeneous. -/
theorem toLpFin_smul (c : ℝ) (u : Fin N → ℝ) : toLpFin (c • u) = c • toLpFin u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (toLpFin u)] with i hi
  rw [hi, coeFn_toLpFin, Pi.smul_apply, coeFn_toLpFin, Pi.smul_apply]

/-- `toLpFin` commutes with negation. -/
theorem toLpFin_neg (u : Fin N → ℝ) : toLpFin (-u) = -toLpFin u := by
  rw [← neg_one_smul ℝ u, toLpFin_smul, neg_one_smul]

/-- The `L²(uniformFin N)` inner product is the empirical inner product. -/
@[blueprint "lem:sample-dictionary-inner"
  (statement := /-- For $u,v\in\R^N$, $\langle u,v\rangle_{L^2(\text{uniform})}
    =\frac1N\sum_iu_iv_i=\langle u,v\rangle_N$. -/)]
theorem inner_toLpFin (u v : Fin N → ℝ) : ⟪toLpFin u, toLpFin v⟫ = empInner u v := by
  rw [L2.inner_def, coeFn_toLpFin, coeFn_toLpFin, integral_uniformFin, empInner]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The `L²(uniformFin N)` norm is the empirical norm. -/
@[blueprint "lem:sample-dictionary-norm"
  (statement := /-- For $u\in\R^N$, $\|u\|_{L^2(\text{uniform})}=\|u\|_N$. -/)]
theorem norm_toLpFin (u : Fin N → ℝ) : ‖toLpFin u‖ = empNorm u := by
  rw [norm_eq_sqrt_real_inner, inner_toLpFin]
  rfl

/-- A bound `|y_i| ≤ Y` on the coordinates gives `‖y‖_N ≤ Y`. -/
theorem empNorm_le_of_abs_le {y : Fin N → ℝ} {Y : ℝ} (hy : ∀ i, |y i| ≤ Y) : empNorm y ≤ Y := by
  have hY : 0 ≤ Y := (abs_nonneg _).trans (hy ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)
  have h : empInner y y ≤ Y ^ 2 := by
    unfold empInner
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    calc (1 / N : ℝ) * ∑ i, y i * y i ≤ (1 / N) * ∑ _i : Fin N, Y ^ 2 := by
          gcongr with i
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      _ = Y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  unfold empNorm
  calc √(empInner y y) ≤ √(Y ^ 2) := Real.sqrt_le_sqrt h
    _ = Y := Real.sqrt_sq hY

/-- A bound `|y_i| ≤ Y` on the coordinates gives `‖y‖_{L²(uniformFin N)} ≤ Y`. -/
@[blueprint "lem:sample-dictionary-norm-le"
  (statement := /-- If $|y_i|\le\Ymax$ for all $i$ then $\|y\|_N\le\Ymax$. -/)]
theorem norm_toLpFin_le {y : Fin N → ℝ} {Y : ℝ} (hy : ∀ i, |y i| ≤ Y) : ‖toLpFin y‖ ≤ Y := by
  rw [norm_toLpFin]; exact empNorm_le_of_abs_le hy

end Dictionary

/-! ### The empirical residual -/

section Residual

variable (Φ : Feature X Z) {N : ℕ} (x : Fin N → X)

/-- The empirical residual `r_{N,ρ} = F_ρ|_x − y ∈ ℝ^N` of a particle measure `ρ` on the sample
`(x, y)`. -/
@[blueprint "def:empirical-residual"
  (statement := /-- For $\rho\in\calP(\Theta)$ and the sample $(x_i,y_i)_{i=1}^N$ the
    \emph{empirical residual} is $r_{N,\rho}:=F_\rho|_x-y=(F_\rho(x_i)-y_i)_i\in\R^N$. -/)]
noncomputable def empResidual (y : Fin N → ℝ) (ρ : Measure (ℝ × Z)) : Fin N → ℝ :=
  fun i => realization Φ ρ (x i) - y i

/-- Unfolding `empResidual`. -/
theorem empResidual_apply (y : Fin N → ℝ) (ρ : Measure (ℝ × Z)) (i : Fin N) :
    empResidual Φ x y ρ i = realization Φ ρ (x i) - y i := rfl

end Residual

/-! ### The free energy with labels and the sample law -/

section RiskWithLabels

variable (Φ : Feature X Z) (Q : Measure (X × ℝ))

/-- The free energy with labels `ℱ̃(ρ) = L̃(ρ) + β KL(ρ‖μ_U)` (constant `−β log Z_U` dropped, as
in `freeEnergy`). -/
@[blueprint "def:tilde-free-energy"
  (statement := /-- $\tilde{\calF}(\rho):=\tilde L(\rho)+\beta\,\KL(\rho\|\mu_U)$ (the paper's
    constant $-\beta\log Z_U$ is dropped); $\tilde{\calF}=\calF+\mathrm{const}$ has the same
    minimizer $\rho^*$ as $\calF$. -/)]
noncomputable def tildeFreeEnergy (lam β : ℝ) (ν₀ : Measure Z) (ρ : Measure (ℝ × Z)) : ℝ :=
  tildeRisk Φ Q ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal

end RiskWithLabels

/-- The law of an i.i.d. sample from a probability measure is a probability measure. -/
instance isProbabilityMeasure_sampleLaw (N : ℕ) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (sampleLaw N Q) := by
  unfold sampleLaw
  infer_instance

end LeanTends2Ridgelet
