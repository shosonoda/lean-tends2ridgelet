import Mathlib
import Architect
import OperatorRidgelet.ToMathlib.PositiveEigenbasis
import LeanTends2Ridgelet.ToOperatorRidgelet.SpectralPower
import LeanTends2Ridgelet.Setting.Rates

/-!
# Setting of the source condition of general order

Section 10 of the paper, the source condition (SC$_a$) `u† = T₀^a g₀` for every order `a > 0`:
the definitions, and the spectral theorem that makes them possible.  `Setting/Rates` states the
condition only for `a ∈ {1/2, 1}` (`SourceCondition`), where it has an operator-theoretic
description without spectral calculus; here the spectral power `T₀^a` is constructed by hand:

* `T₀ = S_{ν₀}* S_{ν₀}` has summable trace `∑ ⟪T₀ e_i, e_i⟫ = ∑ ‖S_{ν₀} e_i‖² ≤ 1` along any
  Hilbert basis of `L²(ν₀)` (`summable_inner_T₀`): with `φ_x := (z ↦ φ_z(x)) ∈ L²(ν₀)`
  (`featureLp`), `‖S_{ν₀} u‖² = ∫ ⟪u, φ_x⟫² P(dx)`, and Bessel's inequality gives
  `∑_{i ∈ s} ⟪e_i, φ_x⟫² ≤ ‖φ_x‖² ≤ 1`.  Hence `T₀` is compact (`T₀_isCompactOperator`,
  `ContinuousLinearMap.isCompactOperator_of_summable_inner`) and, `L²(ν₀)` being separable,
  has a countable Hilbert basis of eigenvectors (`exists_eigenbasis_T₀`), from the spectral
  theorem for compact self-adjoint operators of `OperatorRidgelet`.
* A choice of such an eigenbasis (`T₀Basis`, indexed by `T₀Index`, with eigenvalues
  `T₀Eigenvalue ∈ [0, 1]`) defines the spectral power `sourcePower Φ P ν₀ a = T₀^a`
  (`HilbertBasis.spectralPower`); the result does not depend on the choice
  (`HilbertBasis.spectralPower_eq_of_eigen`: `T₀^a v = λ^a v` for every eigenvector `T₀ v = λ v`,
  `HilbertBasis.spectralPower_apply_eigenvector`).
* `SourceConditionPow`: (SC$_a$) with source norm `G`, `f = S_{ν₀} T₀^a g₀` with `‖g₀‖ ≤ G`.

The theorems (the properties of `T₀^a`, the identification `u† = T₀^a g₀`, the consistency with
`SourceCondition` and the rates under (SC$_a$)) are in `Rates/SourcePower`.

**Separability.**  The spectral theorem needs `L²(ν₀)` separable.  The definitions assume
`[MeasurableSpace.CountablyGenerated Z]` (the σ-algebra of `Z` is countably generated, e.g. the
Borel σ-algebra of a second-countable space), which gives `SecondCountableTopology (Lp ℝ 2 ν₀)`
by Mathlib's `MeasureTheory.Lp.SecondCountableTopology`.  The paper does not state this
assumption explicitly (it is implicit in `Z ⊆ ℝ^{d+1}`).
-/

namespace LeanTends2Ridgelet

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

/-- `2 ≠ ⊤` in `ℝ≥0∞`, as a `Fact` (needed by Mathlib's separability instance for `L²`). -/
instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-! ### The Hilbert–Schmidt bound: `T₀` has summable trace -/

section Trace

omit [IsProbabilityMeasure P] in
/-- The feature at a fixed input, `z ↦ φ_z(x)`, as an element of `L²(ν₀)`. -/
noncomputable def featureLp (x : X) : Lp ℝ 2 ν₀ :=
  (memLp_two_of_forall_abs_le (Φ.measurable_swap x) fun z => Φ.abs_apply_le_one z x).toLp _

omit [IsProbabilityMeasure P] in
theorem coeFn_featureLp (x : X) : (featureLp Φ ν₀ x : Z → ℝ) =ᵐ[ν₀] fun z => Φ z x :=
  MemLp.coeFn_toLp _

omit [IsProbabilityMeasure P] in
/-- `‖φ_x‖_{L²(ν₀)} ≤ 1`. -/
theorem norm_featureLp_le_one (x : X) : ‖featureLp Φ ν₀ x‖ ≤ 1 := by
  rw [featureLp, Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  calc eLpNorm (fun z => Φ z x) 2 ν₀
      ≤ ν₀ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
        eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]; exact Φ.abs_apply_le_one z x)
    _ = ENNReal.ofReal 1 := by simp

omit [IsProbabilityMeasure P] in
/-- `⟪u, φ_x⟫_{L²(ν₀)} = (S_{ν₀} u)(x)`. -/
theorem inner_featureLp (u : Lp ℝ 2 ν₀) (x : X) :
    ⟪u, featureLp Φ ν₀ x⟫ = synthesisFun Φ ν₀ u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((coeFn_featureLp Φ ν₀ x).mono fun z hz => ?_)
  simp [hz, mul_comm]

/-- `‖S_{ν₀} u‖² = ∫ ⟪u, φ_x⟫² P(dx)`. -/
theorem norm_synthesis_sq_eq_integral (u : Lp ℝ 2 ν₀) :
    ‖synthesis Φ P ν₀ u‖ ^ 2 = ∫ x, ⟪u, featureLp Φ ν₀ x⟫ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((coeFn_synthesis Φ P ν₀ u).mono fun x hx => ?_)
  simp [hx, inner_featureLp, sq]

/-- `x ↦ ⟪u, φ_x⟫²` is `P`-integrable. -/
theorem integrable_inner_featureLp_sq (u : Lp ℝ 2 ν₀) :
    Integrable (fun x => ⟪u, featureLp Φ ν₀ x⟫ ^ 2) P := by
  refine ((Lp.memLp (synthesis Φ P ν₀ u)).integrable_sq).congr
    ((coeFn_synthesis Φ P ν₀ u).mono fun x hx => ?_)
  simp [hx, inner_featureLp]

/-- **Hilbert–Schmidt bound.** Along a Hilbert basis `e` of `L²(ν₀)`, every finite partial sum
`∑_{i ∈ s} ‖S_{ν₀} e_i‖²` is at most `1`: by Bessel's inequality
`∑_{i ∈ s} ⟪e_i, φ_x⟫² ≤ ‖φ_x‖² ≤ 1` for every `x`, and `P` is a probability measure. -/
@[blueprint "lem:T0-hilbert-schmidt"
  (statement := /-- $S_{\nu_0}$ is Hilbert--Schmidt with $\|S_{\nu_0}\|_{HS}^2
    =\sum_i\|S_{\nu_0}e_i\|^2\le1$ along any Hilbert basis $(e_i)$ of $L^2(\nu_0)$: with
    $\varphi_x:=\varphi_\cdot(x)\in L^2(\nu_0)$, $\|S_{\nu_0}u\|^2=\int\langle u,\varphi_x\rangle^2
    \,P_X(\dd x)$, and Bessel's inequality gives $\sum_{i\in s}\langle e_i,\varphi_x\rangle^2
    \le\|\varphi_x\|^2\le1$ for every finite $s$. Consequently
    $\sum_i\langle T_0e_i,e_i\rangle=\sum_i\|S_{\nu_0}e_i\|^2\le1$ and $T_0$ is compact. -/)]
theorem sum_norm_synthesis_sq_le {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 ν₀)) (s : Finset ι) :
    ∑ i ∈ s, ‖synthesis Φ P ν₀ (e i)‖ ^ 2 ≤ 1 := by
  simp_rw [norm_synthesis_sq_eq_integral]
  rw [← integral_finsetSum s fun i _ => integrable_inner_featureLp_sq Φ P ν₀ (e i)]
  calc ∫ x, ∑ i ∈ s, ⟪e i, featureLp Φ ν₀ x⟫ ^ 2 ∂P ≤ ∫ _, (1 : ℝ) ∂P := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall fun x => ?_)
        have hb := e.orthonormal.sum_inner_products_le (s := s) (featureLp Φ ν₀ x)
        simp only [Real.norm_eq_abs, sq_abs] at hb
        refine hb.trans ?_
        have h1 := norm_featureLp_le_one Φ ν₀ x
        nlinarith [norm_nonneg (featureLp Φ ν₀ x)]
    _ = 1 := by simp

/-- The trace of `T₀` along any Hilbert basis of `L²(ν₀)` converges. -/
theorem summable_inner_T₀ {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 ν₀)) :
    Summable fun i => ⟪T₀ Φ P ν₀ (e i), e i⟫ := by
  simp_rw [inner_T₀_eq_norm_sq]
  exact summable_of_sum_le (fun i => sq_nonneg _) (sum_norm_synthesis_sq_le Φ P ν₀ e)

/-- `T₀` is a compact operator. -/
theorem T₀_isCompactOperator : IsCompactOperator (T₀ Φ P ν₀) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ν₀)
  exact ContinuousLinearMap.isCompactOperator_of_summable_inner
    (T₀_isSelfAdjoint Φ P ν₀).isSymmetric (fun x => (T₀_isPositive Φ P ν₀).inner_nonneg_left x) b
    (summable_inner_T₀ Φ P ν₀ b)

end Trace

/-! ### The eigenbasis of `T₀` and the spectral power `T₀^a` -/

section Eigenbasis

variable [MeasurableSpace.CountablyGenerated Z]

/-- **Spectral decomposition of `T₀`.** `L²(ν₀)` has a countable Hilbert basis of eigenvectors
of `T₀` (the eigenvalue `0` included). -/
@[blueprint "lem:T0-eigenbasis"
  (statement := /-- $T_0$ is a compact positive operator on the separable Hilbert space
    $L^2(\nu_0)$, hence there is a countable Hilbert basis $(e_k)$ of $L^2(\nu_0)$ with
    $T_0e_k=\mu_ke_k$, $\mu_k=\langle T_0e_k,e_k\rangle=\|S_{\nu_0}e_k\|^2\in[0,1]$. -/)]
theorem exists_eigenbasis_T₀ :
    ∃ (κ : Type) (_ : Countable κ) (e : HilbertBasis κ ℝ (Lp ℝ 2 ν₀)),
      ∀ k, T₀ Φ P ν₀ (e k) = ⟪T₀ Φ P ν₀ (e k), e k⟫ • e k :=
  ContinuousLinearMap.exists_hilbertBasis_eigenvector_of_isCompactOperator
    (T₀_isSelfAdjoint Φ P ν₀) (T₀_isCompactOperator Φ P ν₀)

/-- The index type of the chosen eigenbasis of `T₀`. -/
def T₀Index : Type := Classical.choose (exists_eigenbasis_T₀ Φ P ν₀)

instance : Countable (T₀Index Φ P ν₀) :=
  Classical.choose (Classical.choose_spec (exists_eigenbasis_T₀ Φ P ν₀))

/-- A chosen Hilbert basis of `L²(ν₀)` of eigenvectors of `T₀`. -/
noncomputable def T₀Basis : HilbertBasis (T₀Index Φ P ν₀) ℝ (Lp ℝ 2 ν₀) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_eigenbasis_T₀ Φ P ν₀)))

/-- The eigenvalues `μ_k = ⟪T₀ e_k, e_k⟫` of `T₀` along the chosen eigenbasis. -/
noncomputable def T₀Eigenvalue (k : T₀Index Φ P ν₀) : ℝ :=
  ⟪T₀ Φ P ν₀ (T₀Basis Φ P ν₀ k), T₀Basis Φ P ν₀ k⟫

/-- `T₀ e_k = μ_k e_k`. -/
theorem T₀_T₀Basis (k : T₀Index Φ P ν₀) :
    T₀ Φ P ν₀ (T₀Basis Φ P ν₀ k) = T₀Eigenvalue Φ P ν₀ k • T₀Basis Φ P ν₀ k :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_eigenbasis_T₀ Φ P ν₀))) k

/-- `μ_k = ‖S_{ν₀} e_k‖²`. -/
theorem T₀Eigenvalue_eq (k : T₀Index Φ P ν₀) :
    T₀Eigenvalue Φ P ν₀ k = ‖synthesis Φ P ν₀ (T₀Basis Φ P ν₀ k)‖ ^ 2 :=
  inner_T₀_eq_norm_sq Φ P ν₀ _

theorem T₀Eigenvalue_nonneg (k : T₀Index Φ P ν₀) : 0 ≤ T₀Eigenvalue Φ P ν₀ k := by
  rw [T₀Eigenvalue_eq]; exact sq_nonneg _

/-- `μ_k ≤ 1`, since `‖S_{ν₀}‖ ≤ 1` and `‖e_k‖ = 1`. -/
theorem T₀Eigenvalue_le_one (k : T₀Index Φ P ν₀) : T₀Eigenvalue Φ P ν₀ k ≤ 1 := by
  rw [T₀Eigenvalue_eq]
  have h : ‖synthesis Φ P ν₀ (T₀Basis Φ P ν₀ k)‖ ≤ 1 :=
    calc ‖synthesis Φ P ν₀ (T₀Basis Φ P ν₀ k)‖
        ≤ ‖synthesis Φ P ν₀‖ * ‖T₀Basis Φ P ν₀ k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := by
          rw [(T₀Basis Φ P ν₀).orthonormal.1 k]
          exact mul_le_mul_of_nonneg_right (norm_synthesis_le Φ P ν₀) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (synthesis Φ P ν₀ (T₀Basis Φ P ν₀ k))]

/-- **The spectral power `T₀^a`** (`a ≥ 0`): the spectral power of `T₀` with respect to the
chosen eigenbasis, `T₀^a u = ∑_k μ_k^a ⟪e_k, u⟫ e_k`. -/
@[blueprint "def:source-power"
  (statement := /-- For $a\ge0$, $T_0^a:=\sum_k\mu_k^a\langle e_k,\cdot\rangle e_k$ is the
    spectral power of $T_0$ (Definition~\ref{def:spectral-power} with respect to the eigenbasis
    of Lemma~\ref{lem:T0-eigenbasis}); it does not depend on the choice of the eigenbasis
    (Lemma~\ref{lem:spectral-power-basis-independent}). -/)]
noncomputable def sourcePower (a : ℝ) : Lp ℝ 2 ν₀ →L[ℝ] Lp ℝ 2 ν₀ :=
  HilbertBasis.spectralPower (T₀Basis Φ P ν₀) (T₀Eigenvalue Φ P ν₀) a

end Eigenbasis

/-! ### The source condition of order `a` -/

section SourceCondition

variable [MeasurableSpace.CountablyGenerated Z] (f : Lp ℝ 2 P)

/-- **The source condition (SC$_a$) of order `a > 0` with source norm `G`**:
`f = S_{ν₀} T₀^a g₀` with `‖g₀‖_{L²(ν₀)} ≤ G` (equivalently `u† = T₀^a g₀`,
`canonicalRidgelet_eq_sourcePower`).  It contains (R). -/
@[blueprint "def:source-condition-pow"
  (statement := /-- \textbf{(SC$_a$)} \emph{Source condition of order $a>0$.} There is
    $g_0\in L^2(\nu_0)$ with $u^\dagger=T_0^ag_0$, where $T_0^a$ is the spectral power of
    Definition~\ref{def:source-power}. Since $\ran T_0^a\subset(\ker S_{\nu_0})^\perp$, such a
    $u^\dagger$ automatically satisfies the minimum-norm condition, and (SC$_a$) contains (R)
    ($f=S_{\nu_0}u^\dagger$). (In Lean, with a bound $G$ on the source norm:
    $f=S_{\nu_0}T_0^ag_0$ with $\|g_0\|\le G$.) -/)]
def SourceConditionPow (a G : ℝ) : Prop :=
  0 < a ∧ ∃ g₀ : Lp ℝ 2 ν₀, ‖g₀‖ ≤ G ∧ synthesis Φ P ν₀ (sourcePower Φ P ν₀ a g₀) = f

end SourceCondition

end LeanTends2Ridgelet
