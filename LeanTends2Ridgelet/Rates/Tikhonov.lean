import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Rates
import LeanTends2Ridgelet.RegularizationLimit.Convergence

/-!
# Weighted Tikhonov problem, weight deviation and the Tikhonov rate

Section 10.2–10.3 of the paper (`lem:weighted-normal-equation`, `lem:weight-deviation`,
`lem:sqrt-lambda-sup`, `lem:tikhonov-rate`), in the setting of `RegularizationLimit/Energy`:
`ρ*` is the minimizer of `ℱ_{λ,β}`, `m* = −s*/λ` (`meanAmpFun`), `ν* = w ν₀` with
`w = e^{κ m*²/2}/Z̃` (`hiddenDensity`), `κ = λ/β`, and `u† = S_{ν₀}† f` under (R).

* **Positive operators.** Elementary facts about a positive operator `A` on a real Hilbert
  space that Basic/Operators proves for `K_ν`: `4λ⟪A x, x⟫ ≤ ‖(A + λ) x‖²`,
  `‖λ x‖ ≤ ‖(A + λ) x‖`, `‖A x‖ ≤ ‖(A + λ) x‖`, `A + λ` is a continuous linear equivalence, and
  the bounds `λ‖y‖² ≤ ‖g‖²/4`, `‖B y‖ ≤ ‖g‖` for a solution `y` of the normal equation
  `(B* B + λ) y = B* g`.  They replace the spectral calculus of the paper (all the paper's
  bounds are suprema of `λ t^a/(t + λ)`-type functions over the spectrum).
* `T₀ = S_{ν₀}* S_{ν₀}` is positive, `(T₀ + λ) u_λ = S_{ν₀}* f`, and the source condition
  identifies `u†` with `S_{ν₀}* g` resp. `T₀ g₀`.
* `lem:tikhonov-rate`: `(T₀ + λ)(u_λ − u†) = −λ u†` and the rates
  `‖u_λ − u†‖ ≤ λ^{min(a,1)} G`, `‖S_{ν₀}(u_λ − u†)‖ ≤ λ^{min(a+1/2,1)} G`.
* `lem:weighted-normal-equation`: with `v = w m*`, `S_{ν₀} v = F_{ρ*}`, `Πρ* = v ν₀`,
  `(T₀ + λ M_{w⁻¹}) v = S_{ν₀}* f`, the variational characterization, and
  `(T₀ + λ)(v − u_λ) = λ (w − 1) m*`, `‖v − u_λ‖ ≤ Ξ`.
* `lem:weight-deviation`: the pointwise bounds on `w − 1` and `1 − w⁻¹`, the bound on `Ξ`, and
  `‖m*‖_{L²(ν₀)} ≤ Z̃^{1/2} ‖m*‖_{L²(ν*)} ≤ e^{ζ₀/2} ‖u†‖`.
* `lem:sqrt-lambda-sup`: `sup |R_{λ,ν} f| ≤ ‖S_ν† f‖/(2√λ)` for `f ∈ ran S_ν`, hence
  `sup |m*| ≤ e^{ζ₀/2}‖u†‖/(2√λ)` and `sup ζ ≤ e^{ζ₀}‖u†‖²/(8β)`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Positive operators on a real Hilbert space -/

section PositiveOperator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A coercive operator (`c‖x‖² ≤ ⟪A x, x⟫`, `c > 0`) is a continuous linear equivalence:
it is injective and bounded below, hence has closed range, whose orthogonal complement is
trivial by coercivity. -/
theorem exists_equiv_of_coercive (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A := by
  have hlow : ∀ x, c * ‖x‖ ≤ ‖A x‖ := by
    intro x
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have h := (hA x).trans (real_inner_le_norm _ _)
      rw [pow_two, ← mul_assoc] at h
      exact le_of_mul_le_mul_right h h0
  have hbound : ∀ x, ‖x‖ ≤ ((⟨c⁻¹, inv_nonneg.mpr hc.le⟩ : NNReal) : ℝ) * ‖A x‖ := by
    intro x
    change ‖x‖ ≤ c⁻¹ * ‖A x‖
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hlow x
  have hinj : LinearMap.ker (A : E →ₗ[ℝ] E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h := hbound x
    have hx' : A x = 0 := hx
    rw [hx', norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hclosed : IsClosed (LinearMap.range (A : E →ₗ[ℝ] E) : Set E) := by
    rw [LinearMap.coe_range]
    exact (A.antilipschitz_of_bound hbound).isClosed_range A.uniformContinuous
  have hsurj : LinearMap.range (A : E →ₗ[ℝ] E) = ⊤ := by
    haveI : CompleteSpace (LinearMap.range (A : E →ₗ[ℝ] E)) := hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have h := hv (A v) (LinearMap.mem_range_self (A : E →ₗ[ℝ] E) v)
    have hc' := hA v
    rw [h] at hc'
    have hv2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hv2 (sq_nonneg _)))
  exact ⟨ContinuousLinearEquiv.ofBijective A hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective A hinj hsurj⟩

variable {A : E →L[ℝ] E} (hA : A.IsPositive) (lam : ℝ)
include hA

omit [CompleteSpace E] hA in
/-- `‖A x + λ x‖² = ‖A x‖² + 2λ⟪A x, x⟫ + λ²‖x‖²`. -/
theorem norm_add_smul_sq_of_isPositive (x : E) :
    ‖A x + lam • x‖ ^ 2 = ‖A x‖ ^ 2 + 2 * lam * ⟪A x, x⟫ + lam ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

omit [CompleteSpace E] hA in
/-- `4λ⟪A x, x⟫ ≤ ‖A x + λ x‖²` (the difference is `‖A x − λ x‖² ≥ 0`). -/
theorem four_mul_inner_le_of_isPositive (x : E) :
    4 * lam * ⟪A x, x⟫ ≤ ‖A x + lam • x‖ ^ 2 := by
  have h1 := norm_add_smul_sq_of_isPositive (A := A) lam x
  have h2 : ‖A x - lam • x‖ ^ 2 = ‖A x‖ ^ 2 - 2 * lam * ⟪A x, x⟫ + lam ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [sq_nonneg ‖A x - lam • x‖]

omit [CompleteSpace E] in
/-- `‖λ x‖ ≤ ‖A x + λ x‖` for `λ ≥ 0`. -/
theorem norm_smul_le_norm_add_smul_of_isPositive (hlam : 0 ≤ lam) (x : E) :
    ‖lam • x‖ ≤ ‖A x + lam • x‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_add_smul_sq_of_isPositive (A := A), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖A x‖, mul_nonneg hlam (hA.inner_nonneg_left x)]

omit [CompleteSpace E] in
/-- `‖A x‖ ≤ ‖A x + λ x‖` for `λ ≥ 0`. -/
theorem norm_apply_le_norm_add_smul_of_isPositive (hlam : 0 ≤ lam) (x : E) :
    ‖A x‖ ≤ ‖A x + lam • x‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_add_smul_sq_of_isPositive (A := A)]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg lam, mul_nonneg hlam (hA.inner_nonneg_left x),
    mul_nonneg (sq_nonneg lam) (sq_nonneg ‖x‖)]

/-- For `λ > 0`, `A + λ` is a continuous linear equivalence. -/
theorem exists_equiv_add_smul_of_isPositive (hlam : 0 < lam) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A + lam • ContinuousLinearMap.id ℝ E := by
  refine exists_equiv_of_coercive _ hlam fun x => ?_
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith [hA.inner_nonneg_left x]

omit [CompleteSpace E] in
/-- If `(A + λ) e = λ r` then `‖e‖ ≤ ‖r‖` (`‖λ(A + λ)⁻¹‖ ≤ 1`). -/
theorem norm_le_of_add_smul_eq_smul_of_isPositive (hlam : 0 < lam) {e r : E}
    (h : A e + lam • e = lam • r) : ‖e‖ ≤ ‖r‖ := by
  have h1 := norm_smul_le_norm_add_smul_of_isPositive hA lam hlam.le e
  rw [h, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at h1
  exact le_of_mul_le_mul_left h1 hlam

/-- If `(A + λ) d = −λ A g` then `‖d‖ ≤ λ‖g‖` (`‖A(A + λ)⁻¹‖ ≤ 1`): with `y = (A + λ)⁻¹ g`
one has `d = −λ A y` and `‖A y‖ ≤ ‖(A + λ) y‖ = ‖g‖`. -/
theorem norm_le_of_add_smul_eq_neg_smul_of_isPositive (hlam : 0 < lam) {d g : E}
    (h : A d + lam • d = -lam • A g) : ‖d‖ ≤ lam * ‖g‖ := by
  obtain ⟨e, he⟩ := exists_equiv_add_smul_of_isPositive hA lam hlam
  have he' : ∀ x, e x = A x + lam • x := fun x => by
    change (e : E →L[ℝ] E) x = _
    rw [he]; rfl
  set y := e.symm g with hy
  have hyg : A y + lam • y = g := by rw [← he', hy, e.apply_symm_apply]
  have hd : d = -lam • A y := by
    apply e.injective
    rw [he', he', h, ← hyg]
    simp only [map_add, map_smul]
    module
  rw [hd, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  calc ‖A y‖ ≤ ‖A y + lam • y‖ := norm_apply_le_norm_add_smul_of_isPositive hA lam hlam.le y
    _ = ‖g‖ := by rw [hyg]

omit hA in
/-- **Bounds from the normal equation.** If `(B* B + λ) y = B* g` with `λ > 0`, then
`‖B y‖² + λ‖y‖² = ⟪g, B y⟫ ≤ ‖g‖‖B y‖`, hence `λ‖y‖² ≤ ‖g‖²/4` and `‖B y‖ ≤ ‖g‖`.
(This is the scalar bound `t/(t + λ)² ≤ 1/(4λ)` of the paper without spectral calculus.) -/
theorem bounds_of_normal_eq (B : E →L[ℝ] F) (hlam : 0 < lam) {y : E} {g : F}
    (h : ContinuousLinearMap.adjoint B (B y) + lam • y = ContinuousLinearMap.adjoint B g) :
    lam * ‖y‖ ^ 2 ≤ ‖g‖ ^ 2 / 4 ∧ ‖B y‖ ≤ ‖g‖ := by
  have h1 : ‖B y‖ ^ 2 + lam * ‖y‖ ^ 2 ≤ ‖g‖ * ‖B y‖ := by
    have h2 : ⟪ContinuousLinearMap.adjoint B (B y) + lam • y, y⟫ = ‖B y‖ ^ 2 + lam * ‖y‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [← h2, h, ContinuousLinearMap.adjoint_inner_left]
    exact real_inner_le_norm _ _
  have hB := norm_nonneg (B y)
  have hg := norm_nonneg g
  refine ⟨by nlinarith [sq_nonneg (‖B y‖ - ‖g‖ / 2)], ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖B y‖ := hg.trans_lt hlt
  have h3 : ‖g‖ * ‖B y‖ < ‖B y‖ * ‖B y‖ := mul_lt_mul_of_pos_right hlt hpos
  nlinarith [mul_nonneg hlam.le (sq_nonneg ‖y‖)]

end PositiveOperator

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-! ### The operator `T₀` and the Tikhonov solution -/

section T0

variable (lam : ℝ) (f : Lp ℝ 2 P)

/-- The Tikhonov solution is the `L²(ν₀)` class of `R_{λ,ν₀} f`. -/
theorem tikhonovSolution_eq_toLp_regRidgelet :
    tikhonovSolution Φ P ν₀ lam f =
      (memLp_regRidgelet Φ P ν₀ lam f).toLp (regRidgelet Φ P ν₀ lam f) :=
  (toLp_regRidgelet_eq Φ P ν₀ lam f).symm

/-- The normal equation `(T₀ + λ) u_λ = S_{ν₀}* f` (push-through identity). -/
@[blueprint "lem:tikhonov-solution-normal-eq"
  (statement := /-- For $\lambda>0$, $u_\lambda=S_{\nu_0}^*(K_{\nu_0}+\lambda)^{-1}f$ satisfies
    $(T_0+\lambda)u_\lambda=S_{\nu_0}^*f$ (Lemma~\ref{lem:operators}(4)). -/)]
theorem T₀_tikhonovSolution_add_smul (hlam : 0 < lam) :
    T₀ Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f) + lam • tikhonovSolution Φ P ν₀ lam f =
      synthesisAdjoint Φ P ν₀ f := by
  have h := push_through Φ P ν₀ lam hlam f
  rwa [add_apply, smul_apply, ContinuousLinearMap.id_apply] at h

end T0

/-! ### The source condition -/

section SourceCondition

variable (f : Lp ℝ 2 P)

/-- `S_{ν₀}* g ∈ (ker S_{ν₀})ᗮ`. -/
theorem synthesisAdjoint_mem_orthogonal_ker (g : Lp ℝ 2 P) :
    synthesisAdjoint Φ P ν₀ g ∈ ((synthesis Φ P ν₀).ker)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [synthesisAdjoint, ContinuousLinearMap.adjoint_inner_right]
  have hu' : synthesis Φ P ν₀ u = 0 := hu
  rw [hu', inner_zero_left]

/-- Under `f = K_{ν₀} g`, the canonical ridgelet transform is `S_{ν₀}* g`. -/
@[blueprint "lem:source-condition-half"
  (statement := /-- If $f=K_{\nu_0}g=S_{\nu_0}(S_{\nu_0}^*g)$ with $g\in L^2(P_X)$, then (R)
    holds and $u^\dagger=S_{\nu_0}^*g$, since $S_{\nu_0}^*g\in\ran S_{\nu_0}^*
    \subseteq(\ker S_{\nu_0})^\perp$ (Lemma~\ref{lem:minimum-norm-representer-unique}). -/)]
theorem canonicalRidgelet_eq_synthesisAdjoint {g : Lp ℝ 2 P}
    (hg : synthesis Φ P ν₀ (synthesisAdjoint Φ P ν₀ g) = f) :
    canonicalRidgelet Φ P ν₀ f = synthesisAdjoint Φ P ν₀ g :=
  (eq_canonicalRidgelet_of_mem_orthogonal Φ P ν₀ hg
    (synthesisAdjoint_mem_orthogonal_ker Φ P ν₀ g)).symm

/-- Under `f = S_{ν₀} T₀ g₀`, the canonical ridgelet transform is `T₀ g₀`. -/
@[blueprint "lem:source-condition-one"
  (statement := /-- If $f=S_{\nu_0}T_0g_0$ with $g_0\in L^2(\nu_0)$, then (R) holds and
    $u^\dagger=T_0g_0$, since $T_0g_0=S_{\nu_0}^*(S_{\nu_0}g_0)\in(\ker S_{\nu_0})^\perp$. -/)]
theorem canonicalRidgelet_eq_T₀ {g₀ : Lp ℝ 2 ν₀} (hg : synthesis Φ P ν₀ (T₀ Φ P ν₀ g₀) = f) :
    canonicalRidgelet Φ P ν₀ f = T₀ Φ P ν₀ g₀ :=
  (eq_canonicalRidgelet_of_mem_orthogonal Φ P ν₀ hg
    (synthesisAdjoint_mem_orthogonal_ker Φ P ν₀ _)).symm

/-- The source condition contains (R). -/
@[blueprint "lem:source-condition-representable"
  (statement := /-- (SC$_a$) implies (R): $f=S_{\nu_0}u^\dagger$. -/)]
theorem SourceCondition.representable {a G : ℝ} (h : SourceCondition Φ P ν₀ f a G) :
    Representable Φ P ν₀ f := by
  rcases h with ⟨-, g, -, hg⟩ | ⟨-, g₀, -, hg⟩
  · exact (representable_iff Φ P ν₀ f).mpr ⟨_, hg⟩
  · exact (representable_iff Φ P ν₀ f).mpr ⟨_, hg⟩

end SourceCondition

/-! ### The Tikhonov rate for the fixed base measure (`lem:tikhonov-rate`) -/

section TikhonovRate

variable (lam : ℝ) (f : Lp ℝ 2 P) (hlam : 0 < lam)
include hlam

/-- **`lem:tikhonov-rate` (1).** Under (R), `(T₀ + λ)(u_λ − u†) = −λ u†`. -/
@[blueprint "lem:tikhonov-rate-identity"
  (statement := /-- Assume (A1), (A3) and (R). Then
    $u_\lambda-u^\dagger=-\lambda(T_0+\lambda)^{-1}u^\dagger$, i.e.
    $(T_0+\lambda)(u_\lambda-u^\dagger)=-\lambda u^\dagger$.
    ($f=S_{\nu_0}u^\dagger$ gives $S_{\nu_0}^*f=T_0u^\dagger$, so
    $(T_0+\lambda)u_\lambda-(T_0+\lambda)u^\dagger=T_0u^\dagger-(T_0+\lambda)u^\dagger
    =-\lambda u^\dagger$.) -/)]
theorem T₀_tikhonovSolution_sub_canonicalRidgelet (hf : Representable Φ P ν₀ f) :
    T₀ Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f) +
        lam • (tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f) =
      -lam • canonicalRidgelet Φ P ν₀ f := by
  have h1 := T₀_tikhonovSolution_add_smul Φ P ν₀ lam f hlam
  have h2 : synthesisAdjoint Φ P ν₀ f = T₀ Φ P ν₀ (canonicalRidgelet Φ P ν₀ f) := by
    rw [T₀_apply, synthesis_canonicalRidgelet Φ P ν₀ hf]
  rw [map_sub, smul_sub, neg_smul]
  calc T₀ Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f) - T₀ Φ P ν₀ (canonicalRidgelet Φ P ν₀ f) +
        (lam • tikhonovSolution Φ P ν₀ lam f - lam • canonicalRidgelet Φ P ν₀ f)
      = (T₀ Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f) + lam • tikhonovSolution Φ P ν₀ lam f) -
          T₀ Φ P ν₀ (canonicalRidgelet Φ P ν₀ f) - lam • canonicalRidgelet Φ P ν₀ f := by abel
    _ = -(lam • canonicalRidgelet Φ P ν₀ f) := by rw [h1, h2]; abel

/-- **`lem:tikhonov-rate` (2), order `1/2`.** If `f = K_{ν₀} g`, then
`‖u_λ − u†‖ ≤ √λ ‖g‖/2` and `‖S_{ν₀}(u_λ − u†)‖ ≤ λ ‖g‖`. -/
@[blueprint "lem:tikhonov-rate-half"
  (statement := /-- Under (SC$_{1/2}$), $f=K_{\nu_0}g$ with $g\in L^2(P_X)$:
    $\|u_\lambda-u^\dagger\|_{L^2(\nu_0)}\le\frac{\sqrt\lambda}2\|g\|\le\sqrt\lambda\|g\|$ and
    $\|S_{\nu_0}(u_\lambda-u^\dagger)\|_{L^2(P_X)}\le\lambda\|g\|$.
    (With $y:=(T_0+\lambda)^{-1}S_{\nu_0}^*g$ one has $u_\lambda-u^\dagger=-\lambda y$, and the
    normal equation $(T_0+\lambda)y=S_{\nu_0}^*g$ gives
    $\|S_{\nu_0}y\|^2+\lambda\|y\|^2\le\|g\|\,\|S_{\nu_0}y\|$, hence $\lambda\|y\|^2\le\|g\|^2/4$
    and $\|S_{\nu_0}y\|\le\|g\|$.) -/)]
theorem tikhonov_rate_half {g : Lp ℝ 2 P}
    (hg : synthesis Φ P ν₀ (synthesisAdjoint Φ P ν₀ g) = f) :
    ‖tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f‖ ≤ Real.sqrt lam * ‖g‖ / 2 ∧
      ‖synthesis Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f)‖ ≤
        lam * ‖g‖ := by
  have hf : Representable Φ P ν₀ f := (representable_iff Φ P ν₀ f).mpr ⟨_, hg⟩
  set d := tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f with hd
  have h1 := T₀_tikhonovSolution_sub_canonicalRidgelet Φ P ν₀ lam f hlam hf
  rw [← hd, canonicalRidgelet_eq_synthesisAdjoint Φ P ν₀ f hg] at h1
  /-- `y := −λ⁻¹ d` solves the normal equation `(T₀ + λ) y = S_{ν₀}* g`. -/
  set y := -(lam⁻¹) • d with hy
  have hdy : d = -lam • y := by
    rw [hy, smul_smul, neg_mul_neg, mul_inv_cancel₀ hlam.ne', one_smul]
  have hnorm : ContinuousLinearMap.adjoint (synthesis Φ P ν₀) (synthesis Φ P ν₀ y) + lam • y =
      ContinuousLinearMap.adjoint (synthesis Φ P ν₀) g := by
    have : T₀ Φ P ν₀ y + lam • y = synthesisAdjoint Φ P ν₀ g := by
      rw [hy, map_smul, smul_comm, ← smul_add, h1, smul_smul, neg_mul_neg,
        inv_mul_cancel₀ hlam.ne', one_smul]
    exact this
  obtain ⟨hb1, hb2⟩ := bounds_of_normal_eq lam (synthesis Φ P ν₀) hlam hnorm
  have hnd : ‖d‖ = lam * ‖y‖ := by
    rw [hdy, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam]
  constructor
  · /-- `‖d‖² = λ²‖y‖² ≤ λ‖g‖²/4`. -/
    have hsq : ‖d‖ ^ 2 ≤ (Real.sqrt lam * ‖g‖ / 2) ^ 2 := by
      rw [hnd, div_pow, mul_pow, mul_pow, Real.sq_sqrt hlam.le]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · rw [hdy, map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left hb2 hlam.le

/-- **`lem:tikhonov-rate` (2), order `1`.** If `f = S_{ν₀} T₀ g₀`, then
`‖u_λ − u†‖ ≤ λ ‖g₀‖` and `‖S_{ν₀}(u_λ − u†)‖ ≤ λ ‖g₀‖`. -/
@[blueprint "lem:tikhonov-rate-one"
  (statement := /-- Under (SC$_1$), $u^\dagger=T_0g_0$ with $g_0\in L^2(\nu_0)$:
    $\|u_\lambda-u^\dagger\|_{L^2(\nu_0)}\le\lambda\|g_0\|$ and
    $\|S_{\nu_0}(u_\lambda-u^\dagger)\|_{L^2(P_X)}\le\lambda\|g_0\|$.
    ($u_\lambda-u^\dagger=-\lambda(T_0+\lambda)^{-1}T_0g_0$ and
    $\|T_0(T_0+\lambda)^{-1}\|\le1$; the residual bound follows from $\|S_{\nu_0}\|\le1$.) -/)]
theorem tikhonov_rate_one {g₀ : Lp ℝ 2 ν₀} (hg : synthesis Φ P ν₀ (T₀ Φ P ν₀ g₀) = f) :
    ‖tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f‖ ≤ lam * ‖g₀‖ ∧
      ‖synthesis Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f)‖ ≤
        lam * ‖g₀‖ := by
  have hf : Representable Φ P ν₀ f := (representable_iff Φ P ν₀ f).mpr ⟨_, hg⟩
  have h1 := T₀_tikhonovSolution_sub_canonicalRidgelet Φ P ν₀ lam f hlam hf
  have hu := canonicalRidgelet_eq_T₀ Φ P ν₀ f hg
  rw [hu] at h1 ⊢
  have hd := norm_le_of_add_smul_eq_neg_smul_of_isPositive (T₀_isPositive Φ P ν₀) lam hlam h1
  refine ⟨hd, ?_⟩
  calc ‖synthesis Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f - T₀ Φ P ν₀ g₀)‖
      ≤ ‖synthesis Φ P ν₀‖ * ‖tikhonovSolution Φ P ν₀ lam f - T₀ Φ P ν₀ g₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (lam * ‖g₀‖) := mul_le_mul (norm_synthesis_le Φ P ν₀) hd (norm_nonneg _) zero_le_one
    _ = lam * ‖g₀‖ := one_mul _

/-- **`lem:tikhonov-rate` (2).** Under (SC$_a$) with source norm `G`,
`‖u_λ − u†‖ ≤ λ^{min(a,1)} G` and `‖S_{ν₀}(u_λ − u†)‖ ≤ λ^{min(a+1/2,1)} G`. -/
@[blueprint "lem:tikhonov-rate"
  (statement := /-- Assume (A1), (A3) and (SC$_a$) (hence (R)). Then
    \[
      \|u_\lambda-u^\dagger\|_{L^2(\nu_0)}\le\lambda^{\min(a,1)}\|g_0\|_{L^2(\nu_0)},\qquad
      \|S_{\nu_0}(u_\lambda-u^\dagger)\|_{L^2(P_X)}\le\lambda^{\min(a+1/2,1)}\|g_0\|_{L^2(\nu_0)} .
    \]
    (For $a\in\{1/2,1\}$: Lemmas~\ref{lem:tikhonov-rate-half} and \ref{lem:tikhonov-rate-one},
    with $\lambda^{1/2}=\sqrt\lambda$ and $\min(a+1/2,1)=1$.) -/)]
theorem tikhonov_rate {a G : ℝ} (hsc : SourceCondition Φ P ν₀ f a G) :
    ‖tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f‖ ≤ lam ^ min a 1 * G ∧
      ‖synthesis Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f)‖ ≤
        lam ^ min (a + 1 / 2) 1 * G := by
  rcases hsc with ⟨rfl, g, hG, hg⟩ | ⟨rfl, g₀, hG, hg⟩
  · obtain ⟨h1, h2⟩ := tikhonov_rate_half Φ P ν₀ lam f hlam hg
    have hmin : min (1 / 2 : ℝ) 1 = 1 / 2 := min_eq_left (by norm_num)
    have hmin' : min (1 / 2 + 1 / 2 : ℝ) 1 = 1 := by norm_num
    rw [hmin, hmin', Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hs : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
    constructor
    · calc _ ≤ Real.sqrt lam * ‖g‖ / 2 := h1
        _ ≤ Real.sqrt lam * ‖g‖ := half_le_self (by positivity)
        _ ≤ Real.sqrt lam * G := mul_le_mul_of_nonneg_left hG hs
    · exact h2.trans (mul_le_mul_of_nonneg_left hG hlam.le)
  · obtain ⟨h1, h2⟩ := tikhonov_rate_one Φ P ν₀ lam f hlam hg
    have hmin : min (1 : ℝ) 1 = 1 := min_self 1
    have hmin' : min (1 + 1 / 2 : ℝ) 1 = 1 := by norm_num
    rw [hmin, hmin', Real.rpow_one]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_left hG hlam.le),
      h2.trans (mul_le_mul_of_nonneg_left hG hlam.le)⟩

end TikhonovRate


/-! ### Auxiliary facts on `L²` -/

section LpAux

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise domination gives the `L²` norm inequality. -/
theorem Lp.norm_le_norm_of_ae_abs_le (x y : Lp ℝ 2 μ)
    (h : ∀ᵐ z ∂μ, |(x : α → ℝ) z| ≤ |(y : α → ℝ) z|) : ‖x‖ ≤ ‖y‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
    (eLpNorm_mono_ae (h.mono fun z hz => by simpa [Real.norm_eq_abs] using hz))

/-- `e^x − 1 ≤ x e^x` for every real `x`. -/
theorem Real.exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hp := Real.exp_pos x
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith

end LpAux

/-! ### The weighted normal equation (`lem:weighted-normal-equation`) -/

section WeightedNormalEquation

variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
  (hf : Representable Φ P ν₀ f)
include hlam hβ hρ hmin hf

/-- `0 < w⁻¹ ≤ Z̃` pointwise. -/
theorem hiddenDensity_inv_le (z : Z) :
    0 < (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∧
      (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ≤ hiddenPartition Φ P f ν₀ lam β ρ := by
  have hZ1 := (hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf).1
  obtain ⟨h1, -, h0⟩ := hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ hZ1 z
  refine ⟨inv_pos.mpr h0, ?_⟩
  rw [one_div] at h1
  have := inv_anti₀ (inv_pos.mpr (by linarith)) h1
  rwa [inv_inv] at this

/-- **`lem:weighted-normal-equation` (1), the realization.** `S_{ν₀} v = F_{ρ*}` in `L²(P)`. -/
@[blueprint "lem:weighted-normal-equation-realization"
  (statement := /-- With $v:=w\,m^*$: $v$ is bounded, $v\in L^2(\nu_0)$ and
    $S_{\nu_0}v=S_{\nu^*}m^*=F_{\rho^*}$ (by $|m^*\varphi_z|\le\|m^*\|_\infty$ and Fubini,
    $S_{\nu^*}m^*(x)=\int m^*(z)\varphi_z(x)w(z)\nu_0(\dd z)=(S_{\nu_0}v)(x)$, which is
    $F_{\rho^*}$ by Theorem~\ref{thm:m1-krr}). -/)]
theorem synthesis_weightedCoeffLp :
    synthesis Φ P ν₀ (weightedCoeffLp Φ P f ν₀ lam β ρ) = realizationLp Φ P ρ := by
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  refine Lp.ext ?_
  filter_upwards [coeFn_synthesis Φ P ν₀ (weightedCoeffLp Φ P f ν₀ lam β ρ),
    coeFn_realizationLp Φ P ρ hfst] with x h1 h2
  rw [h1, h2, synthesisFun_congr_ae Φ (coeFn_weightedCoeffLp Φ P f ν₀ lam β ρ),
    realization_eq_synthesisFun_meanAmpFun Φ P f ν₀ hlam hβ ρ hρ hmin]
  unfold synthesisFun
  rw [integral_hiddenMarginal_eq Φ P f ν₀ hlam hβ ρ hρ hmin hf]
  congr 1
  funext z
  ring

/-- **`lem:weighted-normal-equation` (1), the coefficient measure and the weighted norm.**
`Πρ* = v ν₀` and `‖m*‖²_{L²(ν*)} = ∫ v² w⁻¹ dν₀`. -/
@[blueprint "lem:weighted-normal-equation-measure"
  (statement := /-- $\Pi\rho^*=m^*\nu^*=v\,\nu_0$ and
    $\|m^*\|^2_{L^2(\nu^*)}=\int m^{*2}w\dd\nu_0=\int v^2w^{-1}\dd\nu_0$. -/)]
theorem coeffMeasure_eq_weightedCoeff :
    coeffMeasure ρ = ν₀.withDensityᵥ (weightedCoeffLp Φ P f ν₀ lam β ρ : Z → ℝ) ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 =
        ∫ z, (hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z) ^ 2 *
          (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∂ν₀ := by
  refine ⟨?_, ?_⟩
  · rw [coeffMeasure_eq_withDensityᵥ_ref Φ P f ν₀ hlam hβ ρ hρ hmin hf]
    exact (WithDensityᵥEq.congr_ae (coeFn_weightedCoeffLp Φ P f ν₀ lam β ρ)).symm
  · rw [norm_sq_meanAmpLp_hidden Φ P f ν₀ hlam hβ ρ hρ hmin hf]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hw := (hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z).ne'
    field_simp

/-- **`lem:weighted-normal-equation` (2), the weighted normal equation.**
`T₀ v + λ M_{w⁻¹} v = S_{ν₀}* f` in `L²(ν₀)`, where `M_{w⁻¹} v = w⁻¹ v = m*` pointwise (the
class of `m*` in `L²(ν₀)` is `meanAmpLp`). -/
@[blueprint "lem:weighted-normal-equation-eq"
  (statement := /-- \emph{(Weighted normal equation.)} With $M_{w^{-1}}$ the multiplication
    operator by $w^{-1}$, in $L^2(\nu_0)$ and pointwise,
    $(T_0+\lambda M_{w^{-1}})\,v=S_{\nu_0}^*f$, where $w^{-1}v=m^*$.
    (By Theorem~\ref{thm:m1-conditional-mean}, $s^*=S^*r^*=-\lambda m^*$ for every $z$; since
    $r^*=F_{\rho^*}-f=S_{\nu_0}v-f$, $S^*r^*=T_0v-S_{\nu_0}^*f$, hence
    $T_0v-S_{\nu_0}^*f=-\lambda m^*=-\lambda w^{-1}v$.) -/)]
theorem weighted_normal_equation :
    T₀ Φ P ν₀ (weightedCoeffLp Φ P f ν₀ lam β ρ) + lam • meanAmpLp Φ P f lam ν₀ ρ =
        synthesisAdjoint Φ P ν₀ f ∧
      ∀ z, (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ *
        (hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z) =
          meanAmpFun Φ P f lam ρ z := by
  refine ⟨?_, fun z => ?_⟩
  · rw [T₀_apply, synthesis_weightedCoeffLp Φ P ν₀ f hlam hβ ρ hρ hmin hf,
      meanAmpLp_eq_smul_synthesisAdjoint, smul_smul, mul_neg, mul_one_div_cancel hlam.ne',
      neg_one_smul]
    unfold residualLp
    rw [map_sub]
    abel
  · have hw := (hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z).ne'
    field_simp

/-- **`lem:weighted-normal-equation` (3), the variational interpretation.** For every
`u ∈ L²(ν₀)`, with `J_w(u) = ½‖S_{ν₀} u − f‖² + (λ/2)∫ u² w⁻¹ dν₀`,
`J_w(u) = J_w(v) + ½‖S_{ν₀}(u − v)‖² + (λ/2)∫ (u − v)² w⁻¹ dν₀`; in particular `v` is the
unique minimizer of `J_w`. -/
@[blueprint "lem:weighted-normal-equation-variational"
  (statement := /-- \emph{(Variational interpretation.)} $v$ is the unique minimizer of the
    weighted Tikhonov functional
    $\calJ_w(u):=\tfrac12\|S_{\nu_0}u-f\|^2_{L^2(P_X)}+\frac\lambda2\int_Zu^2w^{-1}\dd\nu_0$
    ($u\in L^2(\nu_0)$): for every $u$,
    $\calJ_w(u)=\calJ_w(v)+\tfrac12\|S_{\nu_0}(u-v)\|^2+\frac\lambda2\int(u-v)^2w^{-1}\dd\nu_0$,
    since the cross terms vanish by the weighted normal equation. -/)]
theorem weighted_tikhonov_identity (u : Lp ℝ 2 ν₀) :
    1 / 2 * ‖synthesis Φ P ν₀ u - f‖ ^ 2 +
        lam / 2 * ∫ z, (u : Z → ℝ) z ^ 2 * (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∂ν₀ =
      (1 / 2 * ‖synthesis Φ P ν₀ (weightedCoeffLp Φ P f ν₀ lam β ρ) - f‖ ^ 2 +
        lam / 2 * ∫ z, (weightedCoeffLp Φ P f ν₀ lam β ρ : Z → ℝ) z ^ 2 *
          (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∂ν₀) +
      (1 / 2 * ‖synthesis Φ P ν₀ (u - weightedCoeffLp Φ P f ν₀ lam β ρ)‖ ^ 2 +
        lam / 2 * ∫ z, ((u - weightedCoeffLp Φ P f ν₀ lam β ρ : Lp ℝ 2 ν₀) : Z → ℝ) z ^ 2 *
          (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∂ν₀) := by
  set v := weightedCoeffLp Φ P f ν₀ lam β ρ with hv_def
  set d := u - v with hd_def
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  set m := meanAmpFun Φ P f lam ρ with hm_def
  set Zt := hiddenPartition Φ P f ν₀ lam β ρ with hZt_def
  have hwm : Measurable w := measurable_hiddenDensity Φ P f ν₀ ρ
  have hmm : Measurable m := measurable_meanAmpFun Φ P f ρ
  have hwinv : ∀ z, ‖(w z)⁻¹‖ ≤ Zt := fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (hiddenDensity_inv_le Φ P ν₀ f hlam hβ ρ hρ hmin hf z).1]
    exact (hiddenDensity_inv_le Φ P ν₀ f hlam hβ ρ hρ hmin hf z).2
  have hmb : ∀ z, ‖m z‖ ≤ ‖f‖ / lam := fun z => by
    rw [Real.norm_eq_abs]; exact abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin z
  /-- Integrability of the weighted squares and of the cross term. -/
  have hint : ∀ x : Lp ℝ 2 ν₀, Integrable (fun z => (x : Z → ℝ) z ^ 2 * (w z)⁻¹) ν₀ := fun x =>
    (Lp.memLp x).integrable_sq.mul_bdd hwm.inv.aestronglyMeasurable (ae_of_all _ hwinv)
  have hdm : Integrable (fun z => (d : Z → ℝ) z * m z) ν₀ :=
    ((Lp.memLp d).integrable one_le_two).mul_bdd hmm.aestronglyMeasurable (ae_of_all _ hmb)
  /-- Step 1: the weighted integral splits, since `v w⁻¹ = m`. -/
  have hsplit : ∫ z, (u : Z → ℝ) z ^ 2 * (w z)⁻¹ ∂ν₀ =
      ∫ z, (d : Z → ℝ) z ^ 2 * (w z)⁻¹ ∂ν₀ + 2 * ∫ z, (d : Z → ℝ) z * m z ∂ν₀ +
        ∫ z, (v : Z → ℝ) z ^ 2 * (w z)⁻¹ ∂ν₀ := by
    have hI1 : Integrable (fun z => (d : Z → ℝ) z ^ 2 * (w z)⁻¹ + 2 * ((d : Z → ℝ) z * m z)) ν₀ :=
      (hint d).add (hdm.const_mul 2)
    have hpt : (fun z => (u : Z → ℝ) z ^ 2 * (w z)⁻¹) =ᵐ[ν₀] fun z =>
        ((d : Z → ℝ) z ^ 2 * (w z)⁻¹ + 2 * ((d : Z → ℝ) z * m z)) +
          (v : Z → ℝ) z ^ 2 * (w z)⁻¹ := by
      filter_upwards [Lp.coeFn_sub u v, coeFn_weightedCoeffLp Φ P f ν₀ lam β ρ] with z h1 h2
      have hw0 : w z ≠ 0 := (hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z).ne'
      have hww : w z * (w z)⁻¹ = 1 := mul_inv_cancel₀ hw0
      have hd : (d : Z → ℝ) z = u z - v z := by rw [hd_def, h1, Pi.sub_apply]
      have hv : (v : Z → ℝ) z = w z * m z := h2
      rw [hd, hv]
      linear_combination (2 * (u : Z → ℝ) z * m z - 2 * w z * m z ^ 2) * hww
    rw [integral_congr_ae hpt, integral_add hI1 (hint v), integral_add (hint d) (hdm.const_mul 2),
      integral_const_mul]
  /-- Step 2: the cross term is `⟪d, T₀ v − S* f + λ m⟫ = 0` by the normal equation. -/
  have hcross : ⟪synthesis Φ P ν₀ d, synthesis Φ P ν₀ v - f⟫ +
      lam * ∫ z, (d : Z → ℝ) z * m z ∂ν₀ = 0 := by
    have hdm' : ∫ z, (d : Z → ℝ) z * m z ∂ν₀ = ⟪d, meanAmpLp Φ P f lam ν₀ ρ⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ((coeFn_meanAmpLp' Φ P f (lam := lam) ν₀ ρ).mono fun z hz => ?_)
      change (d : Z → ℝ) z * m z = ⟪(d : Z → ℝ) z, (meanAmpLp Φ P f lam ν₀ ρ : Z → ℝ) z⟫
      rw [hz, hm_def]
      simp [mul_comm]
    rw [hdm', ← real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
      ← inner_add_right, map_sub]
    have h0 : ContinuousLinearMap.adjoint (synthesis Φ P ν₀) (synthesis Φ P ν₀ v) -
        ContinuousLinearMap.adjoint (synthesis Φ P ν₀) f + lam • meanAmpLp Φ P f lam ν₀ ρ = 0 := by
      have := (weighted_normal_equation Φ P ν₀ f hlam hβ ρ hρ hmin hf).1
      rw [T₀_apply] at this
      change synthesisAdjoint Φ P ν₀ (synthesis Φ P ν₀ v) - synthesisAdjoint Φ P ν₀ f +
        lam • meanAmpLp Φ P f lam ν₀ ρ = 0
      rw [← this]; abel
    rw [h0, inner_zero_right]
  /-- Step 3: expand the square of the residual. -/
  have hS : synthesis Φ P ν₀ u - f = synthesis Φ P ν₀ d + (synthesis Φ P ν₀ v - f) := by
    rw [hd_def, map_sub]; abel
  rw [hS, norm_add_sq_real, hsplit]
  linear_combination hcross

/-- **`lem:weighted-normal-equation` (3), minimality.** `J_w(v) ≤ J_w(u)` for every `u`. -/
theorem weighted_tikhonov_isMin (u : Lp ℝ 2 ν₀) :
    1 / 2 * ‖synthesis Φ P ν₀ (weightedCoeffLp Φ P f ν₀ lam β ρ) - f‖ ^ 2 +
        lam / 2 * ∫ z, (weightedCoeffLp Φ P f ν₀ lam β ρ : Z → ℝ) z ^ 2 *
          (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∂ν₀ ≤
      1 / 2 * ‖synthesis Φ P ν₀ u - f‖ ^ 2 +
        lam / 2 * ∫ z, (u : Z → ℝ) z ^ 2 * (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹ ∂ν₀ := by
  rw [weighted_tikhonov_identity Φ P ν₀ f hlam hβ ρ hρ hmin hf u]
  refine le_add_of_nonneg_right (add_nonneg (by positivity) (mul_nonneg (by positivity) ?_))
  exact integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (hiddenDensity_inv_le Φ P ν₀ f hlam hβ ρ hρ hmin hf z).1.le

omit hlam hβ [IsProbabilityMeasure ρ] hρ hmin hf in
/-- `v − m* = (w − 1) m*` in `L²(ν₀)`. -/
theorem weightedCoeffLp_sub_meanAmpLp (lam β : ℝ) (ρ : Measure (ℝ × Z)) :
    weightedCoeffLp Φ P f ν₀ lam β ρ - meanAmpLp Φ P f lam ν₀ ρ =
      weightDeviationLp Φ P f ν₀ lam β ρ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (weightedCoeffLp Φ P f ν₀ lam β ρ) (meanAmpLp Φ P f lam ν₀ ρ),
    coeFn_weightedCoeffLp Φ P f ν₀ lam β ρ, coeFn_meanAmpLp' Φ P f (lam := lam) ν₀ ρ,
    coeFn_weightDeviationLp Φ P f ν₀ lam β ρ] with z h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]
  ring

/-- **`lem:weighted-normal-equation` (4), the difference from `u_λ`.**
`(T₀ + λ)(v − u_λ) = λ (w − 1) m*` and `‖v − u_λ‖_{L²(ν₀)} ≤ Ξ`. -/
@[blueprint "lem:weighted-normal-equation-diff"
  (statement := /-- \emph{(Difference from $u_\lambda$.)}
    $(T_0+\lambda)(v-u_\lambda)=\lambda(1-w^{-1})v=\lambda(w-1)m^*$ and
    $\|v-u_\lambda\|_{L^2(\nu_0)}\le\|(w-1)m^*\|_{L^2(\nu_0)}=\Xi$.
    (Subtract $(T_0+\lambda)u_\lambda=S_{\nu_0}^*f$ from the weighted normal equation, and use
    $\|\lambda(T_0+\lambda)^{-1}\|\le1$.) -/)]
theorem weightedCoeffLp_sub_tikhonovSolution :
    T₀ Φ P ν₀ (weightedCoeffLp Φ P f ν₀ lam β ρ - tikhonovSolution Φ P ν₀ lam f) +
        lam • (weightedCoeffLp Φ P f ν₀ lam β ρ - tikhonovSolution Φ P ν₀ lam f) =
      lam • weightDeviationLp Φ P f ν₀ lam β ρ ∧
    ‖weightedCoeffLp Φ P f ν₀ lam β ρ - tikhonovSolution Φ P ν₀ lam f‖ ≤
      weightDeviation Φ P f ν₀ lam β ρ := by
  have e1 := (weighted_normal_equation Φ P ν₀ f hlam hβ ρ hρ hmin hf).1
  have e2 := T₀_tikhonovSolution_add_smul Φ P ν₀ lam f hlam
  set v := weightedCoeffLp Φ P f ν₀ lam β ρ
  set ul := tikhonovSolution Φ P ν₀ lam f
  set mLp := meanAmpLp Φ P f lam ν₀ ρ
  have h : T₀ Φ P ν₀ (v - ul) + lam • (v - ul) = lam • weightDeviationLp Φ P f ν₀ lam β ρ := by
    rw [← weightedCoeffLp_sub_meanAmpLp Φ P ν₀ f lam β ρ, map_sub, smul_sub, smul_sub]
    have : T₀ Φ P ν₀ v - T₀ Φ P ν₀ ul + (lam • v - lam • ul) =
        (T₀ Φ P ν₀ v + lam • mLp) - (T₀ Φ P ν₀ ul + lam • ul) + (lam • v - lam • mLp) := by abel
    rw [this, e1, e2, sub_self, zero_add]
  exact ⟨h, norm_le_of_add_smul_eq_smul_of_isPositive (T₀_isPositive Φ P ν₀) lam hlam h⟩

end WeightedNormalEquation

/-! ### Pointwise deviation of the weight (`lem:weight-deviation`) -/

section WeightDeviation

variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
  (hf : Representable Φ P ν₀ f)
include hlam hβ hρ hmin hf

/-- **`lem:weight-deviation` (1).** With `ζ = κ m*²/2` and `ζ₀ = κ‖u†‖²/2`: pointwise
`e^{−ζ₀} ≤ 1/Z̃ ≤ w ≤ e^{ζ}`, `|w − 1| ≤ ζ e^{ζ} + ζ₀` and `|1 − w⁻¹| ≤ ζ + e^{ζ₀} − 1`. -/
@[blueprint "lem:weight-deviation-pointwise"
  (statement := /-- Assume the hypotheses of Lemma~\ref{lem:weighted-normal-equation-eq} and (R).
    Then $w=q^{-1}e^{\zeta}$ with $q=Z_*/Z_0=\tilde Z$, and pointwise
    \[
      e^{-\zeta_0}\le q^{-1}\le w(z)\le e^{\zeta(z)},\qquad
      |w(z)-1|\le\zeta(z)e^{\zeta(z)}+\zeta_0,\qquad
      |1-w(z)^{-1}|\le\zeta(z)+e^{\zeta_0}-1\le\zeta(z)+\zeta_0e^{\zeta_0}.
    \]
    ($1\le q\le e^{\zeta_0}$; $e^{\zeta}-1\le\zeta e^{\zeta}$; $1-q^{-1}\le\log q\le\zeta_0$;
    $1-e^{-\zeta}\le\zeta$.) -/)]
theorem hiddenDensity_deviation_bounds (z : Z) :
    Real.exp (-(lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)) ≤
        1 / hiddenPartition Φ P f ν₀ lam β ρ ∧
      1 / hiddenPartition Φ P f ν₀ lam β ρ ≤ hiddenDensity Φ P f ν₀ lam β ρ z ∧
      hiddenDensity Φ P f ν₀ lam β ρ z ≤ Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2) ∧
      |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ≤
        lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2 *
            Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2) +
          lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 ∧
      |1 - (hiddenDensity Φ P f ν₀ lam β ρ z)⁻¹| ≤
        lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2 +
          (Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) - 1) := by
  obtain ⟨hZ1, hZ2⟩ := hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf
  set Zt := hiddenPartition Φ P f ν₀ lam β ρ with hZt_def
  set ζ := lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2 with hζ_def
  set ζ₀ := lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 with hζ₀_def
  have hZpos : 0 < Zt := by linarith
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ₀0 : 0 ≤ ζ₀ := by positivity
  obtain ⟨hw1, hw2, hw0⟩ := hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ hZ1 z
  simp only [← hZt_def, ← hζ_def] at hw1 hw2 hw0
  set w := hiddenDensity Φ P f ν₀ lam β ρ z with hw_def
  have hexpζ : 1 ≤ Real.exp ζ := Real.one_le_exp hζ0
  have hexpζ₀ : 1 ≤ Real.exp ζ₀ := Real.one_le_exp hζ₀0
  /-- `e^{−ζ₀} ≤ 1/Z̃` since `Z̃ ≤ e^{ζ₀}`. -/
  have h1 : Real.exp (-ζ₀) ≤ 1 / Zt := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hZpos hZ2
  /-- `1 − 1/Z̃ ≤ log Z̃ ≤ ζ₀`. -/
  have hlog : 1 - 1 / Zt ≤ ζ₀ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hZpos)
    rw [Real.log_inv] at h
    have h' := (Real.log_le_iff_le_exp hZpos).mpr hZ2
    rw [one_div]; linarith
  /-- `w⁻¹ = Z̃ e^{−ζ}`. -/
  have hwinv : w⁻¹ = Zt * Real.exp (-ζ) := by
    rw [hw_def, hiddenDensity, inv_div, div_eq_mul_inv, ← Real.exp_neg]
  have hexpneg : Real.exp (-ζ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexpneg' : 1 - ζ ≤ Real.exp (-ζ) := by linarith [Real.add_one_le_exp (-ζ)]
  refine ⟨h1, hw1, hw2, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have : 1 / Zt - 1 ≤ w - 1 := by linarith
      have h0 : 0 ≤ ζ * Real.exp ζ := mul_nonneg hζ0 (Real.exp_pos _).le
      linarith
    · have := Real.exp_sub_one_le_mul_exp ζ
      linarith
  · rw [abs_le, hwinv]
    constructor
    · have : Zt * Real.exp (-ζ) ≤ Zt := by
        calc Zt * Real.exp (-ζ) ≤ Zt * 1 := mul_le_mul_of_nonneg_left hexpneg hZpos.le
          _ = Zt := mul_one _
      linarith
    · have : Real.exp (-ζ) ≤ Zt * Real.exp (-ζ) := by
        calc Real.exp (-ζ) = 1 * Real.exp (-ζ) := (one_mul _).symm
          _ ≤ Zt * Real.exp (-ζ) := mul_le_mul_of_nonneg_right hZ1 (Real.exp_pos _).le
      linarith

/-- **`lem:weight-deviation` (2), pointwise.**
`|(w − 1) m*| ≤ (κ/2)|m*|³ e^{κ m*²/2} + (κ/2)‖u†‖² |m*|`. -/
@[blueprint "lem:weight-deviation-pointwise-m"
  (statement := /-- Pointwise,
    $|(w-1)m^*|(z)\le\frac\kappa2|m^*(z)|^3e^{\kappa m^*(z)^2/2}
    +\frac\kappa2\|u^\dagger\|^2|m^*(z)|$
    (insert $\zeta=\frac\kappa2m^{*2}$, $\zeta_0=\frac\kappa2\|u^\dagger\|^2$ into the bound on
    $|w-1|$ and multiply by $|m^*|$). -/)]
theorem abs_hiddenDensity_sub_one_mul_meanAmpFun_le (z : Z) :
    |(hiddenDensity Φ P f ν₀ lam β ρ z - 1) * meanAmpFun Φ P f lam ρ z| ≤
      lam / β / 2 * |meanAmpFun Φ P f lam ρ z| ^ 3 *
          Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2) +
        lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 * |meanAmpFun Φ P f lam ρ z| := by
  have h := (hiddenDensity_deviation_bounds Φ P ν₀ f hlam hβ ρ hρ hmin hf z).2.2.2.1
  rw [abs_mul]
  calc |hiddenDensity Φ P f ν₀ lam β ρ z - 1| * |meanAmpFun Φ P f lam ρ z|
      ≤ (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2 *
            Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2) +
          lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) * |meanAmpFun Φ P f lam ρ z| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := by rw [← sq_abs (meanAmpFun Φ P f lam ρ z)]; ring

/-- **`lem:weight-deviation` (2), the bound on `Ξ`.**
`Ξ ≤ (κ/2)(‖m*³ e^{κ m*²/2}‖_{L²(ν₀)} + ‖u†‖² ‖m*‖_{L²(ν₀)})`. -/
@[blueprint "lem:weight-deviation-Xi"
  (statement := /-- $\Xi\le\frac\kappa2\bigl(\|m^{*3}e^{\kappa m^{*2}/2}\|_{L^2(\nu_0)}
    +\|u^\dagger\|^2\,\|m^*\|_{L^2(\nu_0)}\bigr)$ (triangle inequality in $L^2(\nu_0)$ applied
    to the pointwise bound of Lemma~\ref{lem:weight-deviation-pointwise-m}). -/)]
theorem weightDeviation_le :
    weightDeviation Φ P f ν₀ lam β ρ ≤
      lam / β / 2 * ((eLpNorm (fun z => |meanAmpFun Φ P f lam ρ z| ^ 3 *
          Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2)) 2 ν₀).toReal +
        ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 * ‖meanAmpLp Φ P f lam ν₀ ρ‖) := by
  set m := meanAmpFun Φ P f lam ρ with hm_def
  have hmm : Measurable m := measurable_meanAmpFun Φ P f ρ
  have hmb := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  set φ₁ : Z → ℝ := fun z => |m z| ^ 3 * Real.exp (lam / β / 2 * m z ^ 2) with hφ₁
  set φ₂ : Z → ℝ := fun z => |m z| with hφ₂
  have hφ₁m : MemLp φ₁ 2 ν₀ := by
    refine memLp_two_of_forall_abs_le
      ((hmm.abs.pow_const 3).mul ((hmm.pow_const 2).const_mul _).exp)
      (C := (‖f‖ / lam) ^ 3 * Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2)) fun z => ?_
    rw [hφ₁]
    simp only
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hmb z) 3)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
      (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmb z) 2
  have hφ₂m : MemLp φ₂ 2 ν₀ :=
    memLp_two_of_forall_abs_le hmm.abs (C := ‖f‖ / lam) fun z => by
      rw [hφ₂]; simp only; rw [abs_abs]; exact hmb z
  set c₁ := lam / β / 2 with hc₁
  set c₂ := lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hφ₁0 : ∀ z, 0 ≤ φ₁ z := fun z => mul_nonneg (pow_nonneg (abs_nonneg _) 3) (Real.exp_pos _).le
  have hφ₂0 : ∀ z, 0 ≤ φ₂ z := fun z => abs_nonneg _
  /-- Step 1: `Ξ ≤ ‖c₁ φ₁ + c₂ φ₂‖` by pointwise domination. -/
  have h1 : weightDeviation Φ P f ν₀ lam β ρ ≤ ‖c₁ • hφ₁m.toLp φ₁ + c₂ • hφ₂m.toLp φ₂‖ := by
    refine Lp.norm_le_norm_of_ae_abs_le _ _ ?_
    filter_upwards [coeFn_weightDeviationLp Φ P f ν₀ lam β ρ,
      Lp.coeFn_add (c₁ • hφ₁m.toLp φ₁) (c₂ • hφ₂m.toLp φ₂), Lp.coeFn_smul c₁ (hφ₁m.toLp φ₁),
      Lp.coeFn_smul c₂ (hφ₂m.toLp φ₂), MemLp.coeFn_toLp hφ₁m, MemLp.coeFn_toLp hφ₂m]
      with z h0 h1 h2 h3 h4 h5
    rw [h0, h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul,
      smul_eq_mul]
    have hb := abs_hiddenDensity_sub_one_mul_meanAmpFun_le Φ P ν₀ f hlam hβ ρ hρ hmin hf z
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hc₁0 (hφ₁0 z)) (mul_nonneg hc₂0 (hφ₂0 z)))]
    calc |(hiddenDensity Φ P f ν₀ lam β ρ z - 1) * m z|
        ≤ lam / β / 2 * |m z| ^ 3 * Real.exp (lam / β / 2 * m z ^ 2) +
          lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 * |m z| := hb
      _ = c₁ * φ₁ z + c₂ * φ₂ z := by rw [hφ₁, hφ₂, hc₁, hc₂]; ring
  /-- Step 2: the triangle inequality and `‖ |m*| ‖ = ‖m*‖`. -/
  have h2 : ‖hφ₂m.toLp φ₂‖ = ‖meanAmpLp Φ P f lam ν₀ ρ‖ := by
    rw [meanAmpLp_eq_toLp, Lp.norm_toLp, Lp.norm_toLp, hφ₂]
    congr 1
    exact eLpNorm_norm (fun z => m z)
  calc weightDeviation Φ P f ν₀ lam β ρ ≤ ‖c₁ • hφ₁m.toLp φ₁ + c₂ • hφ₂m.toLp φ₂‖ := h1
    _ ≤ ‖c₁ • hφ₁m.toLp φ₁‖ + ‖c₂ • hφ₂m.toLp φ₂‖ := norm_add_le _ _
    _ = c₁ * (eLpNorm φ₁ 2 ν₀).toReal + c₂ * ‖meanAmpLp Φ P f lam ν₀ ρ‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc₁0,
          abs_of_nonneg hc₂0, h2, Lp.norm_toLp]
    _ = _ := by rw [hc₂]; ring

/-- **`lem:weight-deviation` (3).** `‖m*‖_{L²(ν₀)} ≤ Z̃^{1/2} ‖m*‖_{L²(ν*)} ≤ e^{ζ₀/2} ‖u†‖`. -/
@[blueprint "lem:weight-deviation-norm"
  (statement := /-- $\|m^*\|_{L^2(\nu_0)}\le q^{1/2}\|m^*\|_{L^2(\nu^*)}
    \le e^{\zeta_0/2}\|u^\dagger\|$
    ($\int m^{*2}\dd\nu_0=\int m^{*2}w^{-1}\dd\nu^*\le q\|m^*\|^2_{L^2(\nu^*)}$,
    $\|m^*\|_{L^2(\nu^*)}\le\|u^\dagger\|$ and $q\le e^{\zeta_0}$). -/)]
theorem norm_meanAmpLp_ref_le :
    ‖meanAmpLp Φ P f lam ν₀ ρ‖ ≤
        Real.sqrt (hiddenPartition Φ P f ν₀ lam β ρ) * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ∧
      ‖meanAmpLp Φ P f lam ν₀ ρ‖ ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ := by
  obtain ⟨h1, h2⟩ := norm_sq_meanAmpLp_ref_le Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hZ1 := (hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf).1
  constructor
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact h1
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
    exact h2

end WeightDeviation

/-! ### The sup-norm bound of order `λ^{-1/2}` (`lem:sqrt-lambda-sup`) -/

section SqrtLambdaSup

/-- **`lem:sqrt-lambda-sup` (1).** For a representer `h` of `f` with respect to `ν`,
`sup_z |R_{λ,ν} f (z)| ≤ ‖h‖_{L²(ν)}/(2√λ)`. -/
@[blueprint "lem:sqrt-lambda-sup-general"
  (statement := /-- For every $\nu\in\calP(Z)$ and $f\in\ran S_\nu$,
    $\sup_{z\in Z}|\Rlam\nu f(z)|\le\|S_\nu^\dagger f\|_{L^2(\nu)}/(2\sqrt\lambda)$; more
    generally the bound holds with $\|h\|_{L^2(\nu)}$ for every representer $h$ of $f$.
    (With $g:=(K_\nu+\lambda)^{-1}f$, $|\Rlam\nu f(z)|\le\|g\|$ and
    $\|S_\nu^*g\|^2+\lambda\|g\|^2=\langle(K_\nu+\lambda)g,g\rangle=\langle h,S_\nu^*g\rangle
    \le\|h\|\|S_\nu^*g\|$, hence $\lambda\|g\|^2\le\|h\|^2/4$.) -/)]
theorem abs_regRidgelet_le_of_synthesis_eq (ν : Measure Z) [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 0 < lam) (f : Lp ℝ 2 P) {h : Lp ℝ 2 ν} (hh : synthesis Φ P ν h = f) (z : Z) :
    |regRidgelet Φ P ν lam f z| ≤ ‖h‖ / (2 * Real.sqrt lam) := by
  set g := kernelResolvent Φ P ν lam f with hg_def
  have hg : kernelOp Φ P ν g + lam • g = f := kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f
  have hne : ContinuousLinearMap.adjoint (synthesisAdjoint Φ P ν) (synthesisAdjoint Φ P ν g) +
      lam • g = ContinuousLinearMap.adjoint (synthesisAdjoint Φ P ν) h := by
    rw [synthesisAdjoint, ContinuousLinearMap.adjoint_adjoint]
    exact hg.trans hh.symm
  obtain ⟨hb, -⟩ := bounds_of_normal_eq lam (synthesisAdjoint Φ P ν) hlam hne
  have hgle : ‖g‖ ≤ ‖h‖ / (2 * Real.sqrt lam) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hlam.le, le_div_iff₀ (by positivity)]
    nlinarith
  exact (abs_analysis_le Φ P g z).trans hgle

/-- **`lem:sqrt-lambda-sup` (1), with the minimum-norm representer.** -/
theorem abs_regRidgelet_le_of_representable (ν : Measure Z) [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 0 < lam) {f : Lp ℝ 2 P} (hf : Representable Φ P ν f) (z : Z) :
    |regRidgelet Φ P ν lam f z| ≤ ‖canonicalRidgelet Φ P ν f‖ / (2 * Real.sqrt lam) :=
  abs_regRidgelet_le_of_synthesis_eq Φ P ν hlam f (synthesis_canonicalRidgelet Φ P ν hf) z

variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-- `m* = R_{λ,ν*} f` as functions on `Z` (`thm:m1` (c)). -/
theorem meanAmpFun_eq_regRidgelet :
    meanAmpFun Φ P f lam ρ = regRidgelet Φ P (hiddenMarginal ρ) lam f := by
  have h4 := (krr_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2.2.2
  funext z
  simp only [meanAmpFun]
  rw [h4]
  field_simp

variable (hf : Representable Φ P ν₀ f)
include hf

/-- **`lem:sqrt-lambda-sup` (2).** `sup_z |m*(z)| ≤ Z̃^{1/2}‖u†‖/(2√λ) ≤ e^{ζ₀/2}‖u†‖/(2√λ)` and
`sup_z ζ(z) ≤ e^{ζ₀}‖u†‖²/(8β) =: ζ_β`. -/
@[blueprint "lem:sqrt-lambda-sup-mstar"
  (statement := /-- For $m^*=\Rlam{\nu^*}f$,
    \[
      \sup_{z\in Z}|m^*(z)|\le\frac1{2\sqrt\lambda}\Bigl\|\frac{u^\dagger}w\Bigr\|_{L^2(\nu^*)}
      \le\frac{q^{1/2}\|u^\dagger\|}{2\sqrt\lambda}
      \le\frac{e^{\zeta_0/2}\|u^\dagger\|}{2\sqrt\lambda},
      \qquad
      \sup_z\zeta(z)\le\frac{e^{\zeta_0}\|u^\dagger\|^2}{8\beta}=:\zeta_\beta .
    \]
    ($h:=u^\dagger/w\in L^2(\nu^*)$ with $\|h\|^2_{L^2(\nu^*)}=\int u^{\dagger2}w^{-1}\dd\nu_0
    \le q\|u^\dagger\|^2$ and $S_{\nu^*}h=S_{\nu_0}u^\dagger=f$; apply
    Lemma~\ref{lem:sqrt-lambda-sup-general}.) -/)]
theorem abs_meanAmpFun_le_sqrt (z : Z) :
    |meanAmpFun Φ P f lam ρ z| ≤
        Real.sqrt (hiddenPartition Φ P f ν₀ lam β ρ) * ‖canonicalRidgelet Φ P ν₀ f‖ /
          (2 * Real.sqrt lam) ∧
      |meanAmpFun Φ P f lam ρ z| ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ / (2 * Real.sqrt lam) ∧
      lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2 ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / (8 * β) := by
  obtain ⟨hZ1, hZ2⟩ := hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf
  set u := canonicalRidgelet Φ P ν₀ f with hu_def
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  set Zt := hiddenPartition Φ P f ν₀ lam β ρ with hZt_def
  have hZpos : 0 < Zt := by linarith
  have hwm : Measurable w := measurable_hiddenDensity Φ P f ν₀ ρ
  have hu : Measurable (u : Z → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hwpos : ∀ z, 0 < w z := hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hwinv : ∀ z, (w z)⁻¹ ≤ Zt := fun z =>
    (hiddenDensity_inv_le Φ P ν₀ f hlam hβ ρ hρ hmin hf z).2
  /-- Step 1: `h := u†/w ∈ L²(ν*)`, via `∫ w (u†/w)² dν₀ = ∫ u†² w⁻¹ dν₀ ≤ Z̃ ‖u†‖²`. -/
  have hpt : ∀ z, w z * ((u : Z → ℝ) z / w z) ^ 2 = (u : Z → ℝ) z ^ 2 * (w z)⁻¹ := fun z => by
    have := (hwpos z).ne'
    field_simp
  have hint : Integrable (fun z => w z * ((u : Z → ℝ) z / w z) ^ 2) ν₀ := by
    refine ((Lp.memLp u).integrable_sq.const_mul Zt).mono'
      (hwm.mul ((hu.div hwm).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, hpt z,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_pos.mpr (hwpos z)).le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hwinv z) (sq_nonneg _)
  have hmeas : AEStronglyMeasurable (fun z => (u : Z → ℝ) z / w z) (hiddenMarginal ρ) :=
    (hu.div hwm).aestronglyMeasurable
  have hmem : MemLp (fun z => (u : Z → ℝ) z / w z) 2 (hiddenMarginal ρ) := by
    rw [memLp_two_iff_integrable_sq hmeas,
      hiddenMarginal_eq_withDensity_hiddenDensity Φ P f ν₀ hlam hβ ρ hρ hmin hf,
      integrable_withDensity_iff_integrable_smul₀' hwm.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hwpos z).le]
  set hLp := hmem.toLp fun z => (u : Z → ℝ) z / w z with hhLp
  have hnorm : ‖hLp‖ ^ 2 ≤ Zt * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq, integral_congr_ae ((MemLp.coeFn_toLp hmem).mono fun z hz => by
      rw [hz]), integral_hiddenMarginal_eq Φ P f ν₀ hlam hβ ρ hρ hmin hf, norm_sq_eq_integral_sq,
      ← integral_const_mul]
    refine integral_mono hint ((Lp.memLp u).integrable_sq.const_mul Zt) fun z => ?_
    simp only
    rw [hpt z, mul_comm]
    exact mul_le_mul_of_nonneg_right (hwinv z) (sq_nonneg _)
  have hnorm' : ‖hLp‖ ≤ Real.sqrt Zt * ‖u‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hZpos.le]
    exact hnorm
  /-- Step 2: `S_{ν*} h = S_{ν₀} u† = f`. -/
  have hSu : synthesis Φ P ν₀ u = f := synthesis_canonicalRidgelet Φ P ν₀ hf
  have hfae : (f : X → ℝ) =ᵐ[P] synthesisFun Φ ν₀ u := by
    rw [← hSu]; exact coeFn_synthesis Φ P ν₀ u
  have hSh : synthesis Φ P (hiddenMarginal ρ) hLp = f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_synthesis Φ P (hiddenMarginal ρ) hLp, hfae] with x h1 h2
    rw [h1, h2, synthesisFun_congr_ae Φ (MemLp.coeFn_toLp hmem)]
    unfold synthesisFun
    rw [integral_hiddenMarginal_eq Φ P f ν₀ hlam hβ ρ hρ hmin hf]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have := (hwpos z).ne'
    rw [← hw_def]
    field_simp
  /-- Step 3: apply the general bound and insert `Z̃ ≤ e^{ζ₀}`. -/
  have hR := abs_regRidgelet_le_of_synthesis_eq Φ P (hiddenMarginal ρ) hlam f hSh z
  rw [← meanAmpFun_eq_regRidgelet Φ P ν₀ f hlam hβ ρ hρ hmin] at hR
  have hs : 0 < 2 * Real.sqrt lam := by positivity
  have hb1 : |meanAmpFun Φ P f lam ρ z| ≤ Real.sqrt Zt * ‖u‖ / (2 * Real.sqrt lam) :=
    hR.trans (div_le_div_of_nonneg_right hnorm' hs.le)
  have hsqrt : Real.sqrt Zt ≤ Real.exp (lam / β / 2 * ‖u‖ ^ 2 / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt hZ2
  have hb2 : |meanAmpFun Φ P f lam ρ z| ≤
      Real.exp (lam / β / 2 * ‖u‖ ^ 2 / 2) * ‖u‖ / (2 * Real.sqrt lam) :=
    hb1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)) hs.le)
  refine ⟨hb1, hb2, ?_⟩
  /-- `ζ = (κ/2) m*² ≤ (κ/2) Z̃‖u†‖²/(4λ) = Z̃‖u†‖²/(8β) ≤ e^{ζ₀}‖u†‖²/(8β)`. -/
  have hm2 : meanAmpFun Φ P f lam ρ z ^ 2 ≤ Zt * ‖u‖ ^ 2 / (4 * lam) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hb1 2
    rw [sq_abs, div_pow, mul_pow, mul_pow, Real.sq_sqrt hZpos.le, Real.sq_sqrt hlam.le] at this
    calc meanAmpFun Φ P f lam ρ z ^ 2 ≤ Zt * ‖u‖ ^ 2 / (2 ^ 2 * lam) := this
      _ = Zt * ‖u‖ ^ 2 / (4 * lam) := by norm_num
  calc lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2
      ≤ lam / β / 2 * (Zt * ‖u‖ ^ 2 / (4 * lam)) := mul_le_mul_of_nonneg_left hm2 (by positivity)
    _ = Zt * ‖u‖ ^ 2 / (8 * β) := by field_simp; ring
    _ ≤ Real.exp (lam / β / 2 * ‖u‖ ^ 2) * ‖u‖ ^ 2 / (8 * β) := by gcongr

end SqrtLambdaSup

end LeanTends2Ridgelet
