import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Resolvent
import LeanTends2Ridgelet.Setting.HeavyTail
import LeanTends2Ridgelet.Rates.Tikhonov

/-!
# The resolvent quadratic form: monotonicity, limits and stability in the kernel

Section 12.4 of the paper, the abstract (hidden-law independent) parts of `lem:range-sqrt`,
`thm:order-of-limits-L` and `thm:limit-ridgelet`, for the resolvent quadratic form
`Q^ν_λ(f) = ⟪f, (K_ν + λ)⁻¹ f⟫` (`Qlam`, `Setting/Resolvent`) and the Tikhonov solution
`u_λ = S*(K_ν + λ)⁻¹ f` (`tikhonovSolution`):

* the identities `Q^ν_λ(f) = ⟪K_ν g, g⟫ + λ‖g‖² = ‖u_λ‖² + λ‖g‖²` for `g = (K_ν + λ)⁻¹ f`
  (`Qlam_eq_norm_sq_add`) and `½‖S_ν u_λ − f‖² + (λ/2)‖u_λ‖² = (λ/2) Q^ν_λ(f)`
  (`tikhonov_value_eq`): `(λ/2) Q^ν_λ(f)` is the minimum of the Tikhonov functional
  (`Qlam_le_tikhonov`), so `Q^ν_λ(f) ≤ ‖u‖²` for every `u` with `S_ν u = f`
  (`Qlam_le_of_synthesis_eq`);
* `lem:range-sqrt`, \eqref{eq:Q-monotone}: `λ ↦ Q^ν_λ(f)` is nonincreasing (`Qlam_antitone`);
  under (R), `Q^ν_λ(f) → ‖S_ν† f‖²` as `λ ↓ 0` (`tendsto_Qlam_of_representable`, from the
  Tikhonov convergence `u_λ → u†`, `tendsto_tikhonovSolution`); if `f ∉ ran S_ν` then
  `Q^ν_λ(f) → +∞` (`tendsto_Qlam_atTop_of_not_representable`).  The divergence is proved
  without spectral theory or weak compactness: if `Q^ν_λ(f)` stayed bounded, the strong
  convexity estimate `‖u_{λ'} − u_λ‖² ≤ Q_{λ'}(f) − Q_λ(f)` (`λ' ≤ λ`, `norm_tikhonov_sub_sq_le`)
  and the monotone convergence of `Q_λ(f)` would make `u_λ` Cauchy, with limit `u`, and
  `‖S_ν u_λ − f‖² ≤ λ Q_λ(f) → 0` gives `S_ν u = f`;
* `thm:order-of-limits-L` (a): the resolvent identity
  `(K₁ + λ)⁻¹ − (K₂ + λ)⁻¹ = (K₁ + λ)⁻¹ (K₂ − K₁) (K₂ + λ)⁻¹` (`resolvent_sub_eq`) and
  `|Q^ν_λ(f) − Q^{ν'}_λ(f)| ≤ λ⁻² ‖K_ν − K_{ν'}‖ ‖f‖²` (`abs_Qlam_sub_le`), for the kernel
  operators of two feature/hidden-law pairs on the same `L²(P_X)`;
* `thm:limit-ridgelet` (a): `sup_z |R_{λ,ν} f(z) − R_{λ,ν'} f(z)| ≤ λ⁻² ‖K_ν − K_{ν'}‖ ‖f‖`
  (`abs_regRidgelet_sub_le`; the analysis map `S*` does not depend on the hidden law);
* the kernel-to-operator bound `‖K_ν − K_{ν'}‖ ≤ sup_{x,x'} |k_ν(x,x') − k_{ν'}(x,x')|` with
  `k_ν(x,x') = ∫ φ_z(x) φ_z(x') ν(dz)` (`norm_kernelOp_sub_le_of_kernel_le`), from the integral
  representation `K_ν g(x) = ∫ k_ν(x,x') g(x') P(dx')` (`coeFn_kernelOp_eq_integral_kernel`,
  Fubini) and `∫|g| dP ≤ ‖g‖`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ### The resolvent identity for two operators -/

section AbstractResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The resolvent identity.** If `R₁ (A₁ + λ) = id` and `(A₂ + λ) R₂ = id`, then
`R₁ − R₂ = R₁ (A₂ − A₁) R₂`. -/
@[blueprint "lem:ht-resolvent-identity"
  (statement := /-- Let $A_1,A_2,R_1,R_2$ be bounded operators on a Hilbert space and
    $\lambda\in\R$ with $R_1(A_1+\lambda)=\mathrm{id}$ and $(A_2+\lambda)R_2=\mathrm{id}$. Then
    $R_1-R_2=R_1(A_2-A_1)R_2$. -/)]
theorem resolvent_sub_eq (A₁ A₂ R₁ R₂ : E →L[ℝ] E) (lam : ℝ)
    (h₁ : R₁ ∘L (A₁ + lam • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E)
    (h₂ : (A₂ + lam • ContinuousLinearMap.id ℝ E) ∘L R₂ = ContinuousLinearMap.id ℝ E) :
    R₁ - R₂ = R₁ ∘L (A₂ - A₁) ∘L R₂ := by
  ext f
  have e₂ : A₂ (R₂ f) + lam • R₂ f = f := by
    have := congrArg (fun T : E →L[ℝ] E => T f) h₂
    simpa using this
  have e₁ : R₁ (A₁ (R₂ f) + lam • R₂ f) = R₂ f := by
    have := congrArg (fun T : E →L[ℝ] E => T (R₂ f)) h₁
    simpa using this
  have e₁' : R₁ (A₁ (R₂ f)) = R₂ f - lam • R₁ (R₂ f) := by
    rw [map_add, map_smul] at e₁
    exact eq_sub_of_add_eq e₁
  have e₂' : A₂ (R₂ f) = f - lam • R₂ f := eq_sub_of_add_eq e₂
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply,
    map_sub, e₁', e₂', map_sub, map_smul]
  abel

/-- The norm bound of the resolvent identity: with `‖R₁‖, ‖R₂‖ ≤ 1/λ`,
`‖R₁ − R₂‖ ≤ ‖A₁ − A₂‖/λ²`. -/
@[blueprint "lem:ht-resolvent-norm"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:ht-resolvent-identity} with
    $\lambda>0$ and $\|R_1\|,\|R_2\|\le1/\lambda$,
    $\|R_1-R_2\|\le\|R_1\|\,\|A_1-A_2\|\,\|R_2\|\le\lambda^{-2}\|A_1-A_2\|$. -/)]
theorem norm_resolvent_sub_le (A₁ A₂ R₁ R₂ : E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (h₁ : R₁ ∘L (A₁ + lam • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E)
    (h₂ : (A₂ + lam • ContinuousLinearMap.id ℝ E) ∘L R₂ = ContinuousLinearMap.id ℝ E)
    (hR₁ : ‖R₁‖ ≤ 1 / lam) (hR₂ : ‖R₂‖ ≤ 1 / lam) :
    ‖R₁ - R₂‖ ≤ ‖A₁ - A₂‖ / lam ^ 2 := by
  rw [resolvent_sub_eq A₁ A₂ R₁ R₂ lam h₁ h₂]
  have hinv : 0 ≤ 1 / lam := by positivity
  calc ‖R₁ ∘L (A₂ - A₁) ∘L R₂‖ ≤ ‖R₁‖ * ‖(A₂ - A₁) ∘L R₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R₁‖ * (‖A₂ - A₁‖ * ‖R₂‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 / lam * (‖A₂ - A₁‖ * (1 / lam)) := by gcongr
    _ = ‖A₁ - A₂‖ / lam ^ 2 := by rw [norm_sub_rev]; field_simp

/-- The quadratic forms of two resolvents differ by at most `λ⁻² ‖A₁ − A₂‖ ‖f‖²`. -/
@[blueprint "lem:ht-resolvent-quadratic"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:ht-resolvent-norm}, for every $f$,
    $|\langle f,R_1f\rangle-\langle f,R_2f\rangle|\le\lambda^{-2}\|A_1-A_2\|\,\|f\|^2$. -/)]
theorem abs_inner_resolvent_sub_le (A₁ A₂ R₁ R₂ : E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (h₁ : R₁ ∘L (A₁ + lam • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E)
    (h₂ : (A₂ + lam • ContinuousLinearMap.id ℝ E) ∘L R₂ = ContinuousLinearMap.id ℝ E)
    (hR₁ : ‖R₁‖ ≤ 1 / lam) (hR₂ : ‖R₂‖ ≤ 1 / lam) (f : E) :
    |⟪f, R₁ f⟫ - ⟪f, R₂ f⟫| ≤ ‖A₁ - A₂‖ / lam ^ 2 * ‖f‖ ^ 2 := by
  have h := norm_resolvent_sub_le A₁ A₂ R₁ R₂ hlam h₁ h₂ hR₁ hR₂
  calc |⟪f, R₁ f⟫ - ⟪f, R₂ f⟫| = |⟪f, (R₁ - R₂) f⟫| := by rw [sub_apply, inner_sub_right]
    _ ≤ ‖f‖ * ‖(R₁ - R₂) f‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖R₁ - R₂‖ * ‖f‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖f‖ * (‖A₁ - A₂‖ / lam ^ 2 * ‖f‖) := by gcongr
    _ = ‖A₁ - A₂‖ / lam ^ 2 * ‖f‖ ^ 2 := by ring

end AbstractResolvent

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

/-! ### Stability of the resolvent, of `Q_λ` and of `R_{λ,ν}` in the kernel operator -/

section Stability

variable (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- The resolvent identity for two kernel operators on the same `L²(P)`:
`(K_ν + λ)⁻¹ − (K_{ν'} + λ)⁻¹ = (K_ν + λ)⁻¹ (K_{ν'} − K_ν) (K_{ν'} + λ)⁻¹`. -/
theorem kernelResolvent_sub_eq :
    kernelResolvent Φ P ν lam - kernelResolvent Φ' P ν' lam =
      kernelResolvent Φ P ν lam ∘L (kernelOp Φ' P ν' - kernelOp Φ P ν) ∘L
        kernelResolvent Φ' P ν' lam :=
  resolvent_sub_eq _ _ _ _ lam (kernelResolvent_comp_kernelOp_add_smul Φ P ν lam hlam)
    (kernelOp_add_smul_comp_kernelResolvent Φ' P ν' lam hlam)

/-- `‖(K_ν + λ)⁻¹ − (K_{ν'} + λ)⁻¹‖ ≤ λ⁻² ‖K_ν − K_{ν'}‖`. -/
theorem norm_kernelResolvent_sub_le :
    ‖kernelResolvent Φ P ν lam - kernelResolvent Φ' P ν' lam‖ ≤
      ‖kernelOp Φ P ν - kernelOp Φ' P ν'‖ / lam ^ 2 :=
  norm_resolvent_sub_le _ _ _ _ hlam (kernelResolvent_comp_kernelOp_add_smul Φ P ν lam hlam)
    (kernelOp_add_smul_comp_kernelResolvent Φ' P ν' lam hlam)
    (norm_kernelResolvent_le Φ P ν lam hlam) (norm_kernelResolvent_le Φ' P ν' lam hlam)

/-- **`thm:order-of-limits-L` (a), abstract form.** For two feature/hidden-law pairs with
kernel operators `K_ν`, `K_{ν'}` on the same `L²(P_X)`,
`|Q^ν_λ(f) − Q^{ν'}_λ(f)| ≤ λ⁻² ‖K_ν − K_{ν'}‖ ‖f‖²`. -/
@[blueprint "thm:order-of-limits-L-a"
  (statement := /-- Let $K_\nu=S_\nu S_\nu^*$ and $K_{\nu'}=S_{\nu'}S_{\nu'}^*$ be the kernel
    operators of two (feature map, hidden law) pairs on the same $L^2(P_X)$, $\lambda>0$ and
    $f\in L^2(P_X)$. Then
    $|Q^\nu_\lambda(f)-Q^{\nu'}_\lambda(f)|\le\lambda^{-2}\|K_\nu-K_{\nu'}\|\,\|f\|^2$.
    In the setting of Theorem~\ref{thm:order-of-limits-L}, $K_\nu=K^{(L)}$, $K_{\nu'}=K^{(\infty)}$
    and $\|K^{(L)}-K^{(\infty)}\|\le\eps_L$, this is
    $|Q^{(L)}_\lambda(f)-Q^{(\infty)}_\lambda(f)|\le\lambda^{-2}\eps_L\|f\|^2$.
    (Resolvent identity $(A+\lambda)^{-1}-(B+\lambda)^{-1}=(A+\lambda)^{-1}(B-A)(B+\lambda)^{-1}$
    and $\|(K+\lambda)^{-1}\|\le\lambda^{-1}$.) -/)]
theorem abs_Qlam_sub_le (f : Lp ℝ 2 P) :
    |Qlam Φ P ν lam f - Qlam Φ' P ν' lam f| ≤
      ‖kernelOp Φ P ν - kernelOp Φ' P ν'‖ / lam ^ 2 * ‖f‖ ^ 2 :=
  abs_inner_resolvent_sub_le _ _ _ _ hlam (kernelResolvent_comp_kernelOp_add_smul Φ P ν lam hlam)
    (kernelOp_add_smul_comp_kernelResolvent Φ' P ν' lam hlam)
    (norm_kernelResolvent_le Φ P ν lam hlam) (norm_kernelResolvent_le Φ' P ν' lam hlam) f

omit hlam in
/-- The analysis map is additive on `L²(P)`: `S*(r − r') = S* r − S* r'` pointwise. -/
theorem analysis_sub (r r' : Lp ℝ 2 P) (z : Z) :
    analysis Φ P ((r - r' : Lp ℝ 2 P) : X → ℝ) z = analysis Φ P r z - analysis Φ P r' z := by
  rw [analysis_congr_ae Φ P (Lp.coeFn_sub r r')]
  simp only [analysis, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_feature_mul Φ P ((Lp.memLp r).integrable one_le_two) z)
    (integrable_feature_mul Φ P ((Lp.memLp r').integrable one_le_two) z)

/-- **`thm:limit-ridgelet` (a), abstract form.** For two hidden laws `ν`, `ν'` and the same
feature map, `|R_{λ,ν} f(z) − R_{λ,ν'} f(z)| ≤ λ⁻² ‖K_ν − K_{ν'}‖ ‖f‖` for every `z`: the two
hidden laws enter `R_{λ,ν} f = S*(K_ν + λ)⁻¹ f` only through the kernel operator. -/
@[blueprint "thm:limit-ridgelet-a"
  (statement := /-- For $\lambda>0$, $f\in L^2(P_X)$ and two hidden laws $\nu,\nu'\in\calP(Z)$,
    $\Rlam{\nu}f=S^*(K_\nu+\lambda)^{-1}f$ and $\Rlam{\nu'}f=S^*(K_{\nu'}+\lambda)^{-1}f$ are
    bounded functions on $Z$ with
    $\sup_{z\in Z}|\Rlam{\nu}f(z)-\Rlam{\nu'}f(z)|\le\lambda^{-2}\|K_\nu-K_{\nu'}\|\,\|f\|$.
    With $\nu=\nu_0^{(L)}$, $\nu'$ the limit law and $\|K^{(L)}-K^{(\infty)}\|\le\eps_L$ this is
    \eqref{eq:limit-regularized}. ($\|S^*r\|_\infty\le\|r\|_{L^2(P_X)}$,
    Lemma~\ref{lem:operators}(2), and Theorem~\ref{thm:order-of-limits-L-a}.) -/)]
theorem abs_regRidgelet_sub_le (ν' : Measure Z) [IsProbabilityMeasure ν'] (f : Lp ℝ 2 P) (z : Z) :
    |regRidgelet Φ P ν lam f z - regRidgelet Φ P ν' lam f z| ≤
      ‖kernelOp Φ P ν - kernelOp Φ P ν'‖ / lam ^ 2 * ‖f‖ := by
  unfold regRidgelet
  rw [← analysis_sub]
  calc |analysis Φ P ((kernelResolvent Φ P ν lam f - kernelResolvent Φ P ν' lam f : Lp ℝ 2 P) :
          X → ℝ) z|
      ≤ ‖kernelResolvent Φ P ν lam f - kernelResolvent Φ P ν' lam f‖ := abs_analysis_le Φ P _ z
    _ = ‖(kernelResolvent Φ P ν lam - kernelResolvent Φ P ν' lam) f‖ := by rw [sub_apply]
    _ ≤ ‖kernelResolvent Φ P ν lam - kernelResolvent Φ P ν' lam‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖kernelOp Φ P ν - kernelOp Φ P ν'‖ / lam ^ 2 * ‖f‖ := by
        gcongr; exact norm_kernelResolvent_sub_le Φ P ν Φ ν' hlam

end Stability

section StabilitySequence

variable {ι : Type*} {l : Filter ι} (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν']

/-- **`thm:order-of-limits-L` (a), limit form.** If `‖K_{ν_L} − K_{ν'}‖ → 0` along a filter,
then `Q^{ν_L}_λ(f) → Q^{ν'}_λ(f)` for every `λ > 0` and `f`. -/
@[blueprint "thm:order-of-limits-L-a-limit"
  (statement := /-- If $\|K_{
u_L}-K_{
u'}\|	o0$ along a filter in $L$, then for every
    $\lambda>0$ and $f\in L^2(P_X)$, $Q^{
u_L}_\lambda(f)	o Q^{
u'}_\lambda(f)$
    (Theorem~
ef{thm:order-of-limits-L-a}). -/)]
theorem tendsto_Qlam_of_tendsto_norm_kernelOp_sub (ν : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (ν i)] {lam : ℝ} (hlam : 0 < lam)
    (hK : Tendsto (fun i => ‖kernelOp Φ P (ν i) - kernelOp Φ' P ν'‖) l (𝓝 0)) (f : Lp ℝ 2 P) :
    Tendsto (fun i => Qlam Φ P (ν i) lam f) l (𝓝 (Qlam Φ' P ν' lam f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i => ‖kernelOp Φ P (ν i) - kernelOp Φ' P ν'‖ / lam ^ 2 * ‖f‖ ^ 2)
    (fun i => norm_nonneg _) (fun i => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_Qlam_sub_le Φ P (ν i) Φ' ν' hlam f
  · have := (hK.div_const (lam ^ 2)).mul_const (‖f‖ ^ 2)
    simpa using this

end StabilitySequence

/-! ### The identities for `Q_λ` and the Tikhonov value -/

section Identities

variable {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 P)
include hlam

/-- `Q^ν_λ(f) = ⟪K_ν g, g⟫ + λ ‖g‖²` with `g = (K_ν + λ)⁻¹ f`. -/
theorem Qlam_eq_inner_add :
    Qlam Φ P ν lam f = ⟪kernelOp Φ P ν (kernelResolvent Φ P ν lam f), kernelResolvent Φ P ν lam f⟫
      + lam * ‖kernelResolvent Φ P ν lam f‖ ^ 2 := by
  unfold Qlam
  set g := kernelResolvent Φ P ν lam f with hg
  have h : kernelOp Φ P ν g + lam • g = f := kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f
  calc ⟪f, g⟫ = ⟪kernelOp Φ P ν g + lam • g, g⟫ := by rw [h]
    _ = ⟪kernelOp Φ P ν g, g⟫ + lam * ‖g‖ ^ 2 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `Q^ν_λ(f) = ‖u_λ‖²_{L²(ν)} + λ ‖g‖²_{L²(P)}` with `g = (K_ν + λ)⁻¹ f` and
`u_λ = S_ν* g` the Tikhonov solution. -/
@[blueprint "lem:ht-Q-identity"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$, with $g=(K_\nu+\lambda)^{-1}f$ and
    $u_\lambda=S_\nu^*g=\Rlam\nu f$,
    $Q^\nu_\lambda(f)=\langle K_\nu g,g\rangle+\lambda\|g\|^2=\|u_\lambda\|^2_{L^2(\nu)}
    +\lambda\|g\|^2_{L^2(P_X)}\ge0$. ($f=(K_\nu+\lambda)g$ and
    $\langle K_\nu g,g\rangle=\|S_\nu^*g\|^2$.) -/)]
theorem Qlam_eq_norm_sq_add :
    Qlam Φ P ν lam f = ‖tikhonovSolution Φ P ν lam f‖ ^ 2 +
      lam * ‖kernelResolvent Φ P ν lam f‖ ^ 2 := by
  rw [Qlam_eq_inner_add Φ P ν hlam f, inner_kernelOp_eq_norm_sq]; rfl

/-- `Q^ν_λ(f) ≥ 0`. -/
theorem Qlam_nonneg : 0 ≤ Qlam Φ P ν lam f := by
  rw [Qlam_eq_norm_sq_add Φ P ν hlam f]; positivity

/-- The residual of the Tikhonov solution: `S_ν u_λ − f = −λ g`, `g = (K_ν + λ)⁻¹ f`. -/
theorem synthesis_tikhonovSolution_sub :
    synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f = -(lam • kernelResolvent Φ P ν lam f) := by
  have h := kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f
  rw [kernelOp, ContinuousLinearMap.comp_apply] at h
  rw [tikhonovSolution]
  exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h, sub_self])

/-- **`prop:energy-no-R` (b), the Tikhonov value.**
`½‖S_ν u_λ − f‖² + (λ/2)‖u_λ‖² = (λ/2) Q^ν_λ(f)` for `u_λ = S_ν*(K_ν + λ)⁻¹ f`. -/
@[blueprint "prop:energy-no-R-b"
  (statement := /-- For $\lambda>0$, $f\in L^2(P_X)$ and $u_\lambda:=S_\nu^*(K_\nu+\lambda)^{-1}f
    =\Rlam\nu f$, one has $S_\nu u_\lambda-f=-\lambda(K_\nu+\lambda)^{-1}f$ and
    $\frac12\|S_\nu u_\lambda-f\|^2+\frac\lambda2\|u_\lambda\|^2
    =\frac\lambda2\langle f,(K_\nu+\lambda)^{-1}(\lambda+K_\nu)(K_\nu+\lambda)^{-1}f\rangle
    =\frac\lambda2Q^\nu_\lambda(f)$; by Lemma~\ref{lem:operators}(4) this is the minimum of the
    Tikhonov functional $u\mapsto\frac12\|S_\nu u-f\|^2+\frac\lambda2\|u\|^2$ over $L^2(\nu)$. -/)]
theorem tikhonov_value_eq :
    1 / 2 * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 +
        lam / 2 * ‖tikhonovSolution Φ P ν lam f‖ ^ 2 = lam / 2 * Qlam Φ P ν lam f := by
  rw [synthesis_tikhonovSolution_sub Φ P ν hlam f, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hlam, Qlam_eq_norm_sq_add Φ P ν hlam f]
  ring

/-- `Q^ν_λ(f) = λ⁻¹‖S_ν u_λ − f‖² + ‖u_λ‖²`. -/
theorem Qlam_eq_tikhonov :
    Qlam Φ P ν lam f = lam⁻¹ * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 +
      ‖tikhonovSolution Φ P ν lam f‖ ^ 2 := by
  have h := tikhonov_value_eq Φ P ν hlam f
  field_simp
  linarith

/-- `(λ/2) Q^ν_λ(f) ≤ ½‖S_ν u − f‖² + (λ/2)‖u‖²` for every `u ∈ L²(ν)`: the Tikhonov value is
the minimum. -/
theorem Qlam_le_tikhonov (u : Lp ℝ 2 ν) :
    lam / 2 * Qlam Φ P ν lam f ≤ 1 / 2 * ‖synthesis Φ P ν u - f‖ ^ 2 + lam / 2 * ‖u‖ ^ 2 := by
  rw [← tikhonov_value_eq Φ P ν hlam f]
  exact tikhonov_isMin Φ P ν lam hlam f u

/-- **`lem:range-sqrt`, the upper bound.** `Q^ν_λ(f) ≤ ‖u‖²` for every `u` with `S_ν u = f`;
in particular `Q^ν_λ(f) ≤ ‖S_ν† f‖²` under (R). -/
@[blueprint "lem:range-sqrt-le"
  (statement := /-- For $\lambda>0$ and every $u\in L^2(\nu)$ with $S_\nu u=f$,
    $Q^\nu_\lambda(f)\le\|u\|^2_{L^2(\nu)}$; under (R), $Q^\nu_\lambda(f)\le\|S_\nu^\dagger f\|^2$.
    (Take $u$ in the Tikhonov minimum, Proposition~\ref{prop:energy-no-R-b}:
    $\frac\lambda2Q^\nu_\lambda(f)\le\frac12\|S_\nu u-f\|^2+\frac\lambda2\|u\|^2
    =\frac\lambda2\|u\|^2$.) -/)]
theorem Qlam_le_of_synthesis_eq {u : Lp ℝ 2 ν} (hu : synthesis Φ P ν u = f) :
    Qlam Φ P ν lam f ≤ ‖u‖ ^ 2 := by
  have h := Qlam_le_tikhonov Φ P ν hlam f u
  rw [hu, sub_self, norm_zero] at h
  have h2 : lam / 2 * Qlam Φ P ν lam f ≤ lam / 2 * ‖u‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Under (R), `Q^ν_λ(f) ≤ ‖S_ν† f‖²`. -/
theorem Qlam_le_norm_canonicalRidgelet_sq (hf : Representable Φ P ν f) :
    Qlam Φ P ν lam f ≤ ‖canonicalRidgelet Φ P ν f‖ ^ 2 :=
  Qlam_le_of_synthesis_eq Φ P ν hlam f (synthesis_canonicalRidgelet Φ P ν hf)

omit hlam in
/-- For a representer `u` of `f`, `Q^ν_λ(f) = ⟪u, u_λ⟫_{L²(ν)}`. -/
theorem Qlam_eq_inner_tikhonov {u : Lp ℝ 2 ν} (hu : synthesis Φ P ν u = f) :
    Qlam Φ P ν lam f = ⟪u, tikhonovSolution Φ P ν lam f⟫ := by
  rw [Qlam, tikhonovSolution, synthesisAdjoint, ContinuousLinearMap.adjoint_inner_right, hu]

/-- **`lem:range-sqrt`, \eqref{eq:Q-monotone}, monotonicity.** `λ ↦ Q^ν_λ(f)` is nonincreasing
on `(0, ∞)`. -/
@[blueprint "lem:range-sqrt-monotone"
  (statement := /-- For $0<\lambda\le\lambda'$, $Q^\nu_{\lambda'}(f)\le Q^\nu_\lambda(f)$: the map
    $\lambda\mapsto Q^\nu_\lambda(f)$ is nonincreasing. (Without spectral theory:
    $Q^\nu_\lambda(f)=\min_u[\lambda^{-1}\|S_\nu u-f\|^2+\|u\|^2]$ by
    Proposition~\ref{prop:energy-no-R-b}, and the functional is pointwise nonincreasing in
    $\lambda$.) -/)]
theorem Qlam_antitone {lam' : ℝ} (hle : lam ≤ lam') :
    Qlam Φ P ν lam' f ≤ Qlam Φ P ν lam f := by
  have hlam' : 0 < lam' := hlam.trans_le hle
  /-- Step 1: test the `λ'`-Tikhonov minimum with `u_λ`. -/
  have h1 := Qlam_le_tikhonov Φ P ν hlam' f (tikhonovSolution Φ P ν lam f)
  /-- Step 2: `λ'⁻¹ ≤ λ⁻¹` and the identity for `Q_λ`. -/
  have h2 := Qlam_eq_tikhonov Φ P ν hlam f
  have hres : 0 ≤ ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 := sq_nonneg _
  have h3 : lam' / 2 * Qlam Φ P ν lam' f ≤ lam' / 2 * Qlam Φ P ν lam f := by
    rw [h2]
    have : lam' / 2 * (lam⁻¹ * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 +
        ‖tikhonovSolution Φ P ν lam f‖ ^ 2) =
        lam' / (2 * lam) * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 +
          lam' / 2 * ‖tikhonovSolution Φ P ν lam f‖ ^ 2 := by
      field_simp
    rw [this]
    have hhalf : 1 / 2 ≤ lam' / (2 * lam) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hhalf hres]
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- **The Cauchy estimate.** For `0 < λ' ≤ λ`, `‖u_{λ'} − u_λ‖² ≤ Q_{λ'}(f) − Q_λ(f)` (strong
convexity of the `λ`-Tikhonov functional at its minimizer `u_λ`, tested with `u_{λ'}`). -/
@[blueprint "lem:ht-tikhonov-cauchy"
  (statement := /-- For $0<\lambda'\le\lambda$,
    $\|u_{\lambda'}-u_\lambda\|^2_{L^2(\nu)}\le Q^\nu_{\lambda'}(f)-Q^\nu_\lambda(f)$.
    (The identity $J_\lambda(u)=J_\lambda(u_\lambda)+\frac12\|S_\nu(u-u_\lambda)\|^2
    +\frac\lambda2\|u-u_\lambda\|^2$ of Lemma~\ref{lem:operators}(4) with $u=u_{\lambda'}$,
    $J_\lambda(u_\lambda)=\frac\lambda2Q^\nu_\lambda(f)$ and
    $J_\lambda(u_{\lambda'})\le\frac\lambda{\lambda'}J_{\lambda'}(u_{\lambda'})
    =\frac\lambda2Q^\nu_{\lambda'}(f)$.) -/)]
theorem norm_tikhonov_sub_sq_le {lam' : ℝ} (hlam' : 0 < lam') (hle : lam' ≤ lam) :
    ‖tikhonovSolution Φ P ν lam' f - tikhonovSolution Φ P ν lam f‖ ^ 2 ≤
      Qlam Φ P ν lam' f - Qlam Φ P ν lam f := by
  have h := tikhonov_eq Φ P ν lam hlam f (tikhonovSolution Φ P ν lam' f)
  change 1 / 2 * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2 +
      lam / 2 * ‖tikhonovSolution Φ P ν lam' f‖ ^ 2 =
    (1 / 2 * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 +
      lam / 2 * ‖tikhonovSolution Φ P ν lam f‖ ^ 2) +
    (1 / 2 * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f - tikhonovSolution Φ P ν lam f)‖ ^ 2 +
      lam / 2 * ‖tikhonovSolution Φ P ν lam' f - tikhonovSolution Φ P ν lam f‖ ^ 2) at h
  rw [tikhonov_value_eq Φ P ν hlam f] at h
  have h' := Qlam_eq_tikhonov Φ P ν hlam' f
  have hres : 0 ≤ ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2 := sq_nonneg _
  have hS : 0 ≤
      ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f - tikhonovSolution Φ P ν lam f)‖ ^ 2 :=
    sq_nonneg _
  /-- `½‖S u_{λ'} − f‖² ≤ (λ/(2λ'))‖S u_{λ'} − f‖²` since `λ' ≤ λ`. -/
  have hhalf : 1 / 2 * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2 ≤
      lam / 2 * (lam'⁻¹ * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2) := by
    have h1 : (1 : ℝ) ≤ lam * lam'⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hlam', one_mul]; exact hle
    have e : lam / 2 * (lam'⁻¹ * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2) =
        lam * lam'⁻¹ / 2 * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hres
  have h3 : lam / 2 * ‖tikhonovSolution Φ P ν lam' f - tikhonovSolution Φ P ν lam f‖ ^ 2 ≤
      lam / 2 * (Qlam Φ P ν lam' f - Qlam Φ P ν lam f) := by
    have e : lam / 2 * (Qlam Φ P ν lam' f - Qlam Φ P ν lam f) =
        lam / 2 * (lam'⁻¹ * ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam' f) - f‖ ^ 2) +
          lam / 2 * ‖tikhonovSolution Φ P ν lam' f‖ ^ 2 - lam / 2 * Qlam Φ P ν lam f := by
      rw [h']; ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

end Identities

/-! ### The limit `λ ↓ 0` under (R): `u_λ → S_ν† f` and `Q_λ(f) → ‖S_ν† f‖²` -/

section Representable

variable (f : Lp ℝ 2 P)

/-- `ker T₀ = ker S_ν` (`⟪T₀ u, u⟫ = ‖S_ν u‖²`). -/
theorem ker_T₀_eq_ker_synthesis :
    (T₀ Φ P ν : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).ker = (synthesis Φ P ν : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 P).ker := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    have h1 := inner_T₀_eq_norm_sq Φ P ν u
    rw [h, inner_zero_left] at h1
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1.symm)
  · intro h
    rw [T₀_apply, h, map_zero]

/-- `S_ν† f` lies in the closure of the range of `T₀ = S_ν* S_ν`
(`(ker S_ν)ᗮ = (ker T₀)ᗮ = closure (ran T₀)`, `T₀` being self-adjoint). -/
theorem canonicalRidgelet_mem_closure_range_T₀ :
    canonicalRidgelet Φ P ν f ∈
      ((T₀ Φ P ν : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).range).topologicalClosure := by
  have h := canonicalRidgelet_mem_orthogonal Φ P ν f
  rw [← ker_T₀_eq_ker_synthesis, ContinuousLinearMap.orthogonal_ker,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (T₀_isSelfAdjoint Φ P ν)] at h
  exact h

/-- **Tikhonov convergence.** Under (R), `u_λ = R_{λ,ν} f → S_ν† f` in `L²(ν)` as `λ ↓ 0`
(`u_λ − u† = −λ(T₀ + λ)⁻¹ u†`, `u† ∈ closure (ran T₀)`, and the contractions
`‖λ(T₀ + λ)⁻¹‖ ≤ 1`, `‖λ(T₀ + λ)⁻¹ T₀‖ ≤ λ`). -/
@[blueprint "lem:ht-tikhonov-convergence"
  (statement := /-- Assume (R). Then $u_\lambda=\Rlam\nu f\to S_\nu^\dagger f$ in $L^2(\nu)$ as
    $\lambda\downarrow0$. (By Lemma~\ref{lem:tikhonov-rate-identity},
    $u_\lambda-u^\dagger=-\lambda(T_0+\lambda)^{-1}u^\dagger$; $u^\dagger\in(\ker S_\nu)^\perp
    =\overline{\ran T_0}$, so for $\eps>0$ write $u^\dagger=(u^\dagger-T_0w)+T_0w$ with
    $\|u^\dagger-T_0w\|<\eps$; then $\|\lambda(T_0+\lambda)^{-1}(u^\dagger-T_0w)\|\le\eps$ and
    $\|\lambda(T_0+\lambda)^{-1}T_0w\|\le\lambda\|w\|$.) -/)]
theorem tendsto_tikhonovSolution (hf : Representable Φ P ν f) :
    Tendsto (fun lam => tikhonovSolution Φ P ν lam f) (𝓝[>] 0) (𝓝 (canonicalRidgelet Φ P ν f)) := by
  set u := canonicalRidgelet Φ P ν f with hu
  have hA := T₀_isPositive Φ P ν
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  /-- Step 1: approximate `u†` by `T₀ w` within `ε/2`. -/
  have hmem := canonicalRidgelet_mem_closure_range_T₀ Φ P ν f
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨b, hb, hub⟩ := hmem (ε / 2) (by positivity)
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hb
  refine ⟨ε / (2 * (‖w‖ + 1)), by positivity, fun lam hlam hdist => ?_⟩
  have hlam : 0 < lam := hlam
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam] at hdist
  /-- Step 2: the decomposition `u_λ − u† = d₁ + d₂` with `(T₀ + λ) d₁ = −λ(u† − T₀ w)` and
  `(T₀ + λ) d₂ = −λ T₀ w`. -/
  obtain ⟨e, he⟩ := exists_equiv_add_smul_of_isPositive hA lam hlam
  have he' : ∀ x, e x = T₀ Φ P ν x + lam • x := fun x => by
    change (e : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) x = _
    rw [he]; rfl
  set d₁ := e.symm (-(lam • (u - T₀ Φ P ν w))) with hd₁
  set d₂ := e.symm (-(lam • T₀ Φ P ν w)) with hd₂
  have hsum : tikhonovSolution Φ P ν lam f - u = d₁ + d₂ := by
    apply e.injective
    rw [map_add, hd₁, hd₂, e.apply_symm_apply, e.apply_symm_apply, he']
    have h := T₀_tikhonovSolution_sub_canonicalRidgelet Φ P ν lam f hlam hf
    rw [← hu] at h
    rw [h, neg_smul, smul_sub]
    abel
  have hd₁' : ‖d₁‖ ≤ ‖u - T₀ Φ P ν w‖ := by
    rw [← norm_neg (u - T₀ Φ P ν w)]
    refine norm_le_of_add_smul_eq_smul_of_isPositive hA lam hlam (r := -(u - T₀ Φ P ν w)) ?_
    rw [← he', hd₁, e.apply_symm_apply, smul_neg]
  have hd₂' : ‖d₂‖ ≤ lam * ‖w‖ := by
    refine norm_le_of_add_smul_eq_neg_smul_of_isPositive hA lam hlam (g := w) ?_
    rw [← he', hd₂, e.apply_symm_apply, neg_smul]
  /-- Step 3: `‖u_λ − u†‖ ≤ ε/2 + λ‖w‖ < ε`. -/
  rw [dist_eq_norm, hsum]
  have hw : lam * ‖w‖ < ε / 2 := by
    calc lam * ‖w‖ ≤ lam * (‖w‖ + 1) := by gcongr; linarith
      _ < ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm] at hub
  calc ‖d₁ + d₂‖ ≤ ‖d₁‖ + ‖d₂‖ := norm_add_le _ _
    _ ≤ ‖u - T₀ Φ P ν w‖ + lam * ‖w‖ := add_le_add hd₁' hd₂'
    _ < ε / 2 + ε / 2 := add_lt_add hub hw
    _ = ε := by ring

/-- **`lem:range-sqrt`, \eqref{eq:Q-monotone} under (R).** `Q^ν_λ(f) → ‖S_ν† f‖²` as
`λ ↓ 0` (`Q^ν_λ(f) = ⟪u†, u_λ⟫` and `u_λ → u†`). -/
@[blueprint "lem:range-sqrt-representable"
  (statement := /-- Assume (R). Then $Q^\nu_\lambda(f)\uparrow\|S_\nu^\dagger f\|^2_{L^2(\nu)}$ as
    $\lambda\downarrow0$: $\lambda\mapsto Q^\nu_\lambda(f)$ is nonincreasing, bounded by
    $\|S_\nu^\dagger f\|^2$, and converges to it. ($Q^\nu_\lambda(f)=\langle f,g_\lambda\rangle
    =\langle S_\nu u^\dagger,g_\lambda\rangle=\langle u^\dagger,u_\lambda\rangle$ and
    $u_\lambda\to u^\dagger$, Lemma~\ref{lem:ht-tikhonov-convergence}.) -/)]
theorem tendsto_Qlam_of_representable (hf : Representable Φ P ν f) :
    Tendsto (fun lam => Qlam Φ P ν lam f) (𝓝[>] 0) (𝓝 (‖canonicalRidgelet Φ P ν f‖ ^ 2)) := by
  have h := (tendsto_tikhonovSolution Φ P ν f hf).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := canonicalRidgelet Φ P ν f))
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr' (Filter.Eventually.of_forall fun lam => ?_)
  rw [real_inner_comm]
  exact (Qlam_eq_inner_tikhonov Φ P ν f (synthesis_canonicalRidgelet Φ P ν hf)).symm

end Representable

/-! ### The limit `λ ↓ 0` without (R): `Q_λ(f) → +∞` -/

section NotRepresentable

variable (f : Lp ℝ 2 P)

/-- `‖S_ν u_λ − f‖² ≤ λ Q^ν_λ(f)`. -/
theorem norm_synthesis_tikhonov_sub_sq_le {lam : ℝ} (hlam : 0 < lam) :
    ‖synthesis Φ P ν (tikhonovSolution Φ P ν lam f) - f‖ ^ 2 ≤ lam * Qlam Φ P ν lam f := by
  rw [Qlam_eq_tikhonov Φ P ν hlam f, mul_add, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  nlinarith [sq_nonneg ‖tikhonovSolution Φ P ν lam f‖, hlam]

/-- If `Q^ν_λ(f)` is bounded on `(0, ∞)`, then `f ∈ ran S_ν`: `u_λ` is Cauchy as `λ ↓ 0`
(`norm_tikhonov_sub_sq_le` and the monotone convergence of `Q_λ(f)`), its limit `u` satisfies
`S_ν u = f` since `‖S_ν u_λ − f‖² ≤ λ Q_λ(f) → 0`. -/
@[blueprint "lem:ht-bounded-Q-representable"
  (statement := /-- If $\sup_{\lambda>0}Q^\nu_\lambda(f)<\infty$, then $f\in\ran S_\nu$.
    (Let $\ell:=\sup_{\lambda>0}Q^\nu_\lambda(f)=\lim_{\lambda\downarrow0}Q^\nu_\lambda(f)$. For
    $0<\lambda'\le\lambda\le\lambda_0$, Lemma~\ref{lem:ht-tikhonov-cauchy} gives
    $\|u_{\lambda'}-u_\lambda\|^2\le Q_{\lambda'}-Q_\lambda\le\ell-Q_{\lambda_0}$, so $u_{1/n}$
    is Cauchy in $L^2(\nu)$ with limit $u$; and $\|S_\nu u_\lambda-f\|^2\le\lambda Q_\lambda(f)
    \le\lambda\sup Q\to0$ gives $S_\nu u=f$. No weak compactness is needed.) -/)]
theorem representable_of_bddAbove_Qlam {M : ℝ} (hM : ∀ lam : ℝ, 0 < lam → Qlam Φ P ν lam f ≤ M) :
    Representable Φ P ν f := by
  set s : Set ℝ := (fun lam => Qlam Φ P ν lam f) '' Set.Ioi 0 with hs
  have hsne : s.Nonempty := ⟨_, ⟨1, Set.mem_Ioi.mpr one_pos, rfl⟩⟩
  have hsbdd : BddAbove s := ⟨M, by rintro _ ⟨lam, hlam, rfl⟩; exact hM lam hlam⟩
  set ℓ := sSup s with hℓ
  have hle : ∀ lam : ℝ, 0 < lam → Qlam Φ P ν lam f ≤ ℓ := fun lam hlam =>
    le_csSup hsbdd ⟨lam, hlam, rfl⟩
  /-- Step 1: the sequence `v n = u_{1/(n+1)}` is Cauchy. -/
  set v : ℕ → Lp ℝ 2 ν := fun n => tikhonovSolution Φ P ν (1 / ((n : ℝ) + 1)) f with hv
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨_, ⟨lam₀, hlam₀, rfl⟩, hQ⟩ := exists_lt_of_lt_csSup hsne
      (show ℓ - ε ^ 2 < sSup s by rw [← hℓ]; linarith [pow_pos hε 2])
    have hlam₀ : (0 : ℝ) < lam₀ := hlam₀
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hlam₀
    refine ⟨N, fun m hm n hn => ?_⟩
    /-- For `0 < λ' ≤ λ ≤ λ₀`, `‖u_{λ'} − u_λ‖² ≤ Q_{λ'} − Q_λ ≤ ℓ − Q_{λ₀} < ε²`. -/
    have key : ∀ lam lam' : ℝ, 0 < lam' → lam' ≤ lam → lam ≤ lam₀ →
        dist (tikhonovSolution Φ P ν lam' f) (tikhonovSolution Φ P ν lam f) < ε := by
      intro lam lam' hlam' hle' hle₀
      have hlam : 0 < lam := hlam'.trans_le hle'
      have h1 := norm_tikhonov_sub_sq_le Φ P ν hlam f hlam' hle'
      have h2 := Qlam_antitone Φ P ν hlam f hle₀
      have h3 := hle lam' hlam'
      rw [dist_eq_norm]
      have hsq : ‖tikhonovSolution Φ P ν lam' f - tikhonovSolution Φ P ν lam f‖ ^ 2 < ε ^ 2 := by
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
    have hm' : 1 / ((m : ℝ) + 1) ≤ lam₀ := by
      calc 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ ≤ lam₀ := hN.le
    have hn' : 1 / ((n : ℝ) + 1) ≤ lam₀ := by
      calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ ≤ lam₀ := hN.le
    rcases le_total (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1)) with h | h
    · exact key _ _ (hpos m) h hn'
    · rw [dist_comm]; exact key _ _ (hpos n) h hm'
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  /-- Step 2: `S_ν v n → f`, since `‖S_ν v n − f‖² ≤ λ_n Q_{λ_n}(f) ≤ λ_n M → 0`. -/
  have hM0 : 0 ≤ M := (Qlam_nonneg Φ P ν one_pos f).trans (hM 1 one_pos)
  have hSf : Tendsto (fun n => synthesis Φ P ν (v n)) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n : ℕ, ‖synthesis Φ P ν (v n) - f‖ ≤ Real.sqrt (1 / ((n : ℝ) + 1) * M) := by
      intro n
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      calc ‖synthesis Φ P ν (v n) - f‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) * Qlam Φ P ν (1 / ((n : ℝ) + 1)) f :=
            norm_synthesis_tikhonov_sub_sq_le Φ P ν f (hpos n)
        _ ≤ 1 / ((n : ℝ) + 1) * M := by gcongr; exact hM _ (hpos n)
    have hlim : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1) * M)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const M
      rw [zero_mul] at this
      simpa using this.sqrt
    exact squeeze_zero (fun n => norm_nonneg _) hbound hlim
  /-- Step 3: `S_ν u = f` by uniqueness of limits. -/
  have hSu : Tendsto (fun n => synthesis Φ P ν (v n)) atTop (𝓝 (synthesis Φ P ν u)) :=
    ((synthesis Φ P ν).continuous.tendsto u).comp hu
  exact (representable_iff Φ P ν f).mpr ⟨u, tendsto_nhds_unique hSu hSf⟩

/-- **`lem:range-sqrt`, \eqref{eq:Q-monotone} without (R).** If `f ∉ ran S_ν`, then
`Q^ν_λ(f) → +∞` as `λ ↓ 0`: for every `M` there is `λ₀ > 0` with `Q^ν_λ(f) ≥ M` for all
`0 < λ ≤ λ₀`. -/
@[blueprint "lem:range-sqrt-not-representable"
  (statement := /-- If $f\notin\ran S_\nu$, then $Q^\nu_\lambda(f)\uparrow+\infty$ as
    $\lambda\downarrow0$: for every $M$ there is $\lambda_0>0$ with $Q^\nu_\lambda(f)\ge M$ for
    all $0<\lambda\le\lambda_0$. Together with Lemma~\ref{lem:range-sqrt-representable},
    $\lim_{\lambda\downarrow0}Q^\nu_\lambda(f)<\infty$ if and only if (R) holds for $\nu$.
    (Otherwise $Q^\nu_\lambda(f)$ is bounded on $(0,\infty)$ by monotonicity, and
    Lemma~\ref{lem:ht-bounded-Q-representable} gives $f\in\ran S_\nu$.) -/)]
theorem exists_Qlam_ge_of_not_representable (hf : ¬ Representable Φ P ν f) (M : ℝ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → M ≤ Qlam Φ P ν lam f := by
  by_contra h
  push Not at h
  /-- By monotonicity, `Q_λ(f) < M` for every `λ > 0`. -/
  have hbdd : ∀ lam : ℝ, 0 < lam → Qlam Φ P ν lam f ≤ M := by
    intro lam hlam
    obtain ⟨lam', hlam', hle, hQ⟩ := h lam hlam
    exact (Qlam_antitone Φ P ν hlam' f hle).trans hQ.le
  exact hf (representable_of_bddAbove_Qlam Φ P ν f hbdd)

/-- The filter form: `Q^ν_λ(f) → +∞` as `λ ↓ 0` when `f ∉ ran S_ν`. -/
theorem tendsto_Qlam_atTop_of_not_representable (hf : ¬ Representable Φ P ν f) :
    Tendsto (fun lam => Qlam Φ P ν lam f) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨lam₀, hlam₀, hQ⟩ := exists_Qlam_ge_of_not_representable Φ P ν f hf M
  filter_upwards [Ioc_mem_nhdsGT hlam₀] with lam hlam
  exact hQ lam hlam.1 hlam.2

/-- **`thm:order-of-limits-L` (b), abstract form (`lem:range-sqrt`).** `λ ↦ Q^ν_λ(f)` is
nonincreasing; its limit as `λ ↓ 0` is `‖S_ν† f‖²` if `f ∈ ran S_ν` and `+∞` otherwise. -/
@[blueprint "thm:order-of-limits-L-b"
  (statement := /-- For every $\nu\in\calP(Z)$ and $f\in L^2(P_X)$,
    $\lambda\mapsto Q^\nu_\lambda(f)$ is nonincreasing on $(0,\infty)$, and as $\lambda\downarrow0$,
    $Q^\nu_\lambda(f)\to\|S_\nu^\dagger f\|^2_{L^2(\nu)}$ if $f\in\ran S_\nu$, while
    $Q^\nu_\lambda(f)\to+\infty$ otherwise. For the limit kernel $K^{(\infty)}$ of
    Theorem~\ref{thm:order-of-limits-L}, $\|S_\nu^\dagger f\|^2=\|f\|^2_{\calH_\infty}$ and
    $\ran S_\nu=H^1(-1,1)$ (Theorem~\ref{thm:rkhs-H1}). -/)]
theorem Qlam_limit :
    (∀ lam lam' : ℝ, 0 < lam → lam ≤ lam' → Qlam Φ P ν lam' f ≤ Qlam Φ P ν lam f) ∧
      (Representable Φ P ν f →
        Tendsto (fun lam => Qlam Φ P ν lam f) (𝓝[>] 0) (𝓝 (‖canonicalRidgelet Φ P ν f‖ ^ 2))) ∧
      (¬ Representable Φ P ν f → Tendsto (fun lam => Qlam Φ P ν lam f) (𝓝[>] 0) atTop) :=
  ⟨fun _ _ hlam hle => Qlam_antitone Φ P ν hlam f hle, tendsto_Qlam_of_representable Φ P ν f,
    tendsto_Qlam_atTop_of_not_representable Φ P ν f⟩

end NotRepresentable

/-! ### The kernel-to-operator bound -/

section KernelBound

/-- The integrand `(z, x') ↦ φ_z(x) φ_z(x') g(x')` is integrable on `ν ⊗ P` for `g ∈ L²(P)`. -/
theorem integrable_feature_mul_feature_mul (g : Lp ℝ 2 P) (x : X) :
    Integrable (fun p : Z × X => Φ p.1 x * Φ p.1 p.2 * (g : X → ℝ) p.2) (ν.prod P) := by
  have hg : Integrable (g : X → ℝ) P := (Lp.memLp g).integrable one_le_two
  refine ((integrable_const (1 : ℝ)).mul_prod hg.norm).mono' ?_
    (Filter.Eventually.of_forall fun p => ?_)
  · have h1 : Measurable fun p : Z × X => Φ p.1 x := (Φ.measurable_swap x).comp measurable_fst
    have h2 : Measurable fun p : Z × X => Φ p.1 p.2 := Φ.measurable
    exact ((h1.mul h2).aestronglyMeasurable).mul (Lp.memLp g).aestronglyMeasurable.comp_snd
  · simp only [norm_mul, one_mul]
    calc ‖Φ p.1 x‖ * ‖Φ p.1 p.2‖ * ‖(g : X → ℝ) p.2‖ ≤ 1 * 1 * ‖(g : X → ℝ) p.2‖ := by
          gcongr
          · exact Φ.norm_apply_le_one _ _
          · exact Φ.norm_apply_le_one _ _
      _ = ‖(g : X → ℝ) p.2‖ := by ring

/-- The kernel function `k_ν(x, ·)` is measurable. -/
theorem measurable_kernel_fun (x : X) :
    Measurable fun x' : X => ∫ z, Φ z x * Φ z x' ∂ν := by
  have h : Measurable fun p : X × Z => Φ p.2 x * Φ p.2 p.1 :=
    ((Φ.measurable_swap x).comp measurable_snd).mul (Φ.measurable.comp measurable_swap)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- `|k_ν(x, x')| ≤ 1`. -/
theorem abs_kernel_fun_le_one (x x' : X) : |∫ z, Φ z x * Φ z x' ∂ν| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall
    fun z => ?_)).trans (by simp)
  rw [norm_mul]
  calc ‖Φ z x‖ * ‖Φ z x'‖ ≤ 1 * 1 := by
        gcongr
        · exact Φ.norm_apply_le_one _ _
        · exact Φ.norm_apply_le_one _ _
    _ = 1 := one_mul 1

/-- `x' ↦ k_ν(x, x') g(x')` is integrable for `g ∈ L²(P)`. -/
theorem integrable_kernel_fun_mul (g : Lp ℝ 2 P) (x : X) :
    Integrable (fun x' => (∫ z, Φ z x * Φ z x' ∂ν) * (g : X → ℝ) x') P := by
  have hg : Integrable (g : X → ℝ) P := (Lp.memLp g).integrable one_le_two
  refine hg.bdd_mul (c := 1) (measurable_kernel_fun Φ ν x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x' => ?_)
  rw [Real.norm_eq_abs]; exact abs_kernel_fun_le_one Φ ν x x'

/-- **The integral representation of the kernel operator.**
`K_ν g(x) = ∫ k_ν(x, x') g(x') P(dx')` for `P`-a.e. `x`, with
`k_ν(x, x') = ∫ φ_z(x) φ_z(x') ν(dz)` (`Feature.kernelFun`; Fubini, the integrand being
dominated by `|g(x')|`). -/
@[blueprint "lem:ht-kernel-integral"
  (statement := /-- For $g\in L^2(P_X)$ and $P_X$-a.e.\ $x$,
    $(K_\nu g)(x)=\int_{\calX}k_\nu(x,x')g(x')\,P_X(\dd x')$ with
    $k_\nu(x,x')=\int_Z\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$, $|k_\nu|\le1$. (Fubini in
    $(K_\nu g)(x)=\int_Z\varphi_z(x)\int_{\calX}\varphi_z(x')g(x')\,P_X(\dd x')\,\nu(\dd z)$, the
    integrand being dominated by $|g(x')|$.) -/)]
theorem coeFn_kernelOp_eq_integral_kernel (g : Lp ℝ 2 P) :
    (kernelOp Φ P ν g : X → ℝ) =ᵐ[P]
      fun x => ∫ x', Φ.kernelFun ν x x' * (g : X → ℝ) x' ∂P := by
  refine (coeFn_kernelOp Φ P ν g).trans (Filter.EventuallyEq.of_eq ?_)
  funext x
  have hint := integrable_feature_mul_feature_mul Φ P ν g x
  calc ∫ z, Φ z x * analysis Φ P g z ∂ν
      = ∫ z, ∫ x', Φ z x * Φ z x' * (g : X → ℝ) x' ∂P ∂ν := by
        congr 1; funext z
        unfold analysis
        rw [← integral_const_mul]
        congr 1; funext x'; ring
    _ = ∫ x', ∫ z, Φ z x * Φ z x' * (g : X → ℝ) x' ∂ν ∂P :=
        integral_integral_swap (f := fun z x' => Φ z x * Φ z x' * (g : X → ℝ) x') hint
    _ = ∫ x', (∫ z, Φ z x * Φ z x' ∂ν) * (g : X → ℝ) x' ∂P := by
        congr 1; funext x'
        rw [← integral_mul_const]

/-- **The kernel-to-operator bound.** If `|k_ν(x,x') − k_{ν'}(x,x')| ≤ ε` for all `x, x'`, then
`‖K_ν − K_{ν'}‖ ≤ ε` (for two feature/hidden-law pairs on the same `L²(P_X)`):
`|(K_ν g − K_{ν'} g)(x)| ≤ ε ∫|g| dP ≤ ε‖g‖`. -/
@[blueprint "lem:ht-kernel-to-operator"
  (statement := /-- Let $(\varphi,\nu)$ and $(\varphi',\nu')$ be two feature/hidden-law pairs on
    the same $L^2(P_X)$ with kernels $k_\nu(x,x')=\int\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$ and
    $k_{\nu'}$. If $\sup_{x,x'}|k_\nu(x,x')-k_{\nu'}(x,x')|\le\eps$, then
    $\|K_\nu-K_{\nu'}\|_{L^2(P_X)\to L^2(P_X)}\le\eps$. (By Lemma~\ref{lem:ht-kernel-integral},
    $|(K_\nu g-K_{\nu'}g)(x)|\le\eps\|g\|_{L^1(P_X)}\le\eps\|g\|_{L^2(P_X)}$ for a.e.\ $x$, and
    $P_X$ is a probability measure.) In the setting of Theorem~\ref{thm:kernel-limit},
    $\|K^{(L)}-K^{(\infty)}\|\le\sup_{x,x'\in[-1,1]}|K^{(L)}(x,x')-K^{(\infty)}(x,x')|
    \le\eps_L$. -/)]
theorem norm_kernelOp_sub_le_of_kernel_le (Φ' : Feature X Z') (ν' : Measure Z')
    [IsProbabilityMeasure ν'] {ε : ℝ}
    (hε : ∀ x x', |(∫ z, Φ z x * Φ z x' ∂ν) - ∫ z, Φ' z x * Φ' z x' ∂ν'| ≤ ε) :
    ‖kernelOp Φ P ν - kernelOp Φ' P ν'‖ ≤ ε := by
  have hε0 : 0 ≤ ε := by
    obtain ⟨x⟩ := Measure.nonempty_of_neZero P
    exact (abs_nonneg _).trans (hε x x)
  refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun g => ?_
  rw [sub_apply]
  refine norm_Lp_le_of_ae_abs_le _ (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (kernelOp Φ P ν g) (kernelOp Φ' P ν' g),
    coeFn_kernelOp_eq_integral_kernel Φ P ν g, coeFn_kernelOp_eq_integral_kernel Φ' P ν' g]
    with x hsub h₁ h₂
  simp only [Feature.kernelFun] at h₁ h₂
  rw [hsub, Pi.sub_apply, h₁, h₂, ← integral_sub (integrable_kernel_fun_mul Φ P ν g x)
    (integrable_kernel_fun_mul Φ' P ν' g x)]
  have hg : Integrable (g : X → ℝ) P := (Lp.memLp g).integrable one_le_two
  calc |∫ x', (∫ z, Φ z x * Φ z x' ∂ν) * (g : X → ℝ) x' -
          (∫ z, Φ' z x * Φ' z x' ∂ν') * (g : X → ℝ) x' ∂P|
      ≤ ∫ x', ε * |(g : X → ℝ) x'| ∂P := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hg.abs.const_mul ε)
          (Filter.Eventually.of_forall fun x' => ?_)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hε x x') (abs_nonneg _)
    _ = ε * ∫ x', |(g : X → ℝ) x'| ∂P := integral_const_mul ε _
    _ ≤ ε * ‖g‖ := by gcongr; exact integral_abs_le_norm g

end KernelBound

end LeanTends2Ridgelet
