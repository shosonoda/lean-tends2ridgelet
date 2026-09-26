import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.SourcePower
import LeanTends2Ridgelet.Rates.Main

/-!
# The source condition of general order and the Tikhonov rate

Section 10 of the paper, the source condition (SC$_a$) `u† = T₀^a g₀` for every order `a > 0`
and the Tikhonov rate `lem:tikhonov-rate` under it.  `Rates/Tikhonov` proves the rate only for
`a ∈ {1/2, 1}` (`SourceCondition`, `tikhonov_rate`), where the source condition has an
operator-theoretic description without spectral calculus.  The spectral power `T₀^a`
(`sourcePower`, built from a chosen eigenbasis `T₀Basis` of the compact positive operator
`T₀`) and the source condition `SourceConditionPow` are defined in `Setting/SourcePower`.

* The properties of `T₀^a`: `T₀^1 = T₀`, `(T₀^{1/2})² = T₀`, positivity, `‖T₀^a‖ ≤ 1` and
  `ran T₀^a ⊆ (ker T₀)ᗮ = (ker S_{ν₀})ᗮ` (`sourcePower_mem_orthogonal_ker`, with
  `ker_T₀_eq_ker_synthesis`).
* `SourceConditionPow` contains (R) and identifies `u† = T₀^a g₀`
  (`canonicalRidgelet_eq_sourcePower`).
* `tikhonov_rate_pow`: `‖u_λ − u†‖ ≤ λ^{min(a,1)} G`, `‖S_{ν₀}(u_λ − u†)‖ ≤ λ^{min(a+1/2,1)} G`,
  with exactly the paper's constant (the eigenvalues of `T₀` lie in `[0, 1]`), and the three
  rates of `thm:m4-rate` under (SC$_a$) (`rate_coefficient_pow`, `rate_measure_pow`,
  `rate_realization_pow`).
* Consistency with `SourceCondition`: (SC$_1$) of `Setting/Rates` is (SC$_1$) here since
  `T₀^1 = T₀`, and (SC$_{1/2}$), `f = K_{ν₀} g`, implies (SC$_{1/2}$) here with the same source
  norm (`ran S_{ν₀}* ⊆ ran T₀^{1/2}`, the polar decomposition).
-/

namespace LeanTends2Ridgelet

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-! ### The kernel of `T₀` -/

section Kernel

/-- `ker T₀ = ker S_{ν₀}`, since `⟪T₀ u, u⟫ = ‖S_{ν₀} u‖²`. -/
theorem ker_T₀_eq_ker_synthesis :
    LinearMap.ker (T₀ Φ P ν₀ : Lp ℝ 2 ν₀ →ₗ[ℝ] Lp ℝ 2 ν₀) = (synthesis Φ P ν₀).ker := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    have h1 := inner_T₀_eq_norm_sq Φ P ν₀ u
    rw [h, inner_zero_left] at h1
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1.symm)
  · intro h
    rw [T₀_apply, h, map_zero]

end Kernel

/-! ### The spectral power `T₀^a` -/

section Eigenbasis

variable [MeasurableSpace.CountablyGenerated Z]

/-- `T₀^1 = T₀`. -/
theorem sourcePower_one : sourcePower Φ P ν₀ 1 = T₀ Φ P ν₀ :=
  HilbertBasis.spectralPower_one _ (T₀_T₀Basis Φ P ν₀) (T₀Eigenvalue_nonneg Φ P ν₀)
    (T₀Eigenvalue_le_one Φ P ν₀)

/-- `(T₀^{1/2})² = T₀`. -/
theorem sourcePower_half_comp_self :
    sourcePower Φ P ν₀ (1 / 2) ∘L sourcePower Φ P ν₀ (1 / 2) = T₀ Φ P ν₀ :=
  HilbertBasis.spectralPower_half_comp_self _ (T₀_T₀Basis Φ P ν₀) (T₀Eigenvalue_nonneg Φ P ν₀)
    (T₀Eigenvalue_le_one Φ P ν₀)

/-- `T₀^a` is a positive operator. -/
theorem sourcePower_isPositive {a : ℝ} (ha : 0 ≤ a) : (sourcePower Φ P ν₀ a).IsPositive :=
  HilbertBasis.spectralPower_isPositive _ (T₀Eigenvalue_nonneg Φ P ν₀)
    (T₀Eigenvalue_le_one Φ P ν₀) ha

/-- `‖T₀^a‖ ≤ 1`. -/
theorem norm_sourcePower_le {a : ℝ} (ha : 0 ≤ a) : ‖sourcePower Φ P ν₀ a‖ ≤ 1 := by
  have h := HilbertBasis.norm_spectralPower_le (T₀Basis Φ P ν₀) (T₀Eigenvalue_nonneg Φ P ν₀)
    (T₀Eigenvalue_le_one Φ P ν₀) ha zero_le_one
  rwa [Real.one_rpow] at h

/-- `ran T₀^a ⊆ (ker S_{ν₀})ᗮ` for `a > 0`. -/
@[blueprint "lem:source-power-range"
  (statement := /-- For $a>0$, $\ran T_0^a\subseteq(\ker T_0)^\perp=(\ker S_{\nu_0})^\perp$
    (Lemma~\ref{lem:spectral-power-range}; $\ker T_0=\ker S_{\nu_0}$ since
    $\langle T_0u,u\rangle=\|S_{\nu_0}u\|^2$). -/)]
theorem sourcePower_mem_orthogonal_ker {a : ℝ} (ha : 0 < a) (g : Lp ℝ 2 ν₀) :
    sourcePower Φ P ν₀ a g ∈ ((synthesis Φ P ν₀).ker)ᗮ := by
  rw [← ker_T₀_eq_ker_synthesis]
  exact HilbertBasis.spectralPower_mem_orthogonal_ker _ (T₀_T₀Basis Φ P ν₀)
    (T₀Eigenvalue_nonneg Φ P ν₀) (T₀Eigenvalue_le_one Φ P ν₀) ha g

end Eigenbasis

/-! ### The source condition of order `a` -/

section SourceCondition

variable [MeasurableSpace.CountablyGenerated Z] (f : Lp ℝ 2 P)

/-- Under `f = S_{ν₀} T₀^a g₀`, the canonical ridgelet transform is `T₀^a g₀`. -/
@[blueprint "lem:source-condition-pow-canonical"
  (statement := /-- If $f=S_{\nu_0}T_0^ag_0$ with $a>0$, then (R) holds and $u^\dagger=T_0^ag_0$,
    since $T_0^ag_0\in(\ker S_{\nu_0})^\perp$
    (Lemma~\ref{lem:minimum-norm-representer-unique}). -/)]
theorem canonicalRidgelet_eq_sourcePower {a : ℝ} (ha : 0 < a) {g₀ : Lp ℝ 2 ν₀}
    (hg : synthesis Φ P ν₀ (sourcePower Φ P ν₀ a g₀) = f) :
    canonicalRidgelet Φ P ν₀ f = sourcePower Φ P ν₀ a g₀ :=
  (eq_canonicalRidgelet_of_mem_orthogonal Φ P ν₀ hg
    (sourcePower_mem_orthogonal_ker Φ P ν₀ ha g₀)).symm

/-- The source condition contains (R). -/
@[blueprint "lem:source-condition-pow-representable"
  (statement := /-- (SC$_a$) implies (R): $f=S_{\nu_0}u^\dagger$. -/)]
theorem SourceConditionPow.representable {a G : ℝ} (h : SourceConditionPow Φ P ν₀ f a G) :
    Representable Φ P ν₀ f := by
  obtain ⟨-, g₀, -, hg⟩ := h
  exact (representable_iff Φ P ν₀ f).mpr ⟨_, hg⟩

/-- **Consistency with `SourceCondition`, order `1`.** `f = S_{ν₀} T₀ g₀` is (SC$_1$). -/
@[blueprint "lem:source-condition-consistency-one"
  (statement := /-- The source condition of order $1$ of Definition~\ref{def:source-condition},
    $f=S_{\nu_0}T_0g_0$ with $\|g_0\|\le G$, is (SC$_1$) of
    Definition~\ref{def:source-condition-pow}, since $T_0^1=T_0$. -/)]
theorem sourceConditionPow_one_of_sourceCondition {G : ℝ} (h : SourceCondition Φ P ν₀ f 1 G) :
    SourceConditionPow Φ P ν₀ f 1 G := by
  rcases h with ⟨h, -⟩ | ⟨-, g₀, hG, hg⟩
  · norm_num at h
  · exact ⟨one_pos, g₀, hG, by rwa [sourcePower_one]⟩

/-- **Consistency with `SourceCondition`, order `1/2`.** `f = K_{ν₀} g` with `‖g‖ ≤ G` is
(SC$_{1/2}$) with the same source norm: `S_{ν₀}* g = T₀^{1/2} g₀` with `‖g₀‖ ≤ ‖g‖`
(`HilbertBasis.exists_spectralPower_half_eq_adjoint`, the polar decomposition). -/
@[blueprint "lem:source-condition-consistency-half"
  (statement := /-- The source condition of order $1/2$ of Definition~\ref{def:source-condition},
    $f=K_{\nu_0}g$ with $\|g\|\le G$, implies (SC$_{1/2}$) of
    Definition~\ref{def:source-condition-pow} with the same bound: $\ran S_{\nu_0}^*\subseteq
    \ran T_0^{1/2}$ with $S_{\nu_0}^*g=T_0^{1/2}g_0$, $\|g_0\|\le\|g\|$
    (Lemma~\ref{lem:spectral-power-half-range}). -/)]
theorem sourceConditionPow_half_of_sourceCondition {G : ℝ}
    (h : SourceCondition Φ P ν₀ f (1 / 2) G) : SourceConditionPow Φ P ν₀ f (1 / 2) G := by
  rcases h with ⟨-, g, hG, hg⟩ | ⟨h, -⟩
  · obtain ⟨g₀, hg₀, hpow⟩ := HilbertBasis.exists_spectralPower_half_eq_adjoint (T₀Basis Φ P ν₀)
      (B := synthesis Φ P ν₀) (fun k => T₀_T₀Basis Φ P ν₀ k) (T₀Eigenvalue_nonneg Φ P ν₀)
      (T₀Eigenvalue_le_one Φ P ν₀) g
    exact ⟨one_half_pos, g₀, hg₀.trans hG, by rw [sourcePower, hpow]; exact hg⟩
  · norm_num at h

end SourceCondition

/-! ### The Tikhonov rate under (SC$_a$) -/

section TikhonovRate

variable [MeasurableSpace.CountablyGenerated Z] (lam : ℝ) (f : Lp ℝ 2 P) (hlam : 0 < lam)
include hlam

/-- **`lem:tikhonov-rate` (2), general order.** Under (SC$_a$) with source norm `G`,
`‖u_λ − u†‖ ≤ λ^{min(a,1)} G` and `‖S_{ν₀}(u_λ − u†)‖ ≤ λ^{min(a+1/2,1)} G`. -/
@[blueprint "lem:tikhonov-rate-pow"
  (statement := /-- Assume (A1), (A3) and (SC$_a$) with $a>0$ (hence (R)). Then
    \[
      \|u_\lambda-u^\dagger\|_{L^2(\nu_0)}\le\lambda^{\min(a,1)}\|g_0\|_{L^2(\nu_0)},\qquad
      \|S_{\nu_0}(u_\lambda-u^\dagger)\|_{L^2(P_X)}\le\lambda^{\min(a+1/2,1)}\|g_0\|_{L^2(\nu_0)} .
    \]
    ($u_\lambda-u^\dagger=-\lambda(T_0+\lambda)^{-1}T_0^ag_0$
    (Lemma~\ref{lem:tikhonov-rate-identity}), the eigenvalues of $T_0$ lie in $[0,1]$, and
    Lemma~\ref{lem:resolvent-bound} applies; $\|S_{\nu_0}h\|^2=\langle T_0h,h\rangle$.) -/)]
theorem tikhonov_rate_pow {a G : ℝ} (hsc : SourceConditionPow Φ P ν₀ f a G) :
    ‖tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f‖ ≤ lam ^ min a 1 * G ∧
      ‖synthesis Φ P ν₀ (tikhonovSolution Φ P ν₀ lam f - canonicalRidgelet Φ P ν₀ f)‖ ≤
        lam ^ min (a + 1 / 2) 1 * G := by
  obtain ⟨ha, g₀, hG, hg⟩ := hsc
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hf : Representable Φ P ν₀ f := (representable_iff Φ P ν₀ f).mpr ⟨_, hg⟩
  have h1 := T₀_tikhonovSolution_sub_canonicalRidgelet Φ P ν₀ lam f hlam hf
  rw [canonicalRidgelet_eq_sourcePower Φ P ν₀ f ha hg] at h1 ⊢
  set d := tikhonovSolution Φ P ν₀ lam f - sourcePower Φ P ν₀ a g₀ with hd
  /-- `(T₀ + λ) d = λ T₀^a (−g₀)`: the resolvent bounds apply with `g = −g₀`. -/
  have hy : T₀ Φ P ν₀ d + lam • d = lam • sourcePower Φ P ν₀ a (-g₀) := by
    rw [map_neg, smul_neg, ← neg_smul]; exact h1
  have hG' : ‖-g₀‖ ≤ G := by rwa [norm_neg]
  have hn := HilbertBasis.norm_le_of_resolvent_eq _ (T₀_T₀Basis Φ P ν₀)
    (T₀Eigenvalue_nonneg Φ P ν₀) (T₀Eigenvalue_le_one Φ P ν₀) hlam ha hy
  have hi := HilbertBasis.inner_map_le_of_resolvent_eq _ (T₀_T₀Basis Φ P ν₀)
    (T₀Eigenvalue_nonneg Φ P ν₀) (T₀Eigenvalue_le_one Φ P ν₀) hlam ha hy
  constructor
  · exact hn.trans (mul_le_mul_of_nonneg_left hG' (Real.rpow_nonneg hlam.le _))
  · have hm : 0 ≤ lam ^ min (a + 1 / 2) 1 * G :=
      mul_nonneg (Real.rpow_nonneg hlam.le _) hG0
    have hsq : ‖synthesis Φ P ν₀ d‖ ^ 2 ≤ (lam ^ min (a + 1 / 2) 1 * G) ^ 2 := by
      rw [← inner_T₀_eq_norm_sq]
      exact hi.trans (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hlam.le _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hG' (Real.rpow_nonneg hlam.le _)) 2)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hm two_ne_zero).mp hsq

end TikhonovRate

/-! ### The rate theorem under (SC$_a$) (`thm:m4-rate`) -/

section RateTheorem

variable [MeasurableSpace.CountablyGenerated Z]

variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
  {a G : ℝ} (hsc : SourceConditionPow Φ P ν₀ f a G)
include hlam hβ hρ hmin hsc

/-- **`thm:m4-rate` (a) under (SC$_a$), the coefficient function.**
`‖m* − u†‖_{L²(ν₀)} ≤ 2Ξ + λ^{min(a,1)} G`. -/
@[blueprint "thm:m4-rate-pow-coefficient"
  (statement := /-- Assume (A1), (A3), (A4), (A5) and (SC$_a$) with $a>0$ (hence (R)). Fix
    $(\lambda,\beta)$ and let $\Xi=\|(w-1)m^*\|_{L^2(\nu_0)}$. Then
    $\|m^*-u^\dagger\|_{L^2(\nu_0)}\le2\,\Xi+\lambda^{\min(a,1)}\|g_0\|$
    (Theorem~\ref{thm:m4-rate-coefficient} with Lemma~\ref{lem:tikhonov-rate-pow} in place of
    Lemma~\ref{lem:tikhonov-rate}). -/)]
theorem rate_coefficient_pow :
    ‖meanAmpLp Φ P f lam ν₀ ρ - canonicalRidgelet Φ P ν₀ f‖ ≤
      2 * weightDeviation Φ P f ν₀ lam β ρ + lam ^ min a 1 * G := by
  have hf := hsc.representable
  set v := weightedCoeffLp Φ P f ν₀ lam β ρ
  set ul := tikhonovSolution Φ P ν₀ lam f
  set mLp := meanAmpLp Φ P f lam ν₀ ρ
  set u := canonicalRidgelet Φ P ν₀ f
  have h1 : ‖mLp - v‖ = weightDeviation Φ P f ν₀ lam β ρ := by
    rw [norm_sub_rev, weightedCoeffLp_sub_meanAmpLp Φ P ν₀ f lam β ρ]; rfl
  have h2 := (weightedCoeffLp_sub_tikhonovSolution Φ P ν₀ f hlam hβ ρ hρ hmin hf).2
  have h3 := (tikhonov_rate_pow Φ P ν₀ lam f hlam hsc).1
  calc ‖mLp - u‖ = ‖(mLp - v) + (v - ul) + (ul - u)‖ := by congr 1; abel
    _ ≤ ‖mLp - v‖ + ‖v - ul‖ + ‖ul - u‖ := norm_add₃_le
    _ ≤ weightDeviation Φ P f ν₀ lam β ρ + weightDeviation Φ P f ν₀ lam β ρ +
        lam ^ min a 1 * G := by rw [h1]; gcongr
    _ = _ := by ring

/-- **`thm:m4-rate` (b) under (SC$_a$), the coefficient measure.**
`‖Πρ* − u† ν₀‖_ℳ = ‖v − u†‖_{L¹(ν₀)} ≤ 3Ξ + λ^{min(a,1)} G`. -/
@[blueprint "thm:m4-rate-pow-measure"
  (statement := /-- With $\Pi\rho^*=m^*\nu^*=v\nu_0$,
    $\|\Pi\rho^*-u^\dagger\nu_0\|_\calM=\|v-u^\dagger\|_{L^1(\nu_0)}
    \le3\,\Xi+\lambda^{\min(a,1)}\|g_0\|$ (Theorem~\ref{thm:m4-rate-measure}). -/)]
theorem rate_measure_pow :
    SignedMeasure.massNorm (coeffMeasure ρ - ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) =
        ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z -
          canonicalRidgelet Φ P ν₀ f z| ∂ν₀ ∧
      SignedMeasure.massNorm
          (coeffMeasure ρ - ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) ≤
        3 * weightDeviation Φ P f ν₀ lam β ρ + lam ^ min a 1 * G := by
  have hf := hsc.representable
  obtain ⟨h1, h2⟩ := massNorm_coeffMeasure_sub_withDensityᵥ Φ P f ν₀ hlam hβ ρ hρ hmin hf
    (canonicalRidgelet Φ P ν₀ f)
  refine ⟨h1, h2.trans ?_⟩
  /-- `∫ |m*| |w − 1| dν₀ = ∫ |(w − 1) m*| dν₀ ≤ Ξ`. -/
  have h3 : ∫ z, |meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ ≤
      weightDeviation Φ P f ν₀ lam β ρ := by
    refine le_trans (le_of_eq ?_) (integral_abs_le_norm (weightDeviationLp Φ P f ν₀ lam β ρ))
    refine integral_congr_ae ((coeFn_weightDeviationLp Φ P f ν₀ lam β ρ).mono fun z hz => ?_)
    simp only [hz, abs_mul, mul_comm]
  have h4 := rate_coefficient_pow Φ P ν₀ f hlam hβ ρ hρ hmin hsc
  linarith

/-- **`thm:m4-rate` (c) under (SC$_a$), the realization.**
`‖F_{ρ*} − f‖_{L²(P)} ≤ (√λ/2) Ξ + λ^{min(a+1/2,1)} G`. -/
@[blueprint "thm:m4-rate-pow-realization"
  (statement := /-- $\|F_{\rho^*}-f\|_{L^2(P_X)}\le\frac{\sqrt\lambda}2\,\Xi
    +\lambda^{\min(a+1/2,1)}\|g_0\|$ (Theorem~\ref{thm:m4-rate-realization}). -/)]
theorem rate_realization_pow :
    ‖realizationLp Φ P ρ - f‖ ≤
      Real.sqrt lam / 2 * weightDeviation Φ P f ν₀ lam β ρ + lam ^ min (a + 1 / 2) 1 * G := by
  have hf := hsc.representable
  set v := weightedCoeffLp Φ P f ν₀ lam β ρ
  set ul := tikhonovSolution Φ P ν₀ lam f
  set u := canonicalRidgelet Φ P ν₀ f
  set e := v - ul with he
  have hF : realizationLp Φ P ρ - f = synthesis Φ P ν₀ e + synthesis Φ P ν₀ (ul - u) := by
    rw [← map_add, he, sub_add_sub_cancel, map_sub, synthesis_weightedCoeffLp Φ P ν₀ f hlam hβ ρ
      hρ hmin hf, synthesis_canonicalRidgelet Φ P ν₀ hf]
  have h1 := (weightedCoeffLp_sub_tikhonovSolution Φ P ν₀ f hlam hβ ρ hρ hmin hf).1
  /-- `‖S_{ν₀} e‖² = ⟪T₀ e, e⟫ ≤ ‖(T₀ + λ) e‖²/(4λ) = λ Ξ²/4`. -/
  have h2 : ‖synthesis Φ P ν₀ e‖ ≤ Real.sqrt lam / 2 * weightDeviation Φ P f ν₀ lam β ρ := by
    have h4 := four_mul_inner_le_of_isPositive (A := T₀ Φ P ν₀) lam e
    rw [h1, inner_T₀_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hlam] at h4
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (by positivity) (weightDeviation_nonneg Φ P f ν₀ lam β ρ)) two_ne_zero).mp ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hlam.le]
    change ‖synthesis Φ P ν₀ e‖ ^ 2 ≤ lam / 2 ^ 2 * ‖weightDeviationLp Φ P f ν₀ lam β ρ‖ ^ 2
    nlinarith
  have h3 := (tikhonov_rate_pow Φ P ν₀ lam f hlam hsc).2
  calc ‖realizationLp Φ P ρ - f‖ = ‖synthesis Φ P ν₀ e + synthesis Φ P ν₀ (ul - u)‖ := by rw [hF]
    _ ≤ ‖synthesis Φ P ν₀ e‖ + ‖synthesis Φ P ν₀ (ul - u)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h2 h3

end RateTheorem

end LeanTends2Ridgelet
