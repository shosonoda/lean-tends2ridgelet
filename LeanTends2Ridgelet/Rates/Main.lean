import Mathlib
import Architect
import LeanTends2Ridgelet.Rates.Tikhonov
import LeanTends2Ridgelet.ToMathlib.KLMixture
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# The rate theorem and its corollaries

Section 10.4–10.5 of the paper (`thm:m4-rate`, `cor:rate-sinf`, `cor:rate-high-temperature`,
`prop:finite-dim-sinf`), in the setting of `Rates/Tikhonov`: `ρ*` is the minimizer of
`ℱ_{λ,β}`, `m* = −s*/λ`, `ν* = w ν₀`, `κ = λ/β`, `u† = S_{ν₀}† f`, `v = w m*`,
`u_λ = R_{λ,ν₀} f`, `Ξ = ‖(w − 1) m*‖_{L²(ν₀)}`.

* `thm:m4-rate`: under (SC$_a$) with source norm `G`,
  (a) `‖m* − u†‖_{L²(ν₀)} ≤ 2Ξ + λ^{min(a,1)} G`;
  (b) `‖Πρ* − u† ν₀‖_ℳ = ‖v − u†‖_{L¹(ν₀)} ≤ 3Ξ + λ^{min(a,1)} G`;
  (c) `‖F_{ρ*} − f‖_{L²(P)} ≤ (√λ/2) Ξ + λ^{min(a+1/2,1)} G`;
  (d) the bound on `Ξ` of `lem:weight-deviation`.
  The decomposition is `m* − u† = (m* − v) + (v − u_λ) + (u_λ − u†)` with
  `‖m* − v‖ = Ξ`, `‖v − u_λ‖ ≤ Ξ` (`lem:weighted-normal-equation`) and the Tikhonov rate
  (`lem:tikhonov-rate`); no factor `1/λ` appears.
* `cor:rate-sinf`: under the sup-norm bound `|m*| ≤ B∞`, `Ξ ≤ C₁ κ` for `κ ≤ κ₀`, the three
  rates `O(κ) + O(λ^{min(a,1)})`, and the hidden-marginal bounds `‖w − 1‖_∞ ≤ C₁' κ`,
  `‖ν* − ν₀‖_ℳ ≤ C₁' κ`, `KL(ν*‖ν₀) ≤ χ²(ν*‖ν₀) ≤ (C₁' κ)²`.
* `cor:rate-high-temperature`: without (S$_\infty$), `Ξ ≤ (ζ_β e^{ζ_β} + ζ₀) e^{ζ₀/2} ‖u†‖`
  with `ζ_β = e^{ζ₀}‖u†‖²/(8β)`, and `Ξ ≤ C₂ (1/β + κ)` for `β ≥ β₀`, `κ ≤ κ₀`.
* `prop:finite-dim-sinf`: if `K_{ν₀}` is coercive, `σ₀‖h‖² ≤ ⟪K_{ν₀} h, h⟫`, then (R) holds
  and `sup |m*| ≤ e^{ζ₀} ‖f‖/σ₀`.  (The paper assumes that `P_X` has finitely many atoms, which
  is what makes the spectral gap `σ₀ > 0` possible; the Lean statement takes the gap as the
  hypothesis and is otherwise general.)

The joint schedules with the sample size (`thm:joint-schedule`,
`cor:joint-schedule-improved`) are not formalized in this module.
-/

namespace LeanTends2Ridgelet

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

variable (f : Lp ℝ 2 P) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-! ### The rate theorem (`thm:m4-rate`) -/

section RateTheorem

variable {a G : ℝ} (hsc : SourceCondition Φ P ν₀ f a G)
include hsc

/-- **`thm:m4-rate` (a), the coefficient function.**
`‖m* − u†‖_{L²(ν₀)} ≤ 2Ξ + λ^{min(a,1)} G`. -/
@[blueprint "thm:m4-rate-coefficient"
  (statement := /-- Assume (A1), (A3), (A4), (A5) and (SC$_a$) (hence (R)). Fix
    $(\lambda,\beta)$ and let $\Xi=\|(w-1)m^*\|_{L^2(\nu_0)}$. Then
    \[
      \|m^*-u^\dagger\|_{L^2(\nu_0)}\le2\,\Xi+\lambda^{\min(a,1)}\|g_0\| .
    \]
    (Write $m^*-u^\dagger=(m^*-v)+(v-u_\lambda)+(u_\lambda-u^\dagger)$: the first term is
    $(1-w)m^*$ of norm $\Xi$, the second is at most $\Xi$ by
    Lemma~\ref{lem:weighted-normal-equation-diff}, the third is
    Lemma~\ref{lem:tikhonov-rate}.) -/)]
theorem rate_coefficient :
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
  have h3 := (tikhonov_rate Φ P ν₀ lam f hlam hsc).1
  calc ‖mLp - u‖ = ‖(mLp - v) + (v - ul) + (ul - u)‖ := by congr 1; abel
    _ ≤ ‖mLp - v‖ + ‖v - ul‖ + ‖ul - u‖ := norm_add₃_le
    _ ≤ weightDeviation Φ P f ν₀ lam β ρ + weightDeviation Φ P f ν₀ lam β ρ +
        lam ^ min a 1 * G := by rw [h1]; gcongr
    _ = _ := by ring

/-- **`thm:m4-rate` (b), the coefficient measure.**
`‖Πρ* − u† ν₀‖_ℳ = ‖v − u†‖_{L¹(ν₀)} ≤ 3Ξ + λ^{min(a,1)} G`. -/
@[blueprint "thm:m4-rate-measure"
  (statement := /-- With $\Pi\rho^*=m^*\nu^*=v\nu_0$,
    \[
      \|\Pi\rho^*-u^\dagger\nu_0\|_\calM=\|v-u^\dagger\|_{L^1(\nu_0)}
      \le3\,\Xi+\lambda^{\min(a,1)}\|g_0\| .
    \]
    ($\|v-u^\dagger\|_{L^1}\le\|v-m^*\|_{L^1}+\|m^*-u^\dagger\|_{L^1}
    \le\|v-m^*\|_{L^2}+\|m^*-u^\dagger\|_{L^2}$, $\nu_0$ being a probability measure.) -/)]
theorem rate_measure :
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
  have h4 := rate_coefficient Φ P ν₀ f hlam hβ ρ hρ hmin hsc
  linarith

/-- **`thm:m4-rate` (c), the realization.**
`‖F_{ρ*} − f‖_{L²(P)} ≤ (√λ/2) Ξ + λ^{min(a+1/2,1)} G`. -/
@[blueprint "thm:m4-rate-realization"
  (statement := /-- $\|F_{\rho^*}-f\|_{L^2(P_X)}\le\frac{\sqrt\lambda}2\,\Xi
    +\lambda^{\min(a+1/2,1)}\|g_0\|$.
    ($F_{\rho^*}-f=S_{\nu_0}(v-u^\dagger)=S_{\nu_0}(v-u_\lambda)+S_{\nu_0}(u_\lambda-u^\dagger)$;
    $\|S_{\nu_0}(v-u_\lambda)\|^2=\langle T_0e,e\rangle$ with $(T_0+\lambda)e=\lambda(w-1)m^*$,
    and $4\lambda\langle T_0e,e\rangle\le\|(T_0+\lambda)e\|^2=\lambda^2\Xi^2$.) -/)]
theorem rate_realization :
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
  have h3 := (tikhonov_rate Φ P ν₀ lam f hlam hsc).2
  calc ‖realizationLp Φ P ρ - f‖ = ‖synthesis Φ P ν₀ e + synthesis Φ P ν₀ (ul - u)‖ := by rw [hF]
    _ ≤ ‖synthesis Φ P ν₀ e‖ + ‖synthesis Φ P ν₀ (ul - u)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h2 h3

/-- **`thm:m4-rate` (d), the bound on `Ξ`.** -/
@[blueprint "thm:m4-rate-Xi"
  (statement := /-- $\Xi\le\frac\kappa2\bigl(\|m^{*3}e^{\kappa m^{*2}/2}\|_{L^2(\nu_0)}
    +\|u^\dagger\|^2\|m^*\|_{L^2(\nu_0)}\bigr)$ (Lemma~\ref{lem:weight-deviation-Xi}). -/)]
theorem rate_Xi :
    weightDeviation Φ P f ν₀ lam β ρ ≤
      lam / β / 2 * ((eLpNorm (fun z => |meanAmpFun Φ P f lam ρ z| ^ 3 *
          Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2)) 2 ν₀).toReal +
        ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 * ‖meanAmpLp Φ P f lam ν₀ ρ‖) :=
  weightDeviation_le Φ P ν₀ f hlam hβ ρ hρ hmin hsc.representable

end RateTheorem

/-! ### `Ξ` from a uniform bound on `|w − 1|` -/

section XiBound

variable (hf : Representable Φ P ν₀ f)
include hf

omit hlam hβ [IsProbabilityMeasure ρ] hρ hmin hf in
/-- If `|w − 1| ≤ C` everywhere then `Ξ ≤ C ‖m*‖_{L²(ν₀)}`. -/
theorem weightDeviation_le_of_abs_sub_one_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z, |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ≤ C) :
    weightDeviation Φ P f ν₀ lam β ρ ≤ C * ‖meanAmpLp Φ P f lam ν₀ ρ‖ := by
  have h : weightDeviation Φ P f ν₀ lam β ρ ≤ ‖C • meanAmpLp Φ P f lam ν₀ ρ‖ := by
    refine Lp.norm_le_norm_of_ae_abs_le _ _ ?_
    filter_upwards [coeFn_weightDeviationLp Φ P f ν₀ lam β ρ,
      Lp.coeFn_smul C (meanAmpLp Φ P f lam ν₀ ρ), coeFn_meanAmpLp' Φ P f (lam := lam) ν₀ ρ]
      with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0] at h

/-- Under `|m*| ≤ B`, `|w − 1| ≤ ζ∞ e^{ζ∞} + ζ₀` with `ζ∞ = κB²/2`. -/
theorem abs_hiddenDensity_sub_one_le_of_bound {B : ℝ} (hB : ∀ z, |meanAmpFun Φ P f lam ρ z| ≤ B)
    (z : Z) :
    |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ≤
      lam / β / 2 * B ^ 2 * Real.exp (lam / β / 2 * B ^ 2) +
        lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have h := (hiddenDensity_deviation_bounds Φ P ν₀ f hlam hβ ρ hρ hmin hf z).2.2.2.1
  have hm2 : meanAmpFun Φ P f lam ρ z ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  have hζ : lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2 ≤ lam / β / 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left hm2 (by positivity)
  refine h.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul hζ (Real.exp_le_exp.mpr hζ) (Real.exp_pos _).le (by positivity)

/-- Without (S$_\infty$): `|w − 1| ≤ ζ_β e^{ζ_β} + ζ₀` with `ζ_β = e^{ζ₀}‖u†‖²/(8β)`
(`lem:sqrt-lambda-sup`). -/
theorem abs_hiddenDensity_sub_one_le_zetaBeta (z : Z) :
    |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ≤
      Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / (8 * β) *
        Real.exp (Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / (8 * β)) +
        lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have h := (hiddenDensity_deviation_bounds Φ P ν₀ f hlam hβ ρ hρ hmin hf z).2.2.2.1
  have hζ := (abs_meanAmpFun_le_sqrt Φ P ν₀ f hlam hβ ρ hρ hmin hf z).2.2
  refine h.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul hζ (Real.exp_le_exp.mpr hζ) (Real.exp_pos _).le (by positivity)

end XiBound

/-! ### Rate under the uniform sup-norm bound (`cor:rate-sinf`) -/

section SupNormBound

variable {a G : ℝ} (hsc : SourceCondition Φ P ν₀ f a G)
include hsc

/-- **`cor:rate-sinf` (1).** Under `|m*| ≤ B∞`, with `ζ∞ = κB∞²/2`,
`Ξ ≤ (κ/2)(B∞² e^{ζ∞} + ‖u†‖²) e^{ζ₀/2} ‖u†‖`, and `Ξ ≤ C₁ κ` for `κ ≤ κ₀`. -/
@[blueprint "cor:rate-sinf-Xi"
  (statement := /-- Assume the hypotheses of Theorem~\ref{thm:m4-rate-coefficient} and
    (S$_\infty$) with constant $B_\infty$, and put $\zeta_\infty:=\frac\kappa2B_\infty^2$. Then
    \[
      \Xi\le\frac\kappa2\Bigl(B_\infty^2e^{\zeta_\infty}+\|u^\dagger\|^2\Bigr)
      e^{\zeta_0/2}\|u^\dagger\|,
    \]
    and for $\kappa\le\kappa_0$, $\Xi\le C_1\kappa$ with $C_1$ as in Definition~\ref{def:C1}.
    (In the bound of Lemma~\ref{lem:weight-deviation-pointwise}, $|w-1|\le\zeta e^\zeta+\zeta_0
    \le\zeta_\infty e^{\zeta_\infty}+\zeta_0$, and
    $\|m^*\|_{L^2(\nu_0)}\le e^{\zeta_0/2}\|u^\dagger\|$
    by Lemma~\ref{lem:weight-deviation-norm}.) -/)]
theorem weightDeviation_le_of_supNormBound {B : ℝ} (hB : ∀ z, |meanAmpFun Φ P f lam ρ z| ≤ B) :
    weightDeviation Φ P f ν₀ lam β ρ ≤
        lam / β / 2 * (B ^ 2 * Real.exp (lam / β / 2 * B ^ 2) + ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
          (Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / 2) *
            ‖canonicalRidgelet Φ P ν₀ f‖) ∧
      ∀ κ₀ : ℝ, lam / β ≤ κ₀ →
        weightDeviation Φ P f ν₀ lam β ρ ≤
          sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β) := by
  have hf := hsc.representable
  set U := ‖canonicalRidgelet Φ P ν₀ f‖ with hU
  have hU0 : 0 ≤ U := norm_nonneg _
  have hκ : 0 ≤ lam / β := by positivity
  set C := lam / β / 2 * B ^ 2 * Real.exp (lam / β / 2 * B ^ 2) + lam / β / 2 * U ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 := weightDeviation_le_of_abs_sub_one_le Φ P ν₀ f ρ hC0
    (abs_hiddenDensity_sub_one_le_of_bound Φ P ν₀ f hlam hβ ρ hρ hmin hf hB)
  have h2 := (norm_meanAmpLp_ref_le Φ P ν₀ f hlam hβ ρ hρ hmin hf).2
  have hmain : weightDeviation Φ P f ν₀ lam β ρ ≤
      lam / β / 2 * (B ^ 2 * Real.exp (lam / β / 2 * B ^ 2) + U ^ 2) *
        (Real.exp (lam / β / 2 * U ^ 2 / 2) * U) := by
    calc weightDeviation Φ P f ν₀ lam β ρ ≤ C * ‖meanAmpLp Φ P f lam ν₀ ρ‖ := h1
      _ ≤ C * (Real.exp (lam / β / 2 * U ^ 2 / 2) * U) := mul_le_mul_of_nonneg_left h2 hC0
      _ = _ := by rw [hC]; ring
  refine ⟨hmain, fun κ₀ hκ₀ => ?_⟩
  /-- Monotonicity in `κ` of the exponential factors. -/
  have hκ₀0 : 0 ≤ κ₀ := hκ.trans hκ₀
  have e1 : Real.exp (lam / β / 2 * B ^ 2) ≤ Real.exp (κ₀ * B ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg B])
  have e2 : Real.exp (lam / β / 2 * U ^ 2 / 2) ≤ Real.exp (κ₀ * U ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg U])
  calc weightDeviation Φ P f ν₀ lam β ρ
      ≤ lam / β / 2 * (B ^ 2 * Real.exp (lam / β / 2 * B ^ 2) + U ^ 2) *
          (Real.exp (lam / β / 2 * U ^ 2 / 2) * U) := hmain
    _ ≤ lam / β / 2 * (B ^ 2 * Real.exp (κ₀ * B ^ 2 / 2) + U ^ 2) *
          (Real.exp (κ₀ * U ^ 2 / 4) * U) := by gcongr
    _ = sinfConst B U κ₀ * (lam / β) := by unfold sinfConst; ring

/-- **`cor:rate-sinf` (2).** Under `|m*| ≤ B∞` and `κ ≤ κ₀`, the three rates
`O(κ) + O(λ^{min(a,1)})`. -/
@[blueprint "cor:rate-sinf-rates"
  (statement := /-- For $\kappa\le\kappa_0$,
    \[
      \|m^*-u^\dagger\|_{L^2(\nu_0)}\le2C_1\kappa+\lambda^{\min(a,1)}\|g_0\|,\qquad
      \|\Pi\rho^*-u^\dagger\nu_0\|_\calM\le3C_1\kappa+\lambda^{\min(a,1)}\|g_0\|,
    \]
    \[
      \|F_{\rho^*}-f\|\le\frac{C_1}2\sqrt\lambda\,\kappa+\lambda^{\min(a+1/2,1)}\|g_0\| .
    \]
    (Insert $\Xi\le C_1\kappa$ into Theorem~\ref{thm:m4-rate-coefficient}--%
    \ref{thm:m4-rate-realization}.) -/)]
theorem rates_of_supNormBound {B : ℝ} (hB : ∀ z, |meanAmpFun Φ P f lam ρ z| ≤ B) {κ₀ : ℝ}
    (hκ₀ : lam / β ≤ κ₀) :
    ‖meanAmpLp Φ P f lam ν₀ ρ - canonicalRidgelet Φ P ν₀ f‖ ≤
        2 * sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β) + lam ^ min a 1 * G ∧
      SignedMeasure.massNorm
          (coeffMeasure ρ - ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) ≤
        3 * sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β) + lam ^ min a 1 * G ∧
      ‖realizationLp Φ P ρ - f‖ ≤
        sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ / 2 * Real.sqrt lam * (lam / β) +
          lam ^ min (a + 1 / 2) 1 * G := by
  have hΞ := (weightDeviation_le_of_supNormBound Φ P ν₀ f hlam hβ ρ hρ hmin hsc hB).2 κ₀ hκ₀
  have h1 := rate_coefficient Φ P ν₀ f hlam hβ ρ hρ hmin hsc
  have h2 := (rate_measure Φ P ν₀ f hlam hβ ρ hρ hmin hsc).2
  have h3 := rate_realization Φ P ν₀ f hlam hβ ρ hρ hmin hsc
  have hs : 0 ≤ Real.sqrt lam / 2 := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  calc ‖realizationLp Φ P ρ - f‖
      ≤ Real.sqrt lam / 2 * weightDeviation Φ P f ν₀ lam β ρ + lam ^ min (a + 1 / 2) 1 * G := h3
    _ ≤ Real.sqrt lam / 2 * (sinfConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β)) +
          lam ^ min (a + 1 / 2) 1 * G := by gcongr
    _ = _ := by ring

/-- **`cor:rate-sinf` (3), the hidden marginal.** Under `|m*| ≤ B∞` and `κ ≤ κ₀`:
`|w − 1| ≤ C₁' κ` pointwise, `‖ν* − ν₀‖_ℳ = ∫ |w − 1| dν₀ ≤ C₁' κ` and
`KL(ν*‖ν₀) ≤ χ²(ν*‖ν₀) = ∫ (w − 1)² dν₀ ≤ (C₁' κ)²`. -/
@[blueprint "cor:rate-sinf-hidden"
  (statement := /-- \emph{(Hidden marginal.)} Pointwise
    $|w-1|\le\zeta_\infty e^{\zeta_\infty}+\zeta_0$, so for $\kappa\le\kappa_0$,
    $\|w-1\|_{L^\infty(\nu_0)}\le C_1'\kappa$ with $C_1'$ as in Definition~\ref{def:C1-prime},
    \[
      \|\nu^*-\nu_0\|_\calM\le\|w-1\|_{L^1(\nu_0)}\le C_1'\kappa,\qquad
      \KL(\nu^*\|\nu_0)\le\chi^2(\nu^*\|\nu_0)=\int(w-1)^2\dd\nu_0\le(C_1'\kappa)^2 .
    \]
    ($\|\nu^*-\nu_0\|_\calM=\int|w-1|\dd\nu_0$, and $\KL\le\chi^2$ by
    Lemma~\ref{lem:kl-le-chi-sq}.) -/)]
theorem hidden_marginal_of_supNormBound {B : ℝ} (hB : ∀ z, |meanAmpFun Φ P f lam ρ z| ≤ B)
    {κ₀ : ℝ} (hκ₀ : lam / β ≤ κ₀) :
    (∀ z, |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ≤
        sinfDensityConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β)) ∧
      SignedMeasure.massNorm ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure) =
        ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ ∧
      SignedMeasure.massNorm ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure) ≤
        sinfDensityConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal ≤ ∫ z, (hiddenDensity Φ P f ν₀ lam β ρ z - 1) ^ 2 ∂ν₀ ∧
      ∫ z, (hiddenDensity Φ P f ν₀ lam β ρ z - 1) ^ 2 ∂ν₀ ≤
        (sinfDensityConst B ‖canonicalRidgelet Φ P ν₀ f‖ κ₀ * (lam / β)) ^ 2 := by
  have hf := hsc.representable
  set U := ‖canonicalRidgelet Φ P ν₀ f‖ with hU
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw
  set C := sinfDensityConst B U κ₀ * (lam / β) with hC
  have hκ : 0 ≤ lam / β := by positivity
  have hκ₀0 : 0 ≤ κ₀ := hκ.trans hκ₀
  have hC0 : 0 ≤ C := by rw [hC]; unfold sinfDensityConst; positivity
  have hwm : Measurable w := measurable_hiddenDensity Φ P f ν₀ ρ
  have hwpos : ∀ z, 0 < w z := hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hν := hiddenMarginal_eq_withDensity_hiddenDensity Φ P f ν₀ hlam hβ ρ hρ hmin hf
  /-- Step 1: the pointwise bound `|w − 1| ≤ C₁' κ`. -/
  have hpt : ∀ z, |w z - 1| ≤ C := fun z => by
    refine (abs_hiddenDensity_sub_one_le_of_bound Φ P ν₀ f hlam hβ ρ hρ hmin hf hB z).trans ?_
    have e1 : Real.exp (lam / β / 2 * B ^ 2) ≤ Real.exp (κ₀ * B ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg B])
    calc lam / β / 2 * B ^ 2 * Real.exp (lam / β / 2 * B ^ 2) + lam / β / 2 * U ^ 2
        ≤ lam / β / 2 * B ^ 2 * Real.exp (κ₀ * B ^ 2 / 2) + lam / β / 2 * U ^ 2 := by gcongr
      _ = C := by rw [hC]; unfold sinfDensityConst; ring
  /-- Step 2: the total mass and the `χ²` distance. -/
  obtain ⟨-, hmass⟩ := toSignedMeasure_sub_eq_withDensityᵥ hwm (fun z => (hwpos z).le) hν
  have hint1 : Integrable (fun z => |w z - 1|) ν₀ :=
    integrable_of_abs_le (μ := ν₀) (hwm.sub_const 1).abs fun z => by rw [abs_abs]; exact hpt z
  have hint2 : Integrable (fun z => (w z - 1) ^ 2) ν₀ :=
    integrable_of_abs_le (μ := ν₀) ((hwm.sub_const 1).pow_const 2) (C := C ^ 2) fun z => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
  refine ⟨hpt, hmass, ?_, toReal_klDiv_le_integral_sq hwm hwpos hint2 hν, ?_⟩
  · rw [hmass]
    calc ∫ z, |w z - 1| ∂ν₀ ≤ ∫ _z, C ∂ν₀ := integral_mono hint1 (integrable_const _) hpt
      _ = C := by simp
  · calc ∫ z, (w z - 1) ^ 2 ∂ν₀ ≤ ∫ _z, C ^ 2 ∂ν₀ :=
          integral_mono hint2 (integrable_const _) fun z => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
      _ = C ^ 2 := by simp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν₀] hlam hβ hsc in
/-- **`cor:rate-sinf`, with the family version of (S$_\infty$).** If `SupNormBound` holds on a
family `S ∋ (λ, β)` with constant `B∞`, the sup-norm hypothesis of the corollary is
available for the minimizer `ρ`. -/
theorem abs_meanAmpFun_le_of_supNormBound {S : Set (ℝ × ℝ)} {B : ℝ}
    (hS : SupNormBound Φ P f ν₀ S B) (hmem : (lam, β) ∈ S) (z : Z) :
    |meanAmpFun Φ P f lam ρ z| ≤ B :=
  hS (lam, β) hmem ρ inferInstance hρ hmin z

end SupNormBound

/-! ### Rate from (R) alone: the high-temperature regime (`cor:rate-high-temperature`) -/

section HighTemperature

variable {a G : ℝ} (hsc : SourceCondition Φ P ν₀ f a G)
include hsc

/-- **`cor:rate-high-temperature` (1).** With `ζ_β = e^{ζ₀}‖u†‖²/(8β)`,
`Ξ ≤ (ζ_β e^{ζ_β} + ζ₀) e^{ζ₀/2} ‖u†‖`; for `β ≥ β₀ > 0` and `κ ≤ κ₀`, `Ξ ≤ C₂ (1/β + κ)`. -/
@[blueprint "cor:rate-high-temperature-Xi"
  (statement := /-- Assume only the hypotheses of Theorem~\ref{thm:m4-rate-coefficient}
    ((S$_\infty$) is not used), and let $\zeta_\beta=e^{\zeta_0}\|u^\dagger\|^2/(8\beta)$. Then
    \[
      \Xi\le\bigl(\zeta_\beta e^{\zeta_\beta}+\zeta_0\bigr)e^{\zeta_0/2}\|u^\dagger\| ,
    \]
    and for $\beta\ge\beta_0>0$, $\kappa\le\kappa_0$, $\Xi\le C_2(\beta^{-1}+\kappa)$ with $C_2$
    as in Definition~\ref{def:C2}. (Pointwise $|w-1|\le\zeta e^\zeta+\zeta_0\le
    \zeta_\beta e^{\zeta_\beta}+\zeta_0$ by Lemma~\ref{lem:sqrt-lambda-sup-mstar}, and
    $\|m^*\|_{L^2(\nu_0)}\le e^{\zeta_0/2}\|u^\dagger\|$.) -/)]
theorem weightDeviation_le_highTemp :
    weightDeviation Φ P f ν₀ lam β ρ ≤
        (Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
            ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / (8 * β) *
          Real.exp (Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
            ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / (8 * β)) +
          lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
        (Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖) ∧
      ∀ β₀ κ₀ : ℝ, 0 < β₀ → β₀ ≤ β → lam / β ≤ κ₀ →
        weightDeviation Φ P f ν₀ lam β ρ ≤
          highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ * (1 / β + lam / β) := by
  have hf := hsc.representable
  set U := ‖canonicalRidgelet Φ P ν₀ f‖ with hU
  have hU0 : 0 ≤ U := norm_nonneg _
  have hκ : 0 ≤ lam / β := by positivity
  set ζ₀ := lam / β / 2 * U ^ 2 with hζ₀
  set ζβ := Real.exp ζ₀ * U ^ 2 / (8 * β) with hζβ
  have hζ₀0 : 0 ≤ ζ₀ := by positivity
  have hζβ0 : 0 ≤ ζβ := by positivity
  set C := ζβ * Real.exp ζβ + ζ₀ with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 := weightDeviation_le_of_abs_sub_one_le Φ P ν₀ f ρ hC0
    (abs_hiddenDensity_sub_one_le_zetaBeta Φ P ν₀ f hlam hβ ρ hρ hmin hf)
  have h2 := (norm_meanAmpLp_ref_le Φ P ν₀ f hlam hβ ρ hρ hmin hf).2
  have hmain : weightDeviation Φ P f ν₀ lam β ρ ≤ C * (Real.exp (ζ₀ / 2) * U) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  refine ⟨hmain, fun β₀ κ₀ hβ₀ hββ₀ hκ₀ => ?_⟩
  /-- Step 2: insert `ζ₀ ≤ ζ₀₀ = κ₀ U²/2` and `1/β ≤ 1/β₀`. -/
  set ζ₀₀ := κ₀ * U ^ 2 / 2 with hζ₀₀
  have hζ₀le : ζ₀ ≤ ζ₀₀ := by rw [hζ₀, hζ₀₀]; nlinarith [sq_nonneg U]
  have hζ₀₀0 : 0 ≤ ζ₀₀ := hζ₀0.trans hζ₀le
  have hβinv : 1 / β ≤ 1 / β₀ := one_div_le_one_div_of_le hβ₀ hββ₀
  have hexp0 : Real.exp ζ₀ ≤ Real.exp ζ₀₀ := Real.exp_le_exp.mpr hζ₀le
  have hexph : Real.exp (ζ₀ / 2) ≤ Real.exp (ζ₀₀ / 2) := Real.exp_le_exp.mpr (by linarith)
  /-- `ζ_β ≤ (1/β) e^{ζ₀₀} U²/8` and `ζ_β ≤ e^{ζ₀₀} U²/(8β₀)`. -/
  have hζβ1 : ζβ ≤ 1 / β * (Real.exp ζ₀₀ * U ^ 2 / 8) := by
    rw [hζβ]
    have : Real.exp ζ₀ * U ^ 2 / (8 * β) = 1 / β * (Real.exp ζ₀ * U ^ 2 / 8) := by
      field_simp
    rw [this]
    gcongr
  have hζβ2 : ζβ ≤ Real.exp ζ₀₀ * U ^ 2 / (8 * β₀) := by
    calc ζβ ≤ 1 / β * (Real.exp ζ₀₀ * U ^ 2 / 8) := hζβ1
      _ ≤ 1 / β₀ * (Real.exp ζ₀₀ * U ^ 2 / 8) := by gcongr
      _ = Real.exp ζ₀₀ * U ^ 2 / (8 * β₀) := by field_simp
  set M := max (Real.exp ζ₀₀ / 8 * Real.exp (Real.exp ζ₀₀ * U ^ 2 / (8 * β₀))) (1 / 2) with hM
  have hM1 : Real.exp ζ₀₀ / 8 * Real.exp (Real.exp ζ₀₀ * U ^ 2 / (8 * β₀)) ≤ M := le_max_left _ _
  have hM2 : (1 / 2 : ℝ) ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := by positivity
  have hE : 0 ≤ Real.exp (ζ₀₀ / 2) := (Real.exp_pos _).le
  /-- The first term of `C e^{ζ₀/2} U` is at most `(1/β) U³ e^{ζ₀₀/2} M`, the second at most
  `κ U³ e^{ζ₀₀/2} M`. -/
  have hT1 : ζβ * Real.exp ζβ * (Real.exp (ζ₀ / 2) * U) ≤
      1 / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) * M) := by
    have hexpβ : Real.exp ζβ ≤ Real.exp (Real.exp ζ₀₀ * U ^ 2 / (8 * β₀)) :=
      Real.exp_le_exp.mpr hζβ2
    calc ζβ * Real.exp ζβ * (Real.exp (ζ₀ / 2) * U)
        ≤ (1 / β * (Real.exp ζ₀₀ * U ^ 2 / 8)) *
            Real.exp (Real.exp ζ₀₀ * U ^ 2 / (8 * β₀)) * (Real.exp (ζ₀₀ / 2) * U) := by gcongr
      _ = 1 / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) *
            (Real.exp ζ₀₀ / 8 * Real.exp (Real.exp ζ₀₀ * U ^ 2 / (8 * β₀)))) := by ring
      _ ≤ 1 / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) * M) := by gcongr
  have hT2 : ζ₀ * (Real.exp (ζ₀ / 2) * U) ≤ lam / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) * M) := by
    calc ζ₀ * (Real.exp (ζ₀ / 2) * U) = lam / β * (U ^ 3 * Real.exp (ζ₀ / 2) * (1 / 2)) := by
          rw [hζ₀]; ring
      _ ≤ lam / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) * M) := by gcongr
  calc weightDeviation Φ P f ν₀ lam β ρ ≤ C * (Real.exp (ζ₀ / 2) * U) := hmain
    _ = ζβ * Real.exp ζβ * (Real.exp (ζ₀ / 2) * U) + ζ₀ * (Real.exp (ζ₀ / 2) * U) := by
        rw [hC]; ring
    _ ≤ 1 / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) * M) + lam / β * (U ^ 3 * Real.exp (ζ₀₀ / 2) * M) :=
        add_le_add hT1 hT2
    _ = highTempConst U β₀ κ₀ * (1 / β + lam / β) := by
        unfold highTempConst; rw [← hζ₀₀, ← hM]; ring

/-- **`cor:rate-high-temperature` (2).** For `β ≥ β₀ > 0` and `κ ≤ κ₀`,
`‖m* − u†‖_{L²(ν₀)} ≤ 2C₂(1/β + κ) + λ^{min(a,1)} G`, and likewise for the coefficient measure
and the realization. -/
@[blueprint "cor:rate-high-temperature-rates"
  (statement := /-- For $\beta\ge\beta_0$ and $\kappa\le\kappa_0$,
    $\|m^*-u^\dagger\|_{L^2(\nu_0)}\le2C_2(\beta^{-1}+\kappa)+\lambda^{\min(a,1)}\|g_0\|$, and
    likewise for the coefficient measure and the realization as in
    Corollary~\ref{cor:rate-sinf-rates}, with $C_1\kappa$ replaced by
    $C_2(\beta^{-1}+\kappa)$. -/)]
theorem rates_highTemp {β₀ κ₀ : ℝ} (hβ₀ : 0 < β₀) (hββ₀ : β₀ ≤ β) (hκ₀ : lam / β ≤ κ₀) :
    ‖meanAmpLp Φ P f lam ν₀ ρ - canonicalRidgelet Φ P ν₀ f‖ ≤
        2 * highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ * (1 / β + lam / β) +
          lam ^ min a 1 * G ∧
      SignedMeasure.massNorm
          (coeffMeasure ρ - ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) ≤
        3 * highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ * (1 / β + lam / β) +
          lam ^ min a 1 * G ∧
      ‖realizationLp Φ P ρ - f‖ ≤
        highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ / 2 * Real.sqrt lam * (1 / β + lam / β) +
          lam ^ min (a + 1 / 2) 1 * G := by
  have hΞ := (weightDeviation_le_highTemp Φ P ν₀ f hlam hβ ρ hρ hmin hsc).2 β₀ κ₀ hβ₀ hββ₀ hκ₀
  have h1 := rate_coefficient Φ P ν₀ f hlam hβ ρ hρ hmin hsc
  have h2 := (rate_measure Φ P ν₀ f hlam hβ ρ hρ hmin hsc).2
  have h3 := rate_realization Φ P ν₀ f hlam hβ ρ hρ hmin hsc
  have hs : 0 ≤ Real.sqrt lam / 2 := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  calc ‖realizationLp Φ P ρ - f‖
      ≤ Real.sqrt lam / 2 * weightDeviation Φ P f ν₀ lam β ρ + lam ^ min (a + 1 / 2) 1 * G := h3
    _ ≤ Real.sqrt lam / 2 *
          (highTempConst ‖canonicalRidgelet Φ P ν₀ f‖ β₀ κ₀ * (1 / β + lam / β)) +
          lam ^ min (a + 1 / 2) 1 * G := by gcongr
    _ = _ := by ring

end HighTemperature

/-! ### (S$_\infty$) in finite dimension (`prop:finite-dim-sinf`) -/

section FiniteDim

omit hlam hβ hρ hmin in
/-- `⟪K_ν h, h⟫ = ∫ (S* h)(z)² ν(dz)`. -/
theorem inner_kernelOp_eq_integral (ν : Measure Z) [IsProbabilityMeasure ν] (h : Lp ℝ 2 P) :
    ⟪kernelOp Φ P ν h, h⟫ = ∫ z, analysis Φ P h z ^ 2 ∂ν := by
  rw [inner_kernelOp_eq_norm_sq, synthesisAdjoint_eq_toLp, norm_sq_eq_integral_sq]
  refine integral_congr_ae ((MemLp.coeFn_toLp (memLp_analysis Φ P ν h)).mono fun z hz => ?_)
  simp only [hz]

omit hlam hβ hρ hmin in
/-- If `K_{ν₀}` is coercive, every `f ∈ L²(P)` is representable:
`f = S_{ν₀}(S_{ν₀}* K_{ν₀}⁻¹ f)`. -/
@[blueprint "prop:finite-dim-sinf-representable"
  (statement := /-- Suppose $K_{\nu_0}$ is coercive on $L^2(P_X)$,
    $\langle K_{\nu_0}h,h\rangle\ge\sigma_0\|h\|^2$ with $\sigma_0>0$ (in the paper: $P_X$ has
    finitely many atoms and $K_{\nu_0}$ is invertible with smallest eigenvalue $\sigma_0$). Then
    (R) holds for every $f$: $f=S_{\nu_0}(S_{\nu_0}^*K_{\nu_0}^{-1}f)$. -/)]
theorem representable_of_coercive_kernelOp {σ₀ : ℝ} (hσ : 0 < σ₀)
    (hK : ∀ h : Lp ℝ 2 P, σ₀ * ‖h‖ ^ 2 ≤ ⟪kernelOp Φ P ν₀ h, h⟫) : Representable Φ P ν₀ f := by
  obtain ⟨e, he⟩ := exists_equiv_of_coercive (kernelOp Φ P ν₀) hσ hK
  refine (representable_iff Φ P ν₀ f).mpr ⟨synthesisAdjoint Φ P ν₀ (e.symm f), ?_⟩
  have : kernelOp Φ P ν₀ (e.symm f) = f := by
    rw [← he]; exact e.apply_symm_apply f
  exact this

/-- **`prop:finite-dim-sinf`.** If `σ₀‖h‖² ≤ ⟪K_{ν₀} h, h⟫` for all `h`, then
`sup_z |m*(z)| ≤ e^{ζ₀} ‖f‖/σ₀`; in particular `|m*| ≤ e^{κ₀‖u†‖²/2} ‖f‖/σ₀ =: B∞` for
`κ ≤ κ₀`. -/
@[blueprint "prop:finite-dim-sinf"
  (statement := /-- Assume (A1), (A3), (A4), (A5), and that $P_X$ has finitely many atoms
    $x_1,\dots,x_n$, so that $L^2(P_X)\cong\R^n$. Suppose $K_{\nu_0}$ is invertible on
    $L^2(P_X)$ with smallest eigenvalue $\sigma_0>0$. Then (R) holds automatically, and for
    $\kappa\le\kappa_0$,
    \[
      \sup_z|m^*(z)|\le\frac{e^{\zeta_0}\|f\|_{L^2(P_X)}}{\sigma_0}
      \le\frac{e^{\kappa_0\|u^\dagger\|^2/2}\|f\|}{\sigma_0}=:B_\infty .
    \]
    ($K_{\nu^*}=\int\Phi_z\Phi_z^\top w\dd\nu_0$ and $w\ge e^{-\zeta_0}$ give
    $K_{\nu^*}\succeq e^{-\zeta_0}K_{\nu_0}\succeq e^{-\zeta_0}\sigma_0I$, hence
    $\|(K_{\nu^*}+\lambda)^{-1}\|\le e^{\zeta_0}/\sigma_0$ and
    $|m^*(z)|\le\|(K_{\nu^*}+\lambda)^{-1}f\|$. In Lean the hypothesis is the coercivity
    $\sigma_0\|h\|^2\le\langle K_{\nu_0}h,h\rangle$ for a general $P_X$.) -/)]
theorem abs_meanAmpFun_le_of_coercive_kernelOp {σ₀ : ℝ} (hσ : 0 < σ₀)
    (hK : ∀ h : Lp ℝ 2 P, σ₀ * ‖h‖ ^ 2 ≤ ⟪kernelOp Φ P ν₀ h, h⟫) (z : Z) :
    |meanAmpFun Φ P f lam ρ z| ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) * ‖f‖ / σ₀ ∧
      ∀ κ₀ : ℝ, lam / β ≤ κ₀ → |meanAmpFun Φ P f lam ρ z| ≤
        Real.exp (κ₀ * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 / 2) * ‖f‖ / σ₀ := by
  have hf := representable_of_coercive_kernelOp Φ P ν₀ f hσ hK
  set U := ‖canonicalRidgelet Φ P ν₀ f‖ with hU
  set ζ₀ := lam / β / 2 * U ^ 2 with hζ₀
  set ν := hiddenMarginal ρ with hν
  set g := kernelResolvent Φ P ν lam f with hg_def
  have hg : kernelOp Φ P ν g + lam • g = f := kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f
  have hwm : Measurable (hiddenDensity Φ P f ν₀ lam β ρ) := measurable_hiddenDensity Φ P f ν₀ ρ
  have ha : Measurable (analysis Φ P g) := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hab : ∀ z, |analysis Φ P g z ^ 2| ≤ ‖g‖ ^ 2 := fun z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_analysis_le Φ P g z) 2
  /-- Step 1: `⟪K_{ν*} g, g⟫ = ∫ w (S* g)² dν₀ ≥ e^{−ζ₀} ⟪K_{ν₀} g, g⟫`. -/
  have hlow : Real.exp (-ζ₀) * ⟪kernelOp Φ P ν₀ g, g⟫ ≤ ⟪kernelOp Φ P ν g, g⟫ := by
    rw [inner_kernelOp_eq_integral, inner_kernelOp_eq_integral,
      integral_hiddenMarginal_eq Φ P f ν₀ hlam hβ ρ hρ hmin hf, ← integral_const_mul]
    refine integral_mono (integrable_of_abs_le (μ := ν₀) (ha.pow_const 2) hab |>.const_mul _)
      (integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf (ha.pow_const 2) hab)
      fun z => ?_
    have hw := (hiddenDensity_deviation_bounds Φ P ν₀ f hlam hβ ρ hρ hmin hf z)
    have : Real.exp (-ζ₀) ≤ hiddenDensity Φ P f ν₀ lam β ρ z := hw.1.trans hw.2.1
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  /-- Step 2: `e^{−ζ₀} σ₀ ‖g‖² ≤ ⟪(K_{ν*} + λ) g, g⟫ = ⟪f, g⟫ ≤ ‖f‖ ‖g‖`. -/
  have hquad : Real.exp (-ζ₀) * σ₀ * ‖g‖ ^ 2 ≤ ‖f‖ * ‖g‖ := by
    have h1 := hK g
    have h2 : ⟪kernelOp Φ P ν g + lam • g, g⟫ = ⟪f, g⟫ := by rw [hg]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
    have h3 := real_inner_le_norm f g
    have h4 : 0 ≤ lam * ‖g‖ ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ζ₀)).le
    nlinarith
  have hgle : ‖g‖ ≤ Real.exp ζ₀ * ‖f‖ / σ₀ := by
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h6 : Real.exp (-ζ₀) * σ₀ * ‖g‖ ≤ ‖f‖ := by
        have := hquad
        rw [pow_two, ← mul_assoc] at this
        exact le_of_mul_le_mul_right this h0
      rw [le_div_iff₀ hσ]
      have hE : Real.exp ζ₀ * Real.exp (-ζ₀) = 1 := by rw [← Real.exp_add]; simp
      have hEpos := Real.exp_pos ζ₀
      have h7 : Real.exp ζ₀ * (Real.exp (-ζ₀) * σ₀ * ‖g‖) ≤ Real.exp ζ₀ * ‖f‖ :=
        mul_le_mul_of_nonneg_left h6 hEpos.le
      have h8 : Real.exp ζ₀ * (Real.exp (-ζ₀) * σ₀ * ‖g‖) = ‖g‖ * σ₀ := by
        calc Real.exp ζ₀ * (Real.exp (-ζ₀) * σ₀ * ‖g‖)
            = (Real.exp ζ₀ * Real.exp (-ζ₀)) * σ₀ * ‖g‖ := by ring
          _ = ‖g‖ * σ₀ := by rw [hE]; ring
      linarith
  /-- Step 3: `|m*(z)| = |(S* g)(z)| ≤ ‖g‖`. -/
  have hm : |meanAmpFun Φ P f lam ρ z| ≤ ‖g‖ := by
    rw [meanAmpFun_eq_regRidgelet Φ P ν₀ f hlam hβ ρ hρ hmin]
    exact abs_analysis_le Φ P g z
  refine ⟨hm.trans hgle, fun κ₀ hκ₀ => (hm.trans hgle).trans ?_⟩
  have hκ : 0 ≤ lam / β := by positivity
  have hζ : ζ₀ ≤ κ₀ * U ^ 2 / 2 := by rw [hζ₀]; nlinarith [sq_nonneg U]
  gcongr

end FiniteDim

end LeanTends2Ridgelet
