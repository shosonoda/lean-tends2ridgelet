import Mathlib
import Architect
import LeanTends2Ridgelet.Rates.Main
import LeanTends2Ridgelet.SampleThreshold.Main
import LeanTends2Ridgelet.SampleThreshold.LinearizationRate

/-!
# Joint schedule of the sample size and the regularization

`thm:joint-schedule` and `cor:joint-schedule-improved` of the paper: the sample size `N` and the
regularization parameters `(λ_N, β_N)` move together, and the error of the learned regularized
ridgelet transform `m_{ρ_N^*}` against the canonical ridgelet transform `u†` is bounded, with
probability at least `1 − δ`, by an explicit constant times a power of `N`. The proof is the
triangle inequality
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ sup_z |m_N(z) − m*(z)| + ‖m* − u†‖_{L²(ν₀)}` (`eq:joint-triangle`),
with the everywhere-defined versions `m_N = −g_N/λ`, `m* = −g*/λ` of the conditional mean
amplitudes: the first term is the sample stage (Section 5), the second the regularization stage
(Section 10), and the schedule balances the two.

* `scheduleLam p N = N^{−1/p}`, the schedule `λ_N`, and `statConst`, the statistical constant
  `C_stat(m, δ)` of `eq:C-stat`, are defined in `Setting/Rates`;
* `thm:joint-schedule` (i) (`joint_schedule_sinf`): under (S$_\infty$) for `λ ≤ 1`, `β ≡ β₀`,
  with the rate `N^{−1/4}` of `cor:m3-convergence` (b) and `λ_N = N^{−1/(4(a+2))}`, the error is
  `[(2Ymax + √(2β₀/π)) C_stat + 2C₁/β₀ + ‖g₀‖] N^{−a/(4(a+2))}`;
* `thm:joint-schedule` (ii) (`joint_schedule_highTemp`): without (S$_\infty$), along the
  high-temperature schedule `β_N = λ_N^{−a}`, the error is
  `[(2Ymax + 1) C_stat + 4C₂ + ‖g₀‖] N^{−a/(4(a+2))}`;
* `cor:joint-schedule-improved` (iii) (`joint_schedule_improved_highTemp`): with the rate
  `N^{−1/2}` of `cor:m3-convergence-prime` (b), whose constants `c₁ = max{1, 1/λ, M_*/√β}` and
  `E_* = M_* + Ymax` are formalized with `M_* = Ymax/λ` (`cOne`), along the high-temperature
  schedule with `λ_N = N^{−1/(2(a+3))}`, the error is
  `[24 max{1, Ymax} Ymax D'(δ) + 4C₂ + ‖g₀‖] N^{−a/(2(a+3))}` for `N` above an explicit
  threshold.

The parts (i), (ii) of `cor:joint-schedule-improved` (rates `N^{−a/(2(a+2))}`, `N^{−a/(2a+5)}`)
use the sup norm `M_*` of the *population* minimizer (`Binf` under (S$_\infty$), `c_u λ^{−1/2}` by
`lem:sqrt-lambda-sup`) inside `c₁` and `E_*`; the Lean version of `thm:m3-double-prime` fixes

`M_* = Ymax/λ`; parts (i) and (ii) are `joint_schedule_improved_sinf'` and
  `joint_schedule_improved_highTemp'` below, via the generalized `cOne'` (`M₁ = B∞`, resp.
  `M₁ = c_u/√λ`), with the paper's constants.

The source condition is `SourceCondition Φ P ν₀ f a G` with `0 < a ≤ 1` (so `min a 1 = a`), the
source norm `‖g₀‖ ≤ G`; the population minimizer for `(λ_N, β_N)` is a `PopulationMinimizer`
and the empirical minimizers are `EmpiricalMinimizers` for the same parameters.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The schedule `λ_N = N^{−1/p}` and its arithmetic -/

theorem scheduleLam_pos {p : ℝ} {N : ℕ} (hN : 0 < N) : 0 < scheduleLam p N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

theorem scheduleLam_le_one {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) : scheduleLam p N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by rw [neg_nonpos]; positivity)

/-- `λ_N^a = N^{−a/p}`. -/
theorem scheduleLam_rpow {p : ℝ} {N : ℕ} (a : ℝ) :
    scheduleLam p N ^ a = (N : ℝ) ^ (-(a / p)) := by
  unfold scheduleLam
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

/-- The balancing identity: `λ_N^{−k} N^{−q} = λ_N^a` when `k − qp = −a`. -/
theorem one_div_scheduleLam_pow_mul {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) (k : ℕ)
    {q a : ℝ} (h : (k : ℝ) - q * p = -a) :
    1 / scheduleLam p N ^ k * (N : ℝ) ^ (-q) = scheduleLam p N ^ a := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold scheduleLam
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, one_div,
    ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
  congr 1
  have hk : (k : ℝ) = -a + q * p := by linarith
  rw [hk]
  field_simp
  ring

theorem one_div_sqrt_eq_rpow (N : ℕ) : 1 / √(N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg N), one_div]

theorem one_div_sqrt_sqrt_eq_rpow (N : ℕ) : 1 / √√(N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N),
    Real.rpow_neg (Nat.cast_nonneg N), one_div]
  norm_num

/-- `x ≤ x^a` for `0 < x ≤ 1` and `a ≤ 1`. -/
theorem le_rpow_self_of_le_one {x a : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (ha : a ≤ 1) :
    x ≤ x ^ a := by
  have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ha
  rwa [Real.rpow_one] at this

theorem sqrt_sqrt_le_sqrt {N : ℕ} (hN : 0 < N) : √√(N : ℝ) ≤ √(N : ℝ) := by
  have h1 : √(1 : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN)
  rw [Real.sqrt_one] at h1
  rw [Real.sqrt_le_left (Real.sqrt_nonneg _)]
  nlinarith

/-! ### The statistical constant `C_stat` -/

theorem statConst_nonneg {C : ℝ} (hC : 0 ≤ C) (m : ℕ) (δ : ℝ) : 0 ≤ statConst C m δ := by
  unfold statConst
  positivity

/-- **`eq:C-stat`.** `√(2Δ_N) + Δ'_N ≤ (B + Ymax) C_stat N^{−1/4}` for the rates
`Δ_N ≤ D(δ/2)/√N`, `Δ'_N ≤ D'(δ)/√N` of `cor:m3-convergence` (e) and `N ≥ 1`. -/
@[blueprint "lem:C-stat"
  (statement := /-- With $D(\delta/2)\le(B+\Ymax)^2[4C_{\mathrm P}\sqrt{m+1}
    +\sqrt{\tfrac12\log(4/\delta)}]$ and $N^{-1/2}\le N^{-1/4}$ for $N\ge1$,
    $\sqrt{2D(\delta/2)/\sqrt N}+D'(\delta)/\sqrt N
    \le(B+\Ymax)\,C_{\mathrm{stat}}(m,\delta)\,N^{-1/4}$. -/)]
theorem rate_le_statConst {C B Ymax : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) (m : ℕ)
    (δ : ℝ) {N : ℕ} (hN : 0 < N) :
    √(2 * (rateConst C B Ymax m (δ / 2) / √N)) + residualRateConst C B Ymax m δ / √N ≤
      (B + Ymax) * statConst C m δ * (1 / √√(N : ℝ)) := by
  unfold rateConst residualRateConst statConst
  have hlog : Real.log (2 / (δ / 2)) = Real.log (4 / δ) := by
    rw [div_div_eq_mul_div]; norm_num
  rw [hlog]
  set E := B + Ymax with hE_def
  have hE : 0 ≤ E := by positivity
  set S₁ := 4 * C * √((m : ℝ) + 1) + √(1 / 2 * Real.log (4 / δ)) with hS₁_def
  have hS₁ : 0 ≤ S₁ := by positivity
  have hS₂ : 0 ≤ 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) := by positivity
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hssN : 0 < √√(N : ℝ) := Real.sqrt_pos.mpr hsN
  have hss : √√(N : ℝ) ≤ √(N : ℝ) := sqrt_sqrt_le_sqrt hN
  /-- Step 1: `D(δ/2) ≤ E² S₁`. -/
  have hD : 4 * C * B * E * √((m : ℝ) + 1) + E ^ 2 * √(1 / 2 * Real.log (4 / δ)) ≤
      E ^ 2 * S₁ := by
    have h1 : 4 * C * B * E * √((m : ℝ) + 1) ≤ 4 * C * E * E * √((m : ℝ) + 1) := by
      gcongr; linarith
    rw [hS₁_def]
    nlinarith
  /-- Step 2: `√(2D/√N) ≤ E √(2S₁) N^{−1/4}`. -/
  have h1 : √(2 * ((4 * C * B * E * √((m : ℝ) + 1) + E ^ 2 * √(1 / 2 * Real.log (4 / δ))) / √N))
      ≤ E * √(2 * S₁) * (1 / √√(N : ℝ)) := by
    calc √(2 * ((4 * C * B * E * √((m : ℝ) + 1) + E ^ 2 * √(1 / 2 * Real.log (4 / δ))) / √N))
        ≤ √(E ^ 2 * (2 * S₁) / √N) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith) hsN.le
      _ = E * √(2 * S₁) * (1 / √√(N : ℝ)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE]
          ring
  /-- Step 3: `D'/√N ≤ E S₂ N^{−1/4}`. -/
  have h2 : E * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) / √N ≤
      E * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) * (1 / √√(N : ℝ)) := by
    rw [div_eq_mul_one_div]
    gcongr
  calc _ ≤ E * √(2 * S₁) * (1 / √√(N : ℝ)) +
        E * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) * (1 / √√(N : ℝ)) :=
        add_le_add h1 h2
    _ = _ := by ring

/-! ### The moment constant along the schedules -/

/-- For `λ ≤ 1` and fixed `β₀`, `B + Ymax ≤ (2Ymax + √(2β₀/π))/λ`. -/
theorem momentBound_add_le_of_le_one {lam β₀ Ymax : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hβ₀ : 0 < β₀) (hYm : 0 ≤ Ymax) :
    momentBound lam β₀ Ymax + Ymax ≤ (2 * Ymax + √(2 * β₀ / Real.pi)) / lam := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 : √(2 * β₀ / (Real.pi * lam)) ≤ √(2 * β₀ / Real.pi) / lam := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by positivity), div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) hπ.le
  have h2 : Ymax ≤ Ymax / lam := by
    rw [le_div_iff₀ hlam]; nlinarith
  unfold momentBound
  have : (2 * Ymax + √(2 * β₀ / Real.pi)) / lam =
      Ymax / lam + √(2 * β₀ / Real.pi) / lam + Ymax / lam := by
    ring
  rw [this]
  linarith

/-- Along the high-temperature schedule `β = λ^{−a}` with `0 < a ≤ 1`, `λ ≤ 1`:
`B + Ymax ≤ (2Ymax + 1)/λ`. -/
theorem momentBound_highTemp_add_le {lam a Ymax : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (ha1 : a ≤ 1) (hYm : 0 ≤ Ymax) :
    momentBound lam (lam ^ (-a)) Ymax + Ymax ≤ (2 * Ymax + 1) / lam := by
  have hβ : lam ^ (-a) ≤ 1 / lam := by
    rw [one_div, ← Real.rpow_neg_one lam]
    exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
  have hβ0 : 0 ≤ lam ^ (-a) := by positivity
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have h1 : √(2 * lam ^ (-a) / (Real.pi * lam)) ≤ 1 / lam := by
    rw [Real.sqrt_le_left (by positivity), div_pow, one_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : lam ^ (-a) * lam ≤ 1 := by rw [le_div_iff₀ hlam] at hβ; exact hβ
    nlinarith [mul_nonneg hβ0 hlam.le, sq_nonneg lam]
  have h2 : Ymax ≤ Ymax / lam := by
    rw [le_div_iff₀ hlam]; nlinarith
  unfold momentBound
  have : (2 * Ymax + 1) / lam = Ymax / lam + 1 / lam + Ymax / lam := by ring
  rw [this]
  linarith

/-! ### The `L²(ν₀)` norm of a uniformly small difference -/

/-- `‖u − v‖_{L²(ν)} ≤ sup |u − v|` for a probability measure `ν`, in terms of representatives. -/
theorem norm_sub_le_of_forall_abs_le {ν : Measure Z} [IsProbabilityMeasure ν] (u v : Lp ℝ 2 ν)
    {u' v' : Z → ℝ} (hu : (u : Z → ℝ) =ᵐ[ν] u') (hv : (v : Z → ℝ) =ᵐ[ν] v') {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ z, |u' z - v' z| ≤ c) : ‖u - v‖ ≤ c := by
  have := Lp.norm_le_of_ae_bound (f := u - v) hc ?_
  · simpa [measureUnivNNReal] using this
  · filter_upwards [Lp.coeFn_sub u v, hu, hv] with z hz hu hv
    rw [hz, Pi.sub_apply, hu, hv, Real.norm_eq_abs]
    exact h z

/-! ### The dictionary for the empirical mean amplitude -/

section Dictionary

variable (Φ : Feature X Z) {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN] (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)

include hlam hβ hρN

/-- The everywhere-defined mean amplitude of the empirical problem is `m_N = −g_N/λ`. -/
theorem meanAmpFun_sample_eq_empCoeff :
    meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ρN =
      empCoeff Φ ω lam ρN := by
  funext z
  unfold meanAmpFun empCoeff
  rw [analysis_residualLp_sample Φ _ _ ρN (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρN hρN).1]

/-- For a minimizer of the empirical free energy, the everywhere-defined mean amplitude of the
empirical problem is the empirical regularized ridgelet transform `R^N_{λ,ν_N^*} y`. -/
theorem meanAmpFun_sample_eq_sampleRidgelet (hminN : ∀ ρ ∈ Domain lam β ν₀,
      sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ) :
    meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ρN =
      sampleRidgelet Φ ω (hiddenMarginal ρN) lam :=
  meanAmpFun_eq_regRidgelet (Φ.sample _) (uniformFin N) ν₀ (toLpFin _) hlam hβ ρN hρN
    (isMinimizer_sample_of_isEmpMinimizer Φ _ _ ν₀ ρN hminN)

end Dictionary

/-! ### The joint schedule -/

section JointSchedule

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst} [Nonempty Z]
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- **`thm:joint-schedule` (i): under (S$_\infty$) with `β ≡ β₀`.** Assume the setting of
`thm:m3`, (SC$_a$) with `0 < a ≤ 1` and source norm `G`, the complexity bound
`\Rad_N(Φ) ≤ C_P √((m+1)/N)`, and (S$_\infty$) for the family `λ ≤ 1`, `β = β₀` with constant
`Binf`. With `λ_N = N^{−1/(4(a+2))}`, for every `N ≥ 1`, with probability at least `1 − δ`,
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ [(2Ymax + √(2β₀/π)) C_stat + 2C₁/β₀ + G] N^{−a/(4(a+2))}`, where
`C₁ = sinfConst Binf ‖u†‖ (1/β₀)`. -/
@[blueprint "thm:joint-schedule-sinf"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}, (SC$_a$) with $0<a\le1$, the
    complexity bound $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$ and (S$_\infty$) for the family
    $\lambda\le1$, $\beta=\beta_0$; let $C_1$ be Definition~\ref{def:C1} with
    $\kappa_0=1/\beta_0$. With $\lambda_N:=N^{-1/(4(a+2))}$, for every $N\ge1$, with probability
    at least $1-\delta$,
    \[
      \|m_{\rho_N^*}-u^\dagger\|_{L^2(\nu_0)}\le\Bigl[\bigl(2\Ymax+\sqrt{2\beta_0/\pi}\bigr)
      C_{\mathrm{stat}}+\frac{2C_1}{\beta_0}+\|g_0\|\Bigr]N^{-\frac a{4(a+2)}} .
    \]
    (\eqref{eq:joint-triangle}: the first term is Corollary~\ref{cor:m3-convergence-rate} and
    Lemma~\ref{lem:C-stat} with $B+\Ymax\le(2\Ymax+\sqrt{2\beta_0/\pi})/\lambda$, the second is
    Corollary~\ref{cor:rate-sinf-rates}; at $\lambda=\lambda_N$,
    $\lambda_N^{-2}N^{-1/4}=\lambda_N^a$ and $\lambda_N\le\lambda_N^a$.) -/)]
theorem joint_schedule_sinf {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G) (ha0 : 0 < a)
    (ha1 : a ≤ 1) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {β₀ Binf : ℝ} (hsup : SupNormBound Φ Q.fst f' ν₀ {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = β₀} Binf)
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (4 * (a + 2)) N) β₀ ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (4 * (a + 2)) N) β₀ ν₀ ρN)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (4 * (a + 2)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        ((2 * Ymax + √(2 * β₀ / Real.pi)) * statConst C m δ +
            2 * sinfConst Binf ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ (1 / β₀) / β₀ + G) *
          (N : ℝ) ^ (-(a / (4 * (a + 2))))} := by
  set p : ℝ := 4 * (a + 2) with hp_def
  set lam := scheduleLam p N with hlam_def
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hp : 0 < p := by rw [hp_def]; nlinarith
  haveI := hS.prob
  have hlam1 : lam ≤ 1 := scheduleLam_le_one hp hN
  have hYm := hS.nonneg
  have hS₀ : 0 ≤ statConst C m δ := statConst_nonneg hC m δ
  set u := canonicalRidgelet Φ Q.fst ν₀ f' with hu_def
  set K := 2 * Ymax + √(2 * β₀ / Real.pi) with hK_def
  have hK : 0 ≤ K := by positivity
  set L := lam ^ a with hL_def
  /-- The balancing: `λ_N^{−2} N^{−1/4} = λ_N^a = N^{−a/(4(a+2))}` and `λ_N ≤ λ_N^a`. -/
  have hL : 1 / lam ^ 2 * (1 / √√(N : ℝ)) = L := by
    rw [one_div_sqrt_sqrt_eq_rpow]
    exact one_div_scheduleLam_pow_mul hp hN 2 (by rw [hp_def]; push_cast; ring)
  have hlamL : lam ≤ L := le_rpow_self_of_le_one hlam hlam1 ha1
  have hLN : L = (N : ℝ) ^ (-(a / (4 * (a + 2)))) := scheduleLam_rpow a
  /-- The bias term: `cor:rate-sinf` with `κ₀ = 1/β₀`. -/
  have hB := abs_meanAmpFun_le_of_supNormBound Φ Q.fst ν₀ f' ρs hS.kl hS.min hsup
    ⟨hlam, hlam1, rfl⟩
  have hκ : lam / β₀ ≤ 1 / β₀ := div_le_div_of_nonneg_right hlam1 hβ.le
  have hbias := (rates_of_supNormBound Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min hsc hB hκ).1
  rw [min_eq_left ha1] at hbias
  set C₁ := sinfConst Binf ‖u‖ (1 / β₀) with hC₁_def
  have hC₁ : 0 ≤ C₁ := by rw [hC₁_def]; unfold sinfConst; positivity
  refine (convEvent_prob hS hcont hN hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq]
  haveI := hE.prob ω
  /-- The sample term: `cor:m3-convergence` (b), (e) and `eq:C-stat`. -/
  obtain ⟨-, -, -, hrid⟩ := convergence_rate_of_mem_convEvent hS hE hRad hδ0 hδ1 hω
  have hrate := rate_le_statConst hC hS.momentBound_pos.le hYm m δ hN
  have hBY := momentBound_add_le_of_le_one hlam hlam1 hβ hYm
  have hsamp : ∀ z, |meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) lam (ρN ω) z - meanAmpFun Φ Q.fst f' lam ρs z| ≤
        K * statConst C m δ * L := by
    intro z
    rw [meanAmpFun_sample_eq_sampleRidgelet Φ ω ν₀ hlam hβ (ρN ω) (hE.kl ω) (hE.min ω),
      meanAmpFun_eq_regRidgelet Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min]
    calc _ ≤ _ := hrid z
      _ ≤ 1 / lam * ((momentBound lam β₀ Ymax + Ymax) * statConst C m δ * (1 / √√(N : ℝ))) := by
          gcongr
      _ ≤ 1 / lam * (K / lam * statConst C m δ * (1 / √√(N : ℝ))) := by gcongr
      _ = K * statConst C m δ * (1 / lam ^ 2 * (1 / √√(N : ℝ))) := by ring
      _ = K * statConst C m δ * L := by rw [hL]
  have h1 := norm_sub_le_of_forall_abs_le _ _ (coeFn_meanAmpLp' _ _ _ ν₀ _)
    (coeFn_meanAmpLp' _ _ _ ν₀ _) (by positivity) hsamp
  /-- The triangle inequality `eq:joint-triangle`. -/
  calc ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
        (ρN ω) - u‖
      ≤ ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
          (ρN ω) - meanAmpLp Φ Q.fst f' lam ν₀ ρs‖ + ‖meanAmpLp Φ Q.fst f' lam ν₀ ρs - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * statConst C m δ * L + (2 * C₁ * (lam / β₀) + L * G) := add_le_add h1 hbias
    _ ≤ K * statConst C m δ * L + (2 * C₁ * (L / β₀) + L * G) := by gcongr
    _ = (K * statConst C m δ + 2 * C₁ / β₀ + G) * L := by ring
    _ = _ := by rw [hLN]

/-- **`thm:joint-schedule` (ii): without (S$_\infty$), the high-temperature schedule.** Assume
the setting of `thm:m3`, (SC$_a$) with `0 < a ≤ 1` and source norm `G`, and the complexity
bound. With `λ_N = N^{−1/(4(a+2))}` and `β_N = λ_N^{−a}` (so `κ_N = λ_N^{1+a}`), for every
`N ≥ 1`, with probability at least `1 − δ`,
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ [(2Ymax + 1) C_stat + 4C₂ + G] N^{−a/(4(a+2))}`, where
`C₂ = highTempConst ‖u†‖ 1 1` (`eq:C2` with `β₀ = κ₀ = 1`). -/
@[blueprint "thm:joint-schedule-high-temperature"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}, (SC$_a$) with $0<a\le1$ and the
    complexity bound. With $\lambda_N:=N^{-1/(4(a+2))}$ and $\beta_N:=\lambda_N^{-a}$, for every
    $N\ge1$, with probability at least $1-\delta$,
    \[
      \|m_{\rho_N^*}-u^\dagger\|_{L^2(\nu_0)}\le\Bigl[(2\Ymax+1)C_{\mathrm{stat}}+4C_2
      +\|g_0\|\Bigr]N^{-\frac a{4(a+2)}} ,
    \]
    where $C_2$ is Definition~\ref{def:C2} with $\beta_0=\kappa_0=1$. ($\beta_N\ge1$ and
    $\kappa_N=\lambda_N^{1+a}\le1$, so Corollary~\ref{cor:rate-high-temperature-rates} applies
    with $\beta_0=\kappa_0=1$ and $2C_2(\beta_N^{-1}+\kappa_N)\le4C_2\lambda_N^a$; moreover
    $B+\Ymax\le(2\Ymax+1)/\lambda$ for $\lambda\le1$, $a\le1$.) -/)]
theorem joint_schedule_highTemp {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (4 * (a + 2)) N)
      (scheduleLam (4 * (a + 2)) N ^ (-a)) ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (4 * (a + 2)) N)
      (scheduleLam (4 * (a + 2)) N ^ (-a)) ν₀ ρN)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (4 * (a + 2)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        ((2 * Ymax + 1) * statConst C m δ +
            4 * highTempConst ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ 1 1 + G) *
          (N : ℝ) ^ (-(a / (4 * (a + 2))))} := by
  set p : ℝ := 4 * (a + 2) with hp_def
  set lam := scheduleLam p N with hlam_def
  set β := lam ^ (-a) with hβ_def
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hp : 0 < p := by rw [hp_def]; nlinarith
  haveI := hS.prob
  have hlam1 : lam ≤ 1 := scheduleLam_le_one hp hN
  have hYm := hS.nonneg
  have hS₀ : 0 ≤ statConst C m δ := statConst_nonneg hC m δ
  set u := canonicalRidgelet Φ Q.fst ν₀ f' with hu_def
  set L := lam ^ a with hL_def
  have hL0 : 0 ≤ L := by positivity
  /-- The balancing: `λ_N^{−2} N^{−1/4} = λ_N^a = N^{−a/(4(a+2))}`. -/
  have hL : 1 / lam ^ 2 * (1 / √√(N : ℝ)) = L := by
    rw [one_div_sqrt_sqrt_eq_rpow]
    exact one_div_scheduleLam_pow_mul hp hN 2 (by rw [hp_def]; push_cast; ring)
  have hLN : L = (N : ℝ) ^ (-(a / (4 * (a + 2)))) := scheduleLam_rpow a
  /-- The high-temperature schedule: `β_N ≥ 1`, `κ_N ≤ 1`, `1/β_N = λ_N^a`,
  `κ_N = λ_N^{1+a} ≤ λ_N^a`. -/
  have hβ1 : 1 ≤ β :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by linarith)
  have hβinv : 1 / β = L := by
    rw [hβ_def, Real.rpow_neg hlam.le, one_div, inv_inv]
  have hκL : lam / β ≤ L := by
    rw [hβ_def, Real.rpow_neg hlam.le, div_eq_mul_inv, inv_inv]
    exact mul_le_of_le_one_left hL0 hlam1
  have hκ : lam / β ≤ 1 := hκL.trans (Real.rpow_le_one hlam.le hlam1 ha0.le)
  /-- The bias term: `cor:rate-high-temperature` with `β₀ = κ₀ = 1`. -/
  have hbias := (rates_highTemp Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min hsc one_pos hβ1 hκ).1
  rw [min_eq_left ha1] at hbias
  set C₂ := highTempConst ‖u‖ 1 1 with hC₂_def
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂_def]; unfold highTempConst
    exact mul_nonneg (by positivity) (le_max_of_le_right (by norm_num))
  refine (convEvent_prob hS hcont hN hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq]
  haveI := hE.prob ω
  /-- The sample term: `cor:m3-convergence` (b), (e) and `eq:C-stat`. -/
  obtain ⟨-, -, -, hrid⟩ := convergence_rate_of_mem_convEvent hS hE hRad hδ0 hδ1 hω
  have hrate := rate_le_statConst hC hS.momentBound_pos.le hYm m δ hN
  have hBY := momentBound_highTemp_add_le hlam hlam1 ha1 hYm
  have hsamp : ∀ z, |meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) lam (ρN ω) z - meanAmpFun Φ Q.fst f' lam ρs z| ≤
        (2 * Ymax + 1) * statConst C m δ * L := by
    intro z
    rw [meanAmpFun_sample_eq_sampleRidgelet Φ ω ν₀ hlam hβ (ρN ω) (hE.kl ω) (hE.min ω),
      meanAmpFun_eq_regRidgelet Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min]
    calc _ ≤ _ := hrid z
      _ ≤ 1 / lam * ((momentBound lam β Ymax + Ymax) * statConst C m δ * (1 / √√(N : ℝ))) := by
          gcongr
      _ ≤ 1 / lam * ((2 * Ymax + 1) / lam * statConst C m δ * (1 / √√(N : ℝ))) := by gcongr
      _ = (2 * Ymax + 1) * statConst C m δ * (1 / lam ^ 2 * (1 / √√(N : ℝ))) := by ring
      _ = (2 * Ymax + 1) * statConst C m δ * L := by rw [hL]
  have h1 := norm_sub_le_of_forall_abs_le _ _ (coeFn_meanAmpLp' _ _ _ ν₀ _)
    (coeFn_meanAmpLp' _ _ _ ν₀ _) (by positivity) hsamp
  /-- The triangle inequality `eq:joint-triangle`. -/
  calc ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
        (ρN ω) - u‖
      ≤ ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
          (ρN ω) - meanAmpLp Φ Q.fst f' lam ν₀ ρs‖ + ‖meanAmpLp Φ Q.fst f' lam ν₀ ρs - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * Ymax + 1) * statConst C m δ * L + (2 * C₂ * (1 / β + lam / β) + L * G) :=
        add_le_add h1 hbias
    _ ≤ (2 * Ymax + 1) * statConst C m δ * L + (2 * C₂ * (L + L) + L * G) := by
        gcongr
        exact hβinv.le
    _ = ((2 * Ymax + 1) * statConst C m δ + 4 * C₂ + G) * L := by ring
    _ = _ := by rw [hLN]

/-- **`cor:joint-schedule-improved` (iii): the `N^{−1/2}` route, the high-temperature schedule,
with `M_* ≤ Ymax/λ`.** Assume the setting of `thm:m3`, (SC$_a$) with `0 < a ≤ 1`, the
complexity bounds `\Rad_N(Φ) ≤ C_P √((m+1)/N)`, `\Rad_N(Ψ) ≤ C'_P √((m+1)/N)`, `Ymax > 0`, and
`N` above the threshold `N^{(a+1)/(a+3)} ≥ 64 max{1, Ymax}⁴ D''(δ)²` (the condition
`N ≥ N_B(δ)` of `thm:m3-double-prime` along the schedule). With `λ_N = N^{−1/(2(a+3))}` and
`β_N = λ_N^{−a}`, with probability at least `1 − δ`,
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ [24 max{1, Ymax} Ymax D'(δ) + 4C₂ + G] N^{−a/(2(a+3))}`. -/
@[blueprint "cor:joint-schedule-improved-iii"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}, (SC$_a$) with $0<a\le1$, the
    complexity bounds of Lemmas~\ref{lem:tanh-complexity} and~\ref{lem:psi-complexity}, and let
    $D'=D'(\delta)$, $D''=D''(\delta)$ be as in \eqref{eq:D-prime-double-prime}. Put
    $\lambda_N:=N^{-1/(2(a+3))}$ and $\beta_N:=\lambda_N^{-a}$. Then for
    $N^{(a+1)/(a+3)}\ge64\max\{1,\Ymax\}^4D''{}^2$ (which is $N\ge N_B(\delta)$ along the
    schedule, since $c_1\le\max\{1,\Ymax\}/\lambda_N$), with probability at least $1-\delta$,
    \[
      \|m_{\rho_N^*}-u^\dagger\|_{L^2(\nu_0)}\le\Bigl[24\max\{1,\Ymax\}\Ymax D'+4C_2
      +\|g_0\|\Bigr]N^{-\frac a{2(a+3)}} ;
    \]
    the rate is $N^{-1/8}$ for $a=1$. (\eqref{eq:joint-triangle} with
    \eqref{eq:ridgelet-rate-half}: along the schedule $c_1\le\max\{1,\Ymax\}/\lambda$ and
    $E_*\le2\Ymax/\lambda$, so $\sup|m_N-m^*|\le24\max\{1,\Ymax\}\Ymax D'\lambda^{-3}N^{-1/2}$;
    balance $\lambda^{-3}N^{-1/2}=\lambda^a$.) -/)]
theorem joint_schedule_improved_highTemp {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C C' : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) (hYpos : 0 < Ymax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : 64 * max 1 Ymax ^ 4 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2 ≤
      (N : ℝ) ^ ((a + 1) / (a + 3)))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (2 * (a + 3)) N)
      (scheduleLam (2 * (a + 3)) N ^ (-a)) ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (2 * (a + 3)) N)
      (scheduleLam (2 * (a + 3)) N ^ (-a)) ν₀ ρN) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (2 * (a + 3)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        (24 * max 1 Ymax * Ymax * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) +
            4 * highTempConst ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ 1 1 + G) *
          (N : ℝ) ^ (-(a / (2 * (a + 3))))} := by
  set p : ℝ := 2 * (a + 3) with hp_def
  set lam := scheduleLam p N with hlam_def
  set β := lam ^ (-a) with hβ_def
  set D' := 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD'_def
  set D'' := 2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD''_def
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hp : 0 < p := by rw [hp_def]; nlinarith
  haveI := hS.prob
  have hlam1 : lam ≤ 1 := scheduleLam_le_one hp hNpos
  have hYm := hS.nonneg
  have hD'0 : 0 ≤ D' := by positivity
  set u := canonicalRidgelet Φ Q.fst ν₀ f' with hu_def
  set L := lam ^ a with hL_def
  have hL0 : 0 ≤ L := by positivity
  /-- The balancing: `λ_N^{−3} N^{−1/2} = λ_N^a = N^{−a/(2(a+3))}`. -/
  have hL : 1 / lam ^ 3 * (1 / √(N : ℝ)) = L := by
    rw [one_div_sqrt_eq_rpow]
    exact one_div_scheduleLam_pow_mul hp hNpos 3 (by rw [hp_def]; push_cast; ring)
  have hLN : L = (N : ℝ) ^ (-(a / (2 * (a + 3)))) := scheduleLam_rpow a
  /-- The high-temperature schedule: `β_N ≥ 1`, `κ_N ≤ 1`, `1/β_N = λ_N^a`, `κ_N ≤ λ_N^a`. -/
  have hβ1 : 1 ≤ β :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by linarith)
  have hβinv : 1 / β = L := by
    rw [hβ_def, Real.rpow_neg hlam.le, one_div, inv_inv]
  have hκL : lam / β ≤ L := by
    rw [hβ_def, Real.rpow_neg hlam.le, div_eq_mul_inv, inv_inv]
    exact mul_le_of_le_one_left hL0 hlam1
  have hκ : lam / β ≤ 1 := hκL.trans (Real.rpow_le_one hlam.le hlam1 ha0.le)
  /-- The bias term: `cor:rate-high-temperature` with `β₀ = κ₀ = 1`. -/
  have hbias := (rates_highTemp Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min hsc one_pos hβ1 hκ).1
  rw [min_eq_left ha1] at hbias
  set C₂ := highTempConst ‖u‖ 1 1 with hC₂_def
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂_def]; unfold highTempConst
    exact mul_nonneg (by positivity) (le_max_of_le_right (by norm_num))
  /-- The constants of `thm:m3-double-prime` along the schedule: `c₁ ≤ max{1, Ymax}/λ` and
  `E_* ≤ 2Ymax/λ`, and the threshold `N ≥ N_B(δ)`. -/
  have hc₁ : cOne lam β Ymax ≤ max 1 Ymax / lam := by
    unfold cOne
    have h1 : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    have h2 : 1 / lam ≤ max 1 Ymax / lam := div_le_div_of_nonneg_right (le_max_left _ _) hlam.le
    have hsβ : 1 ≤ √β := by
      have := Real.sqrt_le_sqrt hβ1
      rwa [Real.sqrt_one] at this
    have h3 : Ymax / lam / √β ≤ max 1 Ymax / lam := by
      calc Ymax / lam / √β ≤ Ymax / lam / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hsβ
        _ = Ymax / lam := div_one _
        _ ≤ max 1 Ymax / lam := div_le_div_of_nonneg_right (le_max_right _ _) hlam.le
    exact max_le (h1.trans h2) (max_le h2 h3)
  have hE' : Ymax / lam + Ymax ≤ 2 * Ymax / lam := by
    have : Ymax ≤ Ymax / lam := by rw [le_div_iff₀ hlam]; nlinarith
    have e : 2 * Ymax / lam = Ymax / lam + Ymax / lam := by ring
    linarith
  have hNB : 64 * cOne lam β Ymax ^ 4 * D'' ^ 2 ≤ (N : ℝ) := by
    have hc0 : 0 ≤ cOne lam β Ymax := zero_le_one.trans (one_le_cOne _ _ _)
    calc 64 * cOne lam β Ymax ^ 4 * D'' ^ 2 ≤ 64 * (max 1 Ymax / lam) ^ 4 * D'' ^ 2 := by gcongr
      _ = 64 * max 1 Ymax ^ 4 * D'' ^ 2 * (1 / lam ^ 4) := by ring
      _ ≤ (N : ℝ) ^ ((a + 1) / (a + 3)) * (1 / lam ^ 4) := by gcongr
      _ = (N : ℝ) := by
          rw [hlam_def, scheduleLam, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
            ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
          have ha3 : a + 3 ≠ 0 := by linarith
          rw [show (a + 1) / (a + 3) + -(-(1 / p) * ((4 : ℕ) : ℝ)) = 1 by
            rw [hp_def]; push_cast; field_simp; ring]
          exact Real.rpow_one _
  refine (linGoodEvent_prob Φ Q ν₀ hlam hβ hS.labels f' hS.norm_le ρs hS.kl hS.min hcont hYpos
    hNpos hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq]
  haveI := hE.prob ω
  /-- The sample term: `cor:m3-convergence-prime` (b) in the `√N` form. -/
  obtain ⟨-, -, -, -, hm, -⟩ := m3_double_prime_rate Φ Q ν₀ hlam hβ hS.regression hS.bound
    hS.labels f' hS.ae_eq hS.norm_le ρs hS.kl hS.min ω (ρN ω) (hE.kl ω) (hE.min ω) m hRad hRad'
    hNB hω
  have hsamp : ∀ z, |meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) lam (ρN ω) z - meanAmpFun Φ Q.fst f' lam ρs z| ≤
        24 * max 1 Ymax * Ymax * D' * L := by
    intro z
    rw [meanAmpFun_sample_eq_empCoeff Φ ω ν₀ hlam hβ (ρN ω) (hE.kl ω)]
    calc |empCoeff Φ ω lam (ρN ω) z - popCoeff Φ Q f' lam ρs z|
        ≤ 12 * cOne lam β Ymax * (Ymax / lam + Ymax) * D' / (lam * √N) := hm z
      _ ≤ 12 * (max 1 Ymax / lam) * (2 * Ymax / lam) * D' / (lam * √N) := by gcongr
      _ = 24 * max 1 Ymax * Ymax * D' * (1 / lam ^ 3 * (1 / √(N : ℝ))) := by ring
      _ = 24 * max 1 Ymax * Ymax * D' * L := by rw [hL]
  have h1 := norm_sub_le_of_forall_abs_le _ _ (coeFn_meanAmpLp' _ _ _ ν₀ _)
    (coeFn_meanAmpLp' _ _ _ ν₀ _) (by positivity) hsamp
  /-- The triangle inequality `eq:joint-triangle`. -/
  calc ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
        (ρN ω) - u‖
      ≤ ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
          (ρN ω) - meanAmpLp Φ Q.fst f' lam ν₀ ρs‖ + ‖meanAmpLp Φ Q.fst f' lam ν₀ ρs - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 24 * max 1 Ymax * Ymax * D' * L + (2 * C₂ * (1 / β + lam / β) + L * G) :=
        add_le_add h1 hbias
    _ ≤ 24 * max 1 Ymax * Ymax * D' * L + (2 * C₂ * (L + L) + L * G) := by
        gcongr
        exact hβinv.le
    _ = (24 * max 1 Ymax * Ymax * D' + 4 * C₂ + G) * L := by ring
    _ = _ := by rw [hLN]

/-- **`cor:joint-schedule-improved`, the `N^{−1/2}` route under (S$_\infty$) with `β ≡ β₀`, with
`M_* ≤ Ymax/λ`.** Assume the setting of `thm:m3`, (SC$_a$) with `0 < a ≤ 1`, the complexity
bounds, `Ymax > 0`, (S$_\infty$) for the family `λ ≤ 1`, `β = β₀`, and `N` above the threshold
`N^{(a+1)/(a+3)} ≥ 64 max{1, Ymax/√β₀}⁴ D''(δ)²`. With `λ_N = N^{−1/(2(a+3))}`, with probability
at least `1 − δ`,
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ [24 max{1, Ymax/√β₀} Ymax D'(δ) + 2C₁/β₀ + G] N^{−a/(2(a+3))}`.
(The paper's part (i) has the rate `N^{−a/(2(a+2))}` because its `c₁ = 1/λ` and
`E_* ≤ B∞ + Ymax` use the sup norm of the population minimizer; the Lean constants of
`thm:m3-double-prime` use `M_* = Ymax/λ`, which costs one more power of `λ`.) -/
@[blueprint "cor:joint-schedule-improved-sinf-lean"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}, (SC$_a$) with $0<a\le1$, the
    complexity bounds of Lemmas~\ref{lem:tanh-complexity} and~\ref{lem:psi-complexity}, and
    (S$_\infty$) for the family $\lambda\le1$, $\beta=\beta_0$; let $C_1$ be Definition~\ref{def:C1}
    with $\kappa_0=1/\beta_0$ and $M:=\max\{1,\Ymax/\sqrt{\beta_0}\}$. With
    $\lambda_N:=N^{-1/(2(a+3))}$, for $N^{(a+1)/(a+3)}\ge64M^4D''{}^2$, with probability at least
    $1-\delta$,
    \[
      \|m_{\rho_N^*}-u^\dagger\|_{L^2(\nu_0)}\le\Bigl[24M\Ymax D'+\frac{2C_1}{\beta_0}
      +\|g_0\|\Bigr]N^{-\frac a{2(a+3)}} .
    \]
    (As Corollary~\ref{cor:joint-schedule-improved-iii}, with $c_1\le M/\lambda$ and the bias of
    Corollary~\ref{cor:rate-sinf-rates}. The formalized constants $c_1$, $E_*$ of
    Theorem~\ref{thm:m3-double-prime-rate} use $M_*=\Ymax/\lambda$, whence the rate
    $N^{-a/(2(a+3))}$ in place of the paper's $N^{-a/(2(a+2))}$.) -/)]
theorem joint_schedule_improved_sinf {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C C' : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) (hYpos : 0 < Ymax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {β₀ Binf : ℝ}
    (hsup : SupNormBound Φ Q.fst f' ν₀ {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = β₀} Binf)
    (hN : 64 * max 1 (Ymax / √β₀) ^ 4 *
      (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2 ≤ (N : ℝ) ^ ((a + 1) / (a + 3)))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (2 * (a + 3)) N) β₀ ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (2 * (a + 3)) N) β₀ ν₀ ρN) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (2 * (a + 3)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        (24 * max 1 (Ymax / √β₀) * Ymax * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) +
            2 * sinfConst Binf ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ (1 / β₀) / β₀ + G) *
          (N : ℝ) ^ (-(a / (2 * (a + 3))))} := by
  set p : ℝ := 2 * (a + 3) with hp_def
  set lam := scheduleLam p N with hlam_def
  set D' := 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD'_def
  set D'' := 2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD''_def
  set Mc := max 1 (Ymax / √β₀) with hMc_def
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hp : 0 < p := by rw [hp_def]; nlinarith
  haveI := hS.prob
  have hlam1 : lam ≤ 1 := scheduleLam_le_one hp hNpos
  have hYm := hS.nonneg
  have hD'0 : 0 ≤ D' := by positivity
  set u := canonicalRidgelet Φ Q.fst ν₀ f' with hu_def
  set L := lam ^ a with hL_def
  have hL0 : 0 ≤ L := by positivity
  /-- The balancing: `λ_N^{−3} N^{−1/2} = λ_N^a = N^{−a/(2(a+3))}` and `λ_N ≤ λ_N^a`. -/
  have hL : 1 / lam ^ 3 * (1 / √(N : ℝ)) = L := by
    rw [one_div_sqrt_eq_rpow]
    exact one_div_scheduleLam_pow_mul hp hNpos 3 (by rw [hp_def]; push_cast; ring)
  have hlamL : lam ≤ L := le_rpow_self_of_le_one hlam hlam1 ha1
  have hLN : L = (N : ℝ) ^ (-(a / (2 * (a + 3)))) := scheduleLam_rpow a
  /-- The bias term: `cor:rate-sinf` with `κ₀ = 1/β₀`. -/
  have hB := abs_meanAmpFun_le_of_supNormBound Φ Q.fst ν₀ f' ρs hS.kl hS.min hsup
    ⟨hlam, hlam1, rfl⟩
  have hκ : lam / β₀ ≤ 1 / β₀ := div_le_div_of_nonneg_right hlam1 hβ.le
  have hbias := (rates_of_supNormBound Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min hsc hB hκ).1
  rw [min_eq_left ha1] at hbias
  set C₁ := sinfConst Binf ‖u‖ (1 / β₀) with hC₁_def
  have hC₁ : 0 ≤ C₁ := by rw [hC₁_def]; unfold sinfConst; positivity
  /-- The constants of `thm:m3-double-prime` along the schedule: `c₁ ≤ max{1, Ymax/√β₀}/λ`,
  `E_* ≤ 2Ymax/λ`, and the threshold `N ≥ N_B(δ)`. -/
  have hMc1 : 1 ≤ Mc := le_max_left _ _
  have hc₁ : cOne lam β₀ Ymax ≤ Mc / lam := by
    unfold cOne
    have h1 : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    have h2 : 1 / lam ≤ Mc / lam := div_le_div_of_nonneg_right hMc1 hlam.le
    have h3 : Ymax / lam / √β₀ ≤ Mc / lam := by
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hlam.le
    exact max_le (h1.trans h2) (max_le h2 h3)
  have hE' : Ymax / lam + Ymax ≤ 2 * Ymax / lam := by
    have : Ymax ≤ Ymax / lam := by rw [le_div_iff₀ hlam]; nlinarith
    have e : 2 * Ymax / lam = Ymax / lam + Ymax / lam := by ring
    linarith
  have hNB : 64 * cOne lam β₀ Ymax ^ 4 * D'' ^ 2 ≤ (N : ℝ) := by
    have hc0 : 0 ≤ cOne lam β₀ Ymax := zero_le_one.trans (one_le_cOne _ _ _)
    calc 64 * cOne lam β₀ Ymax ^ 4 * D'' ^ 2 ≤ 64 * (Mc / lam) ^ 4 * D'' ^ 2 := by gcongr
      _ = 64 * Mc ^ 4 * D'' ^ 2 * (1 / lam ^ 4) := by ring
      _ ≤ (N : ℝ) ^ ((a + 1) / (a + 3)) * (1 / lam ^ 4) := by gcongr
      _ = (N : ℝ) := by
          rw [hlam_def, scheduleLam, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
            ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
          have ha3 : a + 3 ≠ 0 := by linarith
          rw [show (a + 1) / (a + 3) + -(-(1 / p) * ((4 : ℕ) : ℝ)) = 1 by
            rw [hp_def]; push_cast; field_simp; ring]
          exact Real.rpow_one _
  refine (linGoodEvent_prob Φ Q ν₀ hlam hβ hS.labels f' hS.norm_le ρs hS.kl hS.min hcont hYpos
    hNpos hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq]
  haveI := hE.prob ω
  /-- The sample term: `cor:m3-convergence-prime` (b) in the `√N` form. -/
  obtain ⟨-, -, -, -, hm, -⟩ := m3_double_prime_rate Φ Q ν₀ hlam hβ hS.regression hS.bound
    hS.labels f' hS.ae_eq hS.norm_le ρs hS.kl hS.min ω (ρN ω) (hE.kl ω) (hE.min ω) m hRad hRad'
    hNB hω
  have hsamp : ∀ z, |meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) lam (ρN ω) z - meanAmpFun Φ Q.fst f' lam ρs z| ≤
        24 * Mc * Ymax * D' * L := by
    intro z
    rw [meanAmpFun_sample_eq_empCoeff Φ ω ν₀ hlam hβ (ρN ω) (hE.kl ω)]
    calc |empCoeff Φ ω lam (ρN ω) z - popCoeff Φ Q f' lam ρs z|
        ≤ 12 * cOne lam β₀ Ymax * (Ymax / lam + Ymax) * D' / (lam * √N) := hm z
      _ ≤ 12 * (Mc / lam) * (2 * Ymax / lam) * D' / (lam * √N) := by gcongr
      _ = 24 * Mc * Ymax * D' * (1 / lam ^ 3 * (1 / √(N : ℝ))) := by ring
      _ = 24 * Mc * Ymax * D' * L := by rw [hL]
  have h1 := norm_sub_le_of_forall_abs_le _ _ (coeFn_meanAmpLp' _ _ _ ν₀ _)
    (coeFn_meanAmpLp' _ _ _ ν₀ _) (by positivity) hsamp
  /-- The triangle inequality `eq:joint-triangle`. -/
  calc ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
        (ρN ω) - u‖
      ≤ ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
          (ρN ω) - meanAmpLp Φ Q.fst f' lam ν₀ ρs‖ + ‖meanAmpLp Φ Q.fst f' lam ν₀ ρs - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 24 * Mc * Ymax * D' * L + (2 * C₁ * (lam / β₀) + L * G) := add_le_add h1 hbias
    _ ≤ 24 * Mc * Ymax * D' * L + (2 * C₁ * (L / β₀) + L * G) := by gcongr
    _ = (24 * Mc * Ymax * D' + 2 * C₁ / β₀ + G) * L := by ring
    _ = _ := by rw [hLN]

end JointSchedule

/-! ### `cor:joint-schedule-improved` (i), (ii): the population sup norm inside `c₁` and `E_*` -/

section JointScheduleImproved

/-- The population coefficient `m*` of `Linearization.lean` is the everywhere-defined mean
amplitude `m_{ρ*}` of `Setting/RegularizationLimit.lean` (both are `−S*r*/λ`). -/
theorem popCoeff_eq_meanAmpFun (Φ : Feature X Z) (Q : Measure (X × ℝ)) (f' : Lp ℝ 2 Q.fst)
    (lam : ℝ) (ρs : Measure (ℝ × Z)) :
    popCoeff Φ Q f' lam ρs = meanAmpFun Φ Q.fst f' lam ρs := rfl

/-- The balancing identity with a real exponent `k`: `λ_N^{−k} N^{−q} = λ_N^a` when
`k − qp = −a`. -/
theorem one_div_scheduleLam_rpow_mul {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) {k q a : ℝ}
    (h : k - q * p = -a) :
    1 / scheduleLam p N ^ k * (N : ℝ) ^ (-q) = scheduleLam p N ^ a := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold scheduleLam
  rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, one_div, ← Real.rpow_neg hN0.le,
    ← Real.rpow_add hN0]
  congr 1
  have hk : k = -a + q * p := by linarith
  rw [hk]
  field_simp
  ring

/-- `λ_N ≤ l` if and only if `N ≥ l^{−p}`: the "only if" direction of the threshold. -/
theorem scheduleLam_le_of_rpow_le {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) {l : ℝ} (hl : 0 < l)
    (h : l ^ (-p) ≤ N) : scheduleLam p N ≤ l := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (l ^ (-p)) ^ (1 / p) = l⁻¹ := by
    rw [← Real.rpow_mul hl.le, neg_mul, mul_one_div_cancel hp.ne', Real.rpow_neg_one]
  have h2 : l⁻¹ ≤ (N : ℝ) ^ (1 / p) := by
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h (by positivity)
  unfold scheduleLam
  rw [Real.rpow_neg hN0.le]
  exact inv_le_of_inv_le₀ hl h2

/-- `x^s ≤ y` implies `x ≤ y^{1/s}` for `x ≥ 0`, `s > 0`. -/
theorem le_rpow_one_div_of_rpow_le {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (h : x ^ s ≤ y) :
    x ≤ y ^ (1 / s) := by
  calc x = (x ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel hs.ne', Real.rpow_one]
    _ ≤ y ^ (1 / s) := Real.rpow_le_rpow (Real.rpow_nonneg hx s) h (by positivity)

/-- `N^e λ_N^{−k} = N` when `e + k/p = 1`. -/
theorem rpow_mul_one_div_scheduleLam_pow {p : ℝ} (_hp : 0 < p) {N : ℕ} (hN : 0 < N) (k : ℕ)
    {e : ℝ} (h : e + k / p = 1) : (N : ℝ) ^ e * (1 / scheduleLam p N ^ k) = N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [scheduleLam, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le,
    ← Real.rpow_add hN0]
  rw [show e + -(-(1 / p) * (k : ℝ)) = e + k / p by ring, h]
  exact Real.rpow_one _

/-- `λ^{5/2} = λ² √λ`. -/
theorem rpow_five_halves_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (5 / 2 : ℝ) = lam ^ 2 * √lam := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hlam]
  norm_num

variable {Φ : Feature X Z} {Q : Measure (X × ℝ)} [IsProbabilityMeasure Q] {Ymax : ℝ}
  {ν₀ : Measure Z} [IsProbabilityMeasure ν₀] {f : X → ℝ} {f' : Lp ℝ 2 Q.fst} [Nonempty Z]
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
include hcont

/-- **`cor:joint-schedule-improved` (i): under (S$_\infty$) with `β ≡ β₀`.** Assume the setting
of `thm:m3`, (SC$_a$) with `0 < a ≤ 1` and source norm `G`, the complexity bounds
`\Rad_N(Φ) ≤ C_P √((m+1)/N)`, `\Rad_N(Ψ) ≤ C'_P √((m+1)/N)`, `Ymax > 0`, and (S$_\infty$) for the
family `λ ≤ 1`, `β = β₀` with constant `B∞`. Put `λ₁ = min{1, √β₀/B∞}` and
`λ_N = N^{−1/(2(a+2))}`. For `N ≥ N_(i) = max{λ₁^{−2(a+2)}, (64 D''²)^{(a+2)/a}}`, with probability
at least `1 − δ`,
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ [12 (B∞ + Ymax) D' + 2C₁/β₀ + G] N^{−a/(2(a+2))}`, where
`C₁ = sinfConst B∞ ‖u†‖ (1/β₀)`. (`thm:m3-double-prime-rate-general` with `M₁ = B∞`: for
`λ ≤ λ₁`, `c₁ = 1/λ` and `E_* = B∞ + Ymax`.) -/
@[blueprint "cor:joint-schedule-improved-i"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}, (SC$_a$) with $0<a\le1$, the
    complexity bounds of Lemmas~\ref{lem:tanh-complexity} and~\ref{lem:psi-complexity}, and
    (S$_\infty$) for the family $\lambda\le1$, $\beta=\beta_0$ with constant $B_\infty$; let $C_1$
    be Definition~\ref{def:C1} with $\kappa_0=1/\beta_0$, and $D'=D'(\delta)$, $D''=D''(\delta)$
    as in \eqref{eq:D-prime-double-prime}. Put $\lambda_1:=\min\{1,\sqrt{\beta_0}/B_\infty\}$ and
    $\lambda_N:=N^{-1/(2(a+2))}$. Then for
    $N\ge N_{(i)}:=\max\{\lambda_1^{-2(a+2)},(64D''{}^2)^{(a+2)/a}\}$, with probability at least
    $1-\delta$,
    \[
      \|m_{\rho_N^*}-u^\dagger\|_{L^2(\nu_0)}\le\Bigl[12(B_\infty+\Ymax)D'+\frac{2C_1}{\beta_0}
      +\|g_0\|\Bigr]N^{-\frac a{2(a+2)}} ;
    \]
    the rate is $N^{-1/6}$ for $a=1$ and $N^{-1/10}$ for $a=1/2$. (For $\lambda\le\lambda_1$,
    $c_1(B_\infty)=1/\lambda$ and $E_*=B_\infty+\Ymax$ in
    Theorem~\ref{thm:m3-double-prime-rate-general}, so
    $\sup|m_N-m^*|\le12(B_\infty+\Ymax)D'\lambda^{-2}N^{-1/2}$; the bias is
    Corollary~\ref{cor:rate-sinf-rates}; balance $\lambda^{-2}N^{-1/2}=\lambda^a$.) -/)]
theorem joint_schedule_improved_sinf' {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C C' : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) (hYpos : 0 < Ymax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {β₀ Binf : ℝ}
    (hsup : SupNormBound Φ Q.fst f' ν₀ {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = β₀} Binf)
    (hN : max (min 1 (√β₀ / Binf) ^ (-(2 * (a + 2))))
      ((64 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2) ^ ((a + 2) / a)) ≤
        (N : ℝ))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (2 * (a + 2)) N) β₀ ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (2 * (a + 2)) N) β₀ ν₀ ρN) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (2 * (a + 2)) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        (12 * (Binf + Ymax) * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) +
            2 * sinfConst Binf ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ (1 / β₀) / β₀ + G) *
          (N : ℝ) ^ (-(a / (2 * (a + 2))))} := by
  set p : ℝ := 2 * (a + 2) with hp_def
  set lam := scheduleLam p N with hlam_def
  set D' := 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD'_def
  set D'' := 2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD''_def
  set lam₁ := min 1 (√β₀ / Binf) with hlam₁_def
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hp : 0 < p := by rw [hp_def]; nlinarith
  haveI := hS.prob
  have hlam1 : lam ≤ 1 := scheduleLam_le_one hp hNpos
  have hYm := hS.nonneg
  have hD'0 : 0 ≤ D' := by positivity
  set u := canonicalRidgelet Φ Q.fst ν₀ f' with hu_def
  set L := lam ^ a with hL_def
  have hL0 : 0 ≤ L := by positivity
  /-- The balancing: `λ_N^{−2} N^{−1/2} = λ_N^a = N^{−a/(2(a+2))}` and `λ_N ≤ λ_N^a`. -/
  have hL : 1 / lam ^ 2 * (1 / √(N : ℝ)) = L := by
    rw [one_div_sqrt_eq_rpow]
    exact one_div_scheduleLam_pow_mul hp hNpos 2 (by rw [hp_def]; push_cast; ring)
  have hlamL : lam ≤ L := le_rpow_self_of_le_one hlam hlam1 ha1
  have hLN : L = (N : ℝ) ^ (-(a / (2 * (a + 2)))) := scheduleLam_rpow a
  /-- The bias term: `cor:rate-sinf` with `κ₀ = 1/β₀`, and the sup norm `|m*| ≤ B∞`. -/
  have hB := abs_meanAmpFun_le_of_supNormBound Φ Q.fst ν₀ f' ρs hS.kl hS.min hsup
    ⟨hlam, hlam1, rfl⟩
  have hB0 : 0 ≤ Binf := (abs_nonneg _).trans (hB (Classical.arbitrary Z))
  have hκ : lam / β₀ ≤ 1 / β₀ := div_le_div_of_nonneg_right hlam1 hβ.le
  have hbias := (rates_of_supNormBound Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min hsc hB hκ).1
  rw [min_eq_left ha1] at hbias
  set C₁ := sinfConst Binf ‖u‖ (1 / β₀) with hC₁_def
  have hC₁ : 0 ≤ C₁ := by rw [hC₁_def]; unfold sinfConst; positivity
  /-- The threshold `N ≥ N_(i)`: `λ_N ≤ λ₁` gives `c₁(B∞) = 1/λ_N`, and
  `N^{a/(a+2)} ≥ 64 D''²` gives `N ≥ N_B(δ) = 64 c₁⁴ D''²`. -/
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  have h1lam : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
  have hsβ : 0 < √β₀ := Real.sqrt_pos.mpr hβ
  have hBs : Binf / √β₀ ≤ 1 / lam := by
    rcases hB0.eq_or_lt with hB0' | hBpos
    · rw [← hB0', zero_div]; linarith
    · have hlam₁ : 0 < lam₁ := lt_min one_pos (div_pos hsβ hBpos)
      have hlamlam₁ : lam ≤ √β₀ / Binf :=
        (scheduleLam_le_of_rpow_le hp hNpos hlam₁ hN₁).trans (min_le_right _ _)
      rw [le_div_iff₀ hBpos] at hlamlam₁
      rw [div_le_div_iff₀ hsβ hlam]
      linarith
  have hc₁ : cOne' lam β₀ Binf = 1 / lam := by
    unfold cOne'
    rw [max_eq_left hBs, max_eq_right h1lam]
  have h64 : 64 * D'' ^ 2 ≤ (N : ℝ) ^ (a / (a + 2)) := by
    have := le_rpow_one_div_of_rpow_le (by positivity) (by positivity : 0 < (a + 2) / a) hN₂
    rwa [one_div_div] at this
  have hNB : 64 * cOne' lam β₀ Binf ^ 4 * D'' ^ 2 ≤ (N : ℝ) := by
    rw [hc₁]
    calc 64 * (1 / lam) ^ 4 * D'' ^ 2 = 64 * D'' ^ 2 * (1 / lam ^ 4) := by ring
      _ ≤ (N : ℝ) ^ (a / (a + 2)) * (1 / lam ^ 4) := by gcongr
      _ = (N : ℝ) := by
          refine rpow_mul_one_div_scheduleLam_pow hp hNpos 4 ?_
          rw [hp_def]
          have ha2 : a + 2 ≠ 0 := by linarith
          push_cast
          field_simp
          ring
  refine (linGoodEvent_prob' Φ Q ν₀ hlam hβ hS.labels f' ρs hS.kl hS.min hcont hYpos hB hNpos
    hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq]
  haveI := hE.prob ω
  /-- The sample term: `thm:m3-double-prime-rate-general` with `M₁ = B∞`. -/
  obtain ⟨-, -, -, -, hm, -⟩ := m3_double_prime_rate' Φ Q ν₀ hlam hβ hS.regression hS.bound
    hS.labels f' hS.ae_eq hS.norm_le ρs hS.kl hS.min ω (ρN ω) (hE.kl ω) (hE.min ω) hB m hRad
    hRad' hNB hω
  have hsamp : ∀ z, |meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) lam (ρN ω) z - meanAmpFun Φ Q.fst f' lam ρs z| ≤
        12 * (Binf + Ymax) * D' * L := by
    intro z
    rw [meanAmpFun_sample_eq_empCoeff Φ ω ν₀ hlam hβ (ρN ω) (hE.kl ω), ← popCoeff_eq_meanAmpFun]
    calc |empCoeff Φ ω lam (ρN ω) z - popCoeff Φ Q f' lam ρs z|
        ≤ 12 * cOne' lam β₀ Binf * (Binf + Ymax) * D' / (lam * √N) := hm z
      _ = 12 * (Binf + Ymax) * D' * (1 / lam ^ 2 * (1 / √(N : ℝ))) := by rw [hc₁]; ring
      _ = 12 * (Binf + Ymax) * D' * L := by rw [hL]
  have h1 := norm_sub_le_of_forall_abs_le _ _ (coeFn_meanAmpLp' _ _ _ ν₀ _)
    (coeFn_meanAmpLp' _ _ _ ν₀ _) (by positivity) hsamp
  /-- The triangle inequality `eq:joint-triangle`. -/
  calc ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
        (ρN ω) - u‖
      ≤ ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
          (ρN ω) - meanAmpLp Φ Q.fst f' lam ν₀ ρs‖ + ‖meanAmpLp Φ Q.fst f' lam ν₀ ρs - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 12 * (Binf + Ymax) * D' * L + (2 * C₁ * (lam / β₀) + L * G) := add_le_add h1 hbias
    _ ≤ 12 * (Binf + Ymax) * D' * L + (2 * C₁ * (L / β₀) + L * G) := by gcongr
    _ = (12 * (Binf + Ymax) * D' + 2 * C₁ / β₀ + G) * L := by ring
    _ = _ := by rw [hLN]

/-- **`cor:joint-schedule-improved` (ii): without (S$_\infty$), the high-temperature
schedule.** Assume the setting of `thm:m3`, (SC$_a$) with `0 < a ≤ 1` and source norm `G`, the
complexity bounds and `Ymax > 0`. Put `c_u = ½ e^{‖u†‖²/4} ‖u†‖`, `λ₂ = min{1, c_u^{−2}}`,
`λ_N = N^{−1/(2a+5)}` and `β_N = λ_N^{−a}`. For
`N ≥ N_(ii) = max{λ₂^{−(2a+5)}, (64 D''²)^{(2a+5)/(2a+1)}}`, with probability at least `1 − δ`,
`‖m_{ρ_N^*} − u†‖_{L²(ν₀)} ≤ [12 (c_u + Ymax) D' + 4C₂ + G] N^{−a/(2a+5)}`, where
`C₂ = highTempConst ‖u†‖ 1 1`. (`lem:sqrt-lambda-sup` gives `M_* ≤ c_u λ^{−1/2}` since
`κ ≤ 1`; for `λ ≤ λ₂` and `β ≥ 1`, `c₁(M_*) = 1/λ` and `E_* ≤ (c_u + Ymax) λ^{−1/2}`.) -/
@[blueprint "cor:joint-schedule-improved-ii"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3}, (SC$_a$) with $0<a\le1$ and the
    complexity bounds of Lemmas~\ref{lem:tanh-complexity} and~\ref{lem:psi-complexity}; let
    $D'=D'(\delta)$, $D''=D''(\delta)$ be as in \eqref{eq:D-prime-double-prime}. Put
    $c_u:=\frac12e^{\|u^\dagger\|^2/4}\|u^\dagger\|$, $\lambda_2:=\min\{1,c_u^{-2}\}$,
    $\lambda_N:=N^{-1/(2a+5)}$ and $\beta_N:=\lambda_N^{-a}$. Then for
    $N\ge N_{(ii)}:=\max\{\lambda_2^{-(2a+5)},(64D''{}^2)^{(2a+5)/(2a+1)}\}$, with probability at
    least $1-\delta$,
    \[
      \|m_{\rho_N^*}-u^\dagger\|_{L^2(\nu_0)}\le\Bigl[12(c_u+\Ymax)D'+4C_2
      +\|g_0\|\Bigr]N^{-\frac a{2a+5}} ,
    \]
    where $C_2$ is Definition~\ref{def:C2} with $\beta_0=\kappa_0=1$; the rate is $N^{-1/7}$
    for $a=1$. ((SC$_a$) contains (R), so Lemma~\ref{lem:sqrt-lambda-sup-mstar} with
    $\zeta_0=\frac\kappa2\|u^\dagger\|^2\le\frac12\|u^\dagger\|^2$ gives
    $M_*\le c_u\lambda^{-1/2}$; for $\lambda\le\lambda_2$ and $\beta_N\ge1$, $c_1(M_*)=1/\lambda$
    and $E_*\le(c_u+\Ymax)\lambda^{-1/2}$, so
    $\sup|m_N-m^*|\le12(c_u+\Ymax)D'\lambda^{-5/2}N^{-1/2}$; the bias is
    Corollary~\ref{cor:rate-high-temperature-rates} with $\beta_0=\kappa_0=1$; balance
    $\lambda^{-5/2}N^{-1/2}=\lambda^a$.) -/)]
theorem joint_schedule_improved_highTemp' {a G : ℝ} (hsc : SourceCondition Φ Q.fst ν₀ f' a G)
    (ha0 : 0 < a) (ha1 : a ≤ 1) {C C' : ℝ} {m : ℕ} (hC : 0 ≤ C) {N : ℕ} [NeZero N]
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) (hYpos : 0 < Ymax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : max (min 1 ((1 / 2 * Real.exp (‖canonicalRidgelet Φ Q.fst ν₀ f'‖ ^ 2 / 4) *
          ‖canonicalRidgelet Φ Q.fst ν₀ f'‖) ^ (-2 : ℝ)) ^ (-(2 * a + 5)))
      ((64 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2) ^
        ((2 * a + 5) / (2 * a + 1))) ≤ (N : ℝ))
    {ρs : Measure (ℝ × Z)}
    (hS : PopulationMinimizer Φ Q Ymax (scheduleLam (2 * a + 5) N)
      (scheduleLam (2 * a + 5) N ^ (-a)) ν₀ f f' ρs)
    {ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)}
    (hE : EmpiricalMinimizers Φ (scheduleLam (2 * a + 5) N)
      (scheduleLam (2 * a + 5) N ^ (-a)) ν₀ ρN) :
    1 - δ ≤ (sampleLaw N Q).real {ω |
      ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2)
          (scheduleLam (2 * a + 5) N) ν₀ (ρN ω) - canonicalRidgelet Φ Q.fst ν₀ f'‖ ≤
        (12 * (1 / 2 * Real.exp (‖canonicalRidgelet Φ Q.fst ν₀ f'‖ ^ 2 / 4) *
              ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ + Ymax) *
            (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) +
            4 * highTempConst ‖canonicalRidgelet Φ Q.fst ν₀ f'‖ 1 1 + G) *
          (N : ℝ) ^ (-(a / (2 * a + 5)))} := by
  set p : ℝ := 2 * a + 5 with hp_def
  set lam := scheduleLam p N with hlam_def
  set β := lam ^ (-a) with hβ_def
  set D' := 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD'_def
  set D'' := 2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD''_def
  set u := canonicalRidgelet Φ Q.fst ν₀ f' with hu_def
  set cu := 1 / 2 * Real.exp (‖u‖ ^ 2 / 4) * ‖u‖ with hcu_def
  set lam₂ := min 1 (cu ^ (-2 : ℝ)) with hlam₂_def
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlam := hS.lam_pos
  have hβ := hS.β_pos
  have hp : 0 < p := by rw [hp_def]; nlinarith
  haveI := hS.prob
  have hlam1 : lam ≤ 1 := scheduleLam_le_one hp hNpos
  have hYm := hS.nonneg
  have hD'0 : 0 ≤ D' := by positivity
  have hcu0 : 0 ≤ cu := by positivity
  have hsl : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hsl1 : √lam ≤ 1 := Real.sqrt_le_one.mpr hlam1
  set L := lam ^ a with hL_def
  have hL0 : 0 ≤ L := by positivity
  /-- The balancing: `λ_N^{−5/2} N^{−1/2} = λ_N^a = N^{−a/(2a+5)}`. -/
  have hL : 1 / (lam ^ 2 * √lam) * (1 / √(N : ℝ)) = L := by
    rw [one_div_sqrt_eq_rpow, ← rpow_five_halves_eq hlam]
    exact one_div_scheduleLam_rpow_mul hp hNpos (by rw [hp_def]; ring)
  have hLN : L = (N : ℝ) ^ (-(a / (2 * a + 5))) := scheduleLam_rpow a
  /-- The high-temperature schedule: `β_N ≥ 1`, `κ_N ≤ 1`, `1/β_N = λ_N^a`, `κ_N ≤ λ_N^a`. -/
  have hβ1 : 1 ≤ β :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by linarith)
  have hβinv : 1 / β = L := by
    rw [hβ_def, Real.rpow_neg hlam.le, one_div, inv_inv]
  have hκL : lam / β ≤ L := by
    rw [hβ_def, Real.rpow_neg hlam.le, div_eq_mul_inv, inv_inv]
    exact mul_le_of_le_one_left hL0 hlam1
  have hκ : lam / β ≤ 1 := hκL.trans (Real.rpow_le_one hlam.le hlam1 ha0.le)
  /-- The bias term: `cor:rate-high-temperature` with `β₀ = κ₀ = 1`. -/
  have hbias := (rates_highTemp Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min hsc one_pos hβ1 hκ).1
  rw [min_eq_left ha1] at hbias
  set C₂ := highTempConst ‖u‖ 1 1 with hC₂_def
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂_def]; unfold highTempConst
    exact mul_nonneg (by positivity) (le_max_of_le_right (by norm_num))
  /-- `lem:sqrt-lambda-sup`: `|m*| ≤ e^{ζ₀/2}‖u†‖/(2√λ) ≤ c_u/√λ` since `ζ₀ ≤ ‖u†‖²/2`. -/
  have hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ cu / √lam := by
    intro z
    rw [popCoeff_eq_meanAmpFun]
    refine ((abs_meanAmpFun_le_sqrt Φ Q.fst ν₀ f' hlam hβ ρs hS.kl hS.min
      hsc.representable z).2.1).trans ?_
    have hexp : Real.exp (lam / β / 2 * ‖u‖ ^ 2 / 2) ≤ Real.exp (‖u‖ ^ 2 / 4) := by
      refine Real.exp_le_exp.mpr ?_
      have : lam / β / 2 * ‖u‖ ^ 2 / 2 = lam / β * (‖u‖ ^ 2 / 4) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) hκ
    calc Real.exp (lam / β / 2 * ‖u‖ ^ 2 / 2) * ‖u‖ / (2 * √lam)
        ≤ Real.exp (‖u‖ ^ 2 / 4) * ‖u‖ / (2 * √lam) := by gcongr
      _ = cu / √lam := by rw [hcu_def]; ring
  /-- The threshold `N ≥ N_(ii)`: `λ_N ≤ λ₂` gives `c₁(c_u/√λ_N) = 1/λ_N`, and
  `N^{(2a+1)/(2a+5)} ≥ 64 D''²` gives `N ≥ N_B(δ) = 64 c₁⁴ D''²`. -/
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  have h1lam : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
  have hMs : cu / √lam / √β ≤ 1 / lam := by
    have hsβ : 1 ≤ √β := by
      have := Real.sqrt_le_sqrt hβ1
      rwa [Real.sqrt_one] at this
    refine (div_le_self (by positivity) hsβ).trans ?_
    rcases hcu0.eq_or_lt with hcu0' | hcupos
    · rw [← hcu0', zero_div]; linarith
    · have hlam₂ : 0 < lam₂ := lt_min one_pos (Real.rpow_pos_of_pos hcupos _)
      have hlamlam₂ : lam ≤ cu ^ (-2 : ℝ) :=
        (scheduleLam_le_of_rpow_le hp hNpos hlam₂ hN₁).trans (min_le_right _ _)
      rw [Real.rpow_neg hcu0, Real.rpow_two, le_inv_comm₀ hlam (by positivity)] at hlamlam₂
      /- `c_u² λ ≤ 1`, hence `c_u √λ ≤ 1` and `c_u/√λ ≤ 1/λ`. -/
      have h2 : cu ^ 2 * lam ≤ 1 := by rwa [← le_div_iff₀ hlam, one_div]
      have h3 : cu * √lam ≤ 1 := by
        have := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcu0] at this
      rw [div_le_div_iff₀ hsl hlam]
      have hll : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
      calc cu * lam = (cu * √lam) * √lam := by linear_combination (-cu) * hll
        _ ≤ 1 * √lam := by gcongr
  have hc₁ : cOne' lam β (cu / √lam) = 1 / lam := by
    unfold cOne'
    rw [max_eq_left hMs, max_eq_right h1lam]
  have hE' : cu / √lam + Ymax ≤ (cu + Ymax) / √lam := by
    have : Ymax ≤ Ymax / √lam := by
      rw [le_div_iff₀ hsl]
      exact mul_le_of_le_one_right hYm hsl1
    have e : (cu + Ymax) / √lam = cu / √lam + Ymax / √lam := by ring
    linarith
  have h64 : 64 * D'' ^ 2 ≤ (N : ℝ) ^ ((2 * a + 1) / (2 * a + 5)) := by
    have := le_rpow_one_div_of_rpow_le (by positivity)
      (by positivity : 0 < (2 * a + 5) / (2 * a + 1)) hN₂
    rwa [one_div_div] at this
  have hNB : 64 * cOne' lam β (cu / √lam) ^ 4 * D'' ^ 2 ≤ (N : ℝ) := by
    rw [hc₁]
    calc 64 * (1 / lam) ^ 4 * D'' ^ 2 = 64 * D'' ^ 2 * (1 / lam ^ 4) := by ring
      _ ≤ (N : ℝ) ^ ((2 * a + 1) / (2 * a + 5)) * (1 / lam ^ 4) := by gcongr
      _ = (N : ℝ) := by
          refine rpow_mul_one_div_scheduleLam_pow hp hNpos 4 ?_
          rw [hp_def]
          have ha5 : 2 * a + 5 ≠ 0 := by linarith
          push_cast
          field_simp
          ring
  refine (linGoodEvent_prob' Φ Q ν₀ hlam hβ hS.labels f' ρs hS.kl hS.min hcont hYpos hM hNpos
    hδ0 hδ1).trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq]
  haveI := hE.prob ω
  /-- The sample term: `thm:m3-double-prime-rate-general` with `M₁ = c_u/√λ_N`. -/
  obtain ⟨-, -, -, -, hm, -⟩ := m3_double_prime_rate' Φ Q ν₀ hlam hβ hS.regression hS.bound
    hS.labels f' hS.ae_eq hS.norm_le ρs hS.kl hS.min ω (ρN ω) (hE.kl ω) (hE.min ω) hM m hRad
    hRad' hNB hω
  have hsamp : ∀ z, |meanAmpFun (Φ.sample fun i => (ω i).1) (uniformFin N)
      (toLpFin fun i => (ω i).2) lam (ρN ω) z - meanAmpFun Φ Q.fst f' lam ρs z| ≤
        12 * (cu + Ymax) * D' * L := by
    intro z
    rw [meanAmpFun_sample_eq_empCoeff Φ ω ν₀ hlam hβ (ρN ω) (hE.kl ω), ← popCoeff_eq_meanAmpFun]
    calc |empCoeff Φ ω lam (ρN ω) z - popCoeff Φ Q f' lam ρs z|
        ≤ 12 * cOne' lam β (cu / √lam) * (cu / √lam + Ymax) * D' / (lam * √N) := hm z
      _ ≤ 12 * (1 / lam) * ((cu + Ymax) / √lam) * D' / (lam * √N) := by rw [hc₁]; gcongr
      _ = 12 * (cu + Ymax) * D' * (1 / (lam ^ 2 * √lam) * (1 / √(N : ℝ))) := by ring
      _ = 12 * (cu + Ymax) * D' * L := by rw [hL]
  have h1 := norm_sub_le_of_forall_abs_le _ _ (coeFn_meanAmpLp' _ _ _ ν₀ _)
    (coeFn_meanAmpLp' _ _ _ ν₀ _) (by positivity) hsamp
  /-- The triangle inequality `eq:joint-triangle`. -/
  calc ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
        (ρN ω) - u‖
      ≤ ‖meanAmpLp (Φ.sample fun i => (ω i).1) (uniformFin N) (toLpFin fun i => (ω i).2) lam ν₀
          (ρN ω) - meanAmpLp Φ Q.fst f' lam ν₀ ρs‖ + ‖meanAmpLp Φ Q.fst f' lam ν₀ ρs - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 12 * (cu + Ymax) * D' * L + (2 * C₂ * (1 / β + lam / β) + L * G) :=
        add_le_add h1 hbias
    _ ≤ 12 * (cu + Ymax) * D' * L + (2 * C₂ * (L + L) + L * G) := by
        gcongr
        exact hβinv.le
    _ = (12 * (cu + Ymax) * D' + 4 * C₂ + G) * L := by ring
    _ = _ := by rw [hLN]

end JointScheduleImproved

end LeanTends2Ridgelet
