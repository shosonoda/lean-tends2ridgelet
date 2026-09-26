import Mathlib
import Architect
import LeanTends2Ridgelet.HeavyTail.EnergyNoR
import LeanTends2Ridgelet.RegularizationLimit.Convergence
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# Convergence in the double limit

Section 12.6 of the paper (`subsec:ht-double-limit`): the Pythagorean identity with an
approximate representer (`lem:ht-pythagoras`), the comparison of `m*` with functions `S*h` in
`L²(ν*)` (`lem:ht-master`), the convergence theorem in the double limit for
`f ∈ ran K_∞` (`thm:ht-double-limit`) and the `H¹` version (`prop:ht-H1`), all for a general
reference measure `ν₀` and a general second kernel operator `K_∞ = K_{Φ',ν'}` on the same
`L²(P_X)`, with `δ = ‖K_{ν₀} − K_∞‖`.  Neither (R) nor the sup-norm bound (S∞) is used.

Notation: `ρ*` is the minimizer of the free energy for `(λ, β, ν₀)`, `r* = F_{ρ*} − f`,
`ν* = w ν₀` its hidden marginal with `w = e^{κ m*²/2}/q` (`hiddenDensity`), `q = Z*/Z₀`
(`hiddenPartition`), `m*` the conditional mean amplitude (`meanAmpLp`, in `L²(ν*)` or in
`L²(ν₀)`), `κ = λ/β`, `Q_λ = Q^{ν₀}_λ(f)` (`Qlam`) and, for `u ∈ L²(ν₀)`,
`E(u) = λ⁻¹‖S_{ν₀} u − f‖² + ‖u‖²_{L²(ν₀)}` (written out).  The total variation norm
`‖ν* − ν₀‖_ℳ = |ν* − ν₀|(Z) = ∫ |w − 1| dν₀` is `SignedMeasure.massNorm` (twice `tvDist`).

* `lem:ht-pythagoras`: `E(u) = λ⁻¹‖r*‖² + ‖m*‖²_{L²(ν*)} + λ⁻¹‖S_{ν₀}u − F_{ρ*}‖²
  + ‖u − m*‖²_{L²(ν₀)} + (2/κ)[KL(ν*‖ν₀) + KL(ν₀‖ν*)]` (`pythagoras_general`), from the
  strong-convexity identity `lem:minimizer`(4) at the competitor `ρ̃_u = ν₀ ⊗ 𝒩(u, β/λ)` and
  the KL chain rules; consequences: the energy bounds, Pinsker
  `‖ν* − ν₀‖_ℳ ≤ √(κ Q_λ)` and `1 ≤ q ≤ e^{κ Q_λ/2}`;
* `lem:ht-master`: `‖m* − S*h‖²_{L²(ν*)} ≤ λ⁻¹‖(K_{ν₀} + λ)h − f‖² + ‖h‖²‖ν* − ν₀‖_ℳ`
  (`master_inequality`), `‖·‖²_{L²(ν₀)} ≤ q‖·‖²_{L²(ν*)}`, and with `h = (K_{ν₀} + λ)⁻¹ f`
  the comparison with the Tikhonov solution (`master_tikhonov`);
* `thm:ht-double-limit`: for `f = K_∞ g`, `G = ‖g‖`, `H = ⟪f, g⟫`, `u†_∞ = S*g`:
  (a) `‖m* − u†_∞‖²_{L²(ν*)} ≤ G²[(δ/√λ + √λ)² + √(κ Q_λ)]`, the `L²(ν₀)` version with the
  factor `e^{κ Q_λ/2}`, and `Q_λ ≤ E(u†_∞) ≤ H + δG² + δ²G²/λ`; (b) the realization, the
  symmetric relative entropy and the coefficient measure; (c) the joint schedule
  `λ_L → 0`, `κ_L → 0`, `δ_L²/λ_L → 0` (`Filter.Tendsto` statements);
* `prop:ht-H1`, abstract form: under `∀ λ > 0, Q^∞_λ(f) ≤ Hf` (for the sign network,
  `Hf = ‖f‖²_{ℋ_∞}` for `f ∈ H¹`), the sharp resolvent bound `‖(K_∞ + λ)⁻¹ f‖² ≤ Hf/(4λ)`
  (proved without spectral theory by a sum-of-squares identity),
  `Q^{ν₀}_λ(f) ≤ Hf(1 + δ/(2λ))²`, the unconditional convergence of the realization and of the
  hidden marginal, and `‖m* − R^∞_λ f‖²_{L²(ν*)} ≤ (Hf/(4λ))[δ²/λ + √(κ Q_λ)]`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']

/-! ### The density of the hidden marginal, without (R) -/

section HiddenDensityNoR

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-- **`thm:m4-energy` (d) without (R).** `ν* = w ν₀` with `w = e^{κ m*²/2}/q`,
`KL(ν*‖ν₀) = (κ/2)‖m*‖²_{L²(ν*)} − log q` and `1 ≤ q`, where `q = Z*/Z₀ = ∫ e^{κ m*²/2} dν₀`
(the first three parts of `thm:m4-energy` (d), whose proofs do not use (R)). -/
@[blueprint "lem:ht-normalizing-no-R"
  (statement := /-- Assume (A1), (A3), (A4), (A5) and $f\in L^2(P_X)$ (no (R)). With
    $q:=Z_*/Z_0=\int e^{\kappa m^{*2}/2}\dd\nu_0$,
    \[
      \nu^*=w\,\nu_0,\quad w=q^{-1}e^{\kappa m^{*2}/2},\qquad
      \KL(\nu^*\|\nu_0)=\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}-\log q,\qquad 1\le q
    \]
    \eqref{eq:normalizing-constants}. (Theorem~\ref{thm:m1-hidden-marginal}, the logarithm of
    the density integrated against $\nu^*$, and $e^{\kappa m^{*2}/2}\ge1$.) -/)]
theorem normalizing_of_isMinimizer_noR :
    hiddenMarginal ρ = ν₀.withDensity (fun z => ENNReal.ofReal (hiddenDensity Φ P f ν₀ lam β ρ z)) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal =
        lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 -
          Real.log (hiddenPartition Φ P f ν₀ lam β ρ) ∧
      1 ≤ hiddenPartition Φ P f ν₀ lam β ρ := by
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |s z| ≤ ‖f‖ := (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2.1
  set W : Z → ℝ := fun z => -(s z ^ 2) / (2 * lam * β) with hW
  have hexp : Integrable (fun z => Real.exp (-W z / 1)) ν₀ :=
    integrable_exp_hiddenGibbs ν₀ hlam hβ hs hC
  /-- The exponent identity `κ m*²/2 = s*²/(2λβ) = −W`. -/
  have hpt : ∀ z, Real.exp (lam / β / 2 * (-s z / lam) ^ 2) = Real.exp (-W z / 1) := by
    intro z
    congr 1
    simp only [hW]
    field_simp
  have hZ : hiddenPartition Φ P f ν₀ lam β ρ = ∫ z, Real.exp (-W z / 1) ∂ν₀ := by
    unfold hiddenPartition
    exact integral_congr_ae (ae_of_all _ fun z => hpt z)
  have hν := hiddenMarginal_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hac := (hiddenMarginal_equiv_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hkl := (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  /-- Step 1: the density. -/
  have h1 : hiddenMarginal ρ = ν₀.withDensity (fun z => ENNReal.ofReal
      (hiddenDensity Φ P f ν₀ lam β ρ z)) := by
    rw [hν, gibbs_eq_withDensity hexp, ← hZ]
    congr 1
    funext z
    unfold hiddenDensity meanAmpFun
    rw [hpt z]
  /-- Step 2: the relative entropy, by the Gibbs variational identity with `β = 1`. -/
  have hWint : Integrable W (hiddenMarginal ρ) :=
    Integrable.of_bound (by fun_prop) (‖f‖ ^ 2 / (2 * lam * β)) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, hW]
      simp only
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * lam * β), abs_sq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2)
  have h2 := toReal_klDiv_gibbs_of_isProbabilityMeasure (μ := ν₀) (ρ := hiddenMarginal ρ)
    (β := 1) (W := W) hac hWint hexp hkl
  rw [← hν, klDiv_self, ENNReal.toReal_zero, ← hZ] at h2
  have hmsq : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 =
      ∫ z, (s z / lam) ^ 2 ∂hiddenMarginal ρ :=
    norm_sq_meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ
  have hWκ : ∫ z, W z ∂hiddenMarginal ρ =
      -(lam / β / 2 * ∫ z, (s z / lam) ^ 2 ∂hiddenMarginal ρ) := by
    rw [← integral_const_mul, ← integral_neg]
    congr 1
    funext z
    simp only [hW]
    field_simp
  have hKL : (klDiv (hiddenMarginal ρ) ν₀).toReal =
      lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 -
        Real.log (hiddenPartition Φ P f ν₀ lam β ρ) := by
    rw [hmsq]
    linarith
  /-- Step 3: `1 ≤ q`. -/
  have hZ1 : 1 ≤ hiddenPartition Φ P f ν₀ lam β ρ := by
    rw [hZ]
    calc (1 : ℝ) = ∫ _z, (1 : ℝ) ∂ν₀ := by simp
      _ ≤ ∫ z, Real.exp (-W z / 1) ∂ν₀ := by
          refine integral_mono (integrable_const _) hexp fun z => ?_
          rw [← hpt z]
          exact Real.one_le_exp (by positivity)
  exact ⟨h1, hKL, hZ1⟩

/-- `1 ≤ q ≤ exp((κ/2)‖m*‖²_{L²(ν*)}) ≤ exp((κ/2) Q^{ν₀}_λ(f))` (the last two bounds of
\eqref{eq:ht-pythagoras-consequences}), without (R). -/
@[blueprint "lem:ht-partition-bounds"
  (statement := /-- Without (R), $1\le q\le\exp\bigl(\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}\bigr)
    \le\exp\bigl(\frac\kappa2Q^{\nu_0}_\lambda(f)\bigr)$: $\log q=\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}
    -\KL(\nu^*\|\nu_0)\le\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}$
    (Lemma~\ref{lem:ht-normalizing-no-R}) and $\|m^*\|^2_{L^2(\nu^*)}\le Q^{\nu_0}_\lambda(f)$
    (Proposition~\ref{prop:energy-no-R-c}). -/)]
theorem hiddenPartition_bounds_noR :
    1 ≤ hiddenPartition Φ P f ν₀ lam β ρ ∧
      hiddenPartition Φ P f ν₀ lam β ρ ≤
        Real.exp (lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2) ∧
      hiddenPartition Φ P f ν₀ lam β ρ ≤ Real.exp (lam / β / 2 * Qlam Φ P ν₀ lam f) := by
  obtain ⟨-, hKL, hZ1⟩ := normalizing_of_isMinimizer_noR Φ P f ν₀ hlam hβ ρ hρ hmin
  have hZpos : 0 < hiddenPartition Φ P f ν₀ lam β ρ := by linarith
  have hK0 : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal := ENNReal.toReal_nonneg
  have hlog : Real.log (hiddenPartition Φ P f ν₀ lam β ρ) ≤
      lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by linarith
  have h2 : hiddenPartition Φ P f ν₀ lam β ρ ≤
      Real.exp (lam / β / 2 * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2) := by
    rw [← Real.exp_log hZpos]
    exact Real.exp_le_exp.mpr hlog
  refine ⟨hZ1, h2, h2.trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (energy_consequences_no_R Φ P f ν₀ hlam hβ ρ hmin hρ).2.2.2.1 (by positivity)

/-- Pointwise bounds on the density `w = dν*/dν₀`, without (R): `0 < w`, `1/q ≤ w` and
`w ≤ exp((κ/2)(‖f‖/λ)²)`. -/
theorem hiddenDensity_bounds_noR (z : Z) :
    0 < hiddenDensity Φ P f ν₀ lam β ρ z ∧
      1 / hiddenPartition Φ P f ν₀ lam β ρ ≤ hiddenDensity Φ P f ν₀ lam β ρ z ∧
      hiddenDensity Φ P f ν₀ lam β ρ z ≤ Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) := by
  have hZ1 := (hiddenPartition_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin).1
  obtain ⟨h1, h2, h3⟩ := hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ hZ1 z
  refine ⟨h3, h1, h2.trans (Real.exp_le_exp.mpr ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin z) 2

/-- **Integration against the hidden marginal through its density**, without (R):
`∫ g dν* = ∫ w g dν₀` for every `g`. -/
theorem integral_hiddenMarginal_eq_noR (g : Z → ℝ) :
    ∫ z, g z ∂hiddenMarginal ρ = ∫ z, hiddenDensity Φ P f ν₀ lam β ρ z * g z ∂ν₀ := by
  rw [(normalizing_of_isMinimizer_noR Φ P f ν₀ hlam hβ ρ hρ hmin).1,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_hiddenDensity Φ P f ν₀ ρ).ennreal_ofReal
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hiddenDensity_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin z).1.le,
    smul_eq_mul]

/-- A bounded measurable function times the density `w` is `ν₀`-integrable, without (R). -/
theorem integrable_hiddenDensity_mul_noR {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z => hiddenDensity Φ P f ν₀ lam β ρ z * g z) ν₀ := by
  refine integrable_of_abs_le (μ := ν₀) ((measurable_hiddenDensity Φ P f ν₀ ρ).mul hg)
    (C := Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) * C) fun z => ?_
  obtain ⟨h0, -, h2⟩ := hiddenDensity_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin z
  rw [abs_mul, abs_of_pos h0]
  exact mul_le_mul h2 (hC z) (abs_nonneg _) (Real.exp_pos _).le

/-- `w − 1` is `ν₀`-integrable, without (R). -/
theorem integrable_hiddenDensity_sub_one_noR :
    Integrable (fun z => hiddenDensity Φ P f ν₀ lam β ρ z - 1) ν₀ := by
  have h : Integrable (fun z => hiddenDensity Φ P f ν₀ lam β ρ z) ν₀ := by
    have h := integrable_hiddenDensity_mul_noR Φ P f ν₀ hlam hβ ρ hρ hmin
      (g := fun _ => (1 : ℝ)) measurable_const (C := 1) fun z => by simp
    simpa using h
  exact h.sub (integrable_const (1 : ℝ))

/-- **The total variation of `ν* − ν₀` and Pinsker's inequality**, without (R):
`‖ν* − ν₀‖_ℳ = ∫ |w − 1| dν₀ ≤ √(2 KL(ν*‖ν₀))`. -/
@[blueprint "lem:ht-tv-pinsker"
  (statement := /-- Without (R), $\|\nu^*-\nu_0\|_\calM=\|w-1\|_{L^1(\nu_0)}
    \le\sqrt{2\KL(\nu^*\|\nu_0)}$ (Pinsker's inequality, Lemma~\ref{lem:pinsker}, in the
    convention $\|\mu\|_\calM=|\mu|(Z)=2\|\mu\|_\TV$). -/)]
theorem massNorm_hiddenMarginal_sub_eq_and_le :
    ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm =
        ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ ∧
      ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm ≤
        √(2 * (klDiv (hiddenMarginal ρ) ν₀).toReal) := by
  obtain ⟨hν, -, -⟩ := normalizing_of_isMinimizer_noR Φ P f ν₀ hlam hβ ρ hρ hmin
  have hw0 : ∀ z, 0 ≤ hiddenDensity Φ P f ν₀ lam β ρ z := fun z =>
    (hiddenDensity_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin z).1.le
  refine ⟨(toSignedMeasure_sub_eq_withDensityᵥ (measurable_hiddenDensity Φ P f ν₀ ρ) hw0 hν).2,
    ?_⟩
  have hkl := (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hpin := tvDist_le_sqrt_klDiv hkl
  have htv := tvDist_eq_totalVariation_div_two (μ := hiddenMarginal ρ) (ν := ν₀)
    (by simp)
  have ht0 : 0 ≤ tvDist (hiddenMarginal ρ) ν₀ := tvDist_nonneg
  have hK0 : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal := ENNReal.toReal_nonneg
  have hpin' := (Real.le_sqrt ht0 (by positivity)).mp hpin
  have hmass : ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm =
      2 * tvDist (hiddenMarginal ρ) ν₀ := by
    rw [htv, SignedMeasure.massNorm]; ring
  rw [hmass, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

end HiddenDensityNoR

/-! ### `lem:ht-pythagoras`: the Pythagorean identity with an approximate representer -/

section Pythagoras

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-- **`lem:ht-pythagoras`, \eqref{eq:ht-pythagoras}.** For every `u ∈ L²(ν₀)`,
`E(u) = λ⁻¹‖r*‖² + ‖m*‖²_{L²(ν*)} + λ⁻¹‖S_{ν₀}u − F_{ρ*}‖² + ‖u − m*‖²_{L²(ν₀)}
+ (2/κ)[KL(ν*‖ν₀) + KL(ν₀‖ν*)]`, with `E(u) = λ⁻¹‖S_{ν₀}u − f‖² + ‖u‖²_{L²(ν₀)}`. -/
@[blueprint "lem:ht-pythagoras"
  (statement := /-- Assume (A1), (A3), (A4), (A5) and $f\in L^2(P_X)$; let $\rho^*$ be the
    minimizer of $\calF$ for $(\lambda,\beta,\nu_0)$, $r^*=F_{\rho^*}-f$, $\nu^*$ its hidden
    marginal, $m^*$ its conditional mean amplitude and $\kappa=\lambda/\beta$. For
    $u\in L^2(\nu_0)$ put $E(u):=\frac1\lambda\|S_{\nu_0}u-f\|^2_{L^2(P_X)}+\|u\|^2_{L^2(\nu_0)}$
    \eqref{eq:ht-energy-competitor}. Then for every $u\in L^2(\nu_0)$,
    \[
      E(u)=\frac1\lambda\|r^*\|^2+\|m^*\|^2_{L^2(\nu^*)}+\frac1\lambda\|S_{\nu_0}u-F_{\rho^*}\|^2
      +\|u-m^*\|^2_{L^2(\nu_0)}+\frac2\kappa\bigl[\KL(\nu^*\|\nu_0)+\KL(\nu_0\|\nu^*)\bigr],
    \]
    all terms on the right-hand side being nonnegative. If $S_{\nu_0}u=f$ this is
    \eqref{eq:pythagoras}. (The strong-convexity identity \eqref{eq:strong-convexity} of
    Lemma~\ref{lem:minimizer-strong-convexity} at the competitor
    $\tilde\rho_u=\nu_0\otimes\calN(u,\beta/\lambda)$, Lemma~\ref{lem:ht-competitor-general},
    with the chain rules $\KL(\rho^*\|\mu_U)=\KL(\nu^*\|\nu_0)+\frac\kappa2\|m^*\|^2_{L^2(\nu^*)}$
    and $\KL(\tilde\rho_u\|\rho^*)=\KL(\nu_0\|\nu^*)+\frac\kappa2\|u-m^*\|^2_{L^2(\nu_0)}$,
    Lemma~\ref{lem:kl-gaussian-conditional-pair}; multiply by $2/\lambda$.) -/)]
theorem pythagoras_general (u : Lp ℝ 2 ν₀) :
    lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2 =
      lam⁻¹ * ‖residualLp Φ P f ρ‖ ^ 2 + ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
        lam⁻¹ * ‖synthesis Φ P ν₀ u - realizationLp Φ P ρ‖ ^ 2 +
        ‖u - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 +
        2 / (lam / β) * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
          (klDiv ν₀ (hiddenMarginal ρ)).toReal) := by
  have hu : Measurable (u : Z → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hm : Measurable fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
    (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable).neg.div_const lam
  set ρ' := gaussianConditional lam β ν₀ (u : Z → ℝ) with hρ'
  haveI : IsProbabilityMeasure ρ' := isProbabilityMeasure_gaussianConditional ν₀ hu
  obtain ⟨hkl, hF, -, -, hFE⟩ := competitor_freeEnergy_general Φ P f ν₀ hlam hβ u
  /-- Step 1: the strong-convexity identity at the competitor `ρ̃_u`. -/
  obtain ⟨-, hid, -⟩ := freeEnergy_sub_eq Φ P f ν₀ hlam hβ ρ hρ hmin ρ' hkl
  rw [hFE, hF] at hid
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  /-- Step 2: `KL(ρ*‖μ_U)` by the chain rule and `KL(ρ̃_u‖ρ*)` by the pair formula. -/
  have hchain := klDiv_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hpair := klDiv_gaussianConditional_pair hlam hβ hu hm (Lp.memLp u)
    (memLp_neg_analysis_div Φ P ν₀ _)
    (hiddenMarginal_equiv_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2
    (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2
  rw [← eq_gaussianConditional_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] at hpair
  rw [← norm_sq_sub_meanAmpLp] at hpair
  unfold freeEnergy at hid
  rw [hchain, hpair.2, hL] at hid
  /-- Step 3: rearrange and multiply by `2/λ`. -/
  set A := ‖synthesis Φ P ν₀ u - f‖ ^ 2
  set B := ‖u‖ ^ 2
  set R := ‖residualLp Φ P f ρ‖ ^ 2
  set M := ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2
  set D := ‖synthesis Φ P ν₀ u - realizationLp Φ P ρ‖ ^ 2
  set N := ‖u - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2
  set K1 := (klDiv (hiddenMarginal ρ) ν₀).toReal
  set K2 := (klDiv ν₀ (hiddenMarginal ρ)).toReal
  have e1 : β * (lam / β / 2) = lam / 2 := by field_simp
  have hid' : 1 / 2 * A + lam / 2 * B =
      1 / 2 * R + lam / 2 * M + 1 / 2 * D + lam / 2 * N + β * K1 + β * K2 := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, e1] at hid
    linarith
  have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  have e2 : lam * (2 / (lam / β)) = 2 * β := by field_simp
  have h2 : lam * (lam⁻¹ * A + B) =
      lam * (lam⁻¹ * R + M + lam⁻¹ * D + N + 2 / (lam / β) * (K1 + K2)) := by
    linear_combination 2 * hid' + (A - R - D) * hinv - (K1 + K2) * e2
  exact mul_left_cancel₀ hlam.ne' h2

/-- **`lem:ht-pythagoras`, the energy consequences of \eqref{eq:ht-pythagoras-consequences}.**
For every `u ∈ L²(ν₀)`: `‖m*‖²_{L²(ν*)} + λ⁻¹‖r*‖² ≤ E(u)`,
`KL(ν*‖ν₀) + KL(ν₀‖ν*) ≤ (κ/2) E(u)` and `‖u − m*‖²_{L²(ν₀)} ≤ E(u) − ‖m*‖²_{L²(ν*)}`. -/
@[blueprint "lem:ht-pythagoras-consequences"
  (statement := /-- For every $u\in L^2(\nu_0)$,
    \[
      \|m^*\|^2_{L^2(\nu^*)}+\frac1\lambda\|r^*\|^2\le E(u),\qquad
      \KL(\nu^*\|\nu_0)+\KL(\nu_0\|\nu^*)\le\frac\kappa2E(u),\qquad
      \|u-m^*\|^2_{L^2(\nu_0)}\le E(u)-\|m^*\|^2_{L^2(\nu^*)}
    \]
    (drop nonnegative terms in \eqref{eq:ht-pythagoras}). -/)]
theorem pythagoras_consequences_general (u : Lp ℝ 2 ν₀) :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 + lam⁻¹ * ‖residualLp Φ P f ρ‖ ^ 2 ≤
        lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2 ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal ≤
        lam / β / 2 * (lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2) ∧
      ‖u - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 ≤
        lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2 -
          ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by
  have h := pythagoras_general Φ P f ν₀ hlam hβ ρ hρ hmin u
  have hR : 0 ≤ lam⁻¹ * ‖residualLp Φ P f ρ‖ ^ 2 := by positivity
  have hD : 0 ≤ lam⁻¹ * ‖synthesis Φ P ν₀ u - realizationLp Φ P ρ‖ ^ 2 := by positivity
  have hN : 0 ≤ ‖u - meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 := sq_nonneg _
  have hM : 0 ≤ ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := sq_nonneg _
  have hK : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hκ : 0 < 2 / (lam / β) := by positivity
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  have h1 : 2 / (lam / β) * ((klDiv (hiddenMarginal ρ) ν₀).toReal +
      (klDiv ν₀ (hiddenMarginal ρ)).toReal) ≤
      lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2 := by linarith
  have e : lam / β / 2 * (lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2) =
      (lam⁻¹ * ‖synthesis Φ P ν₀ u - f‖ ^ 2 + ‖u‖ ^ 2) / (2 / (lam / β)) := by
    field_simp
  rw [e, le_div_iff₀ hκ, mul_comm]
  exact h1

/-- **`lem:ht-pythagoras`, the total variation and normalizing-constant bounds of
\eqref{eq:ht-pythagoras-consequences}.** `‖ν* − ν₀‖_ℳ ≤ √(κ Q^{ν₀}_λ(f))` and
`1 ≤ q ≤ e^{κ Q^{ν₀}_λ(f)/2}`. -/
@[blueprint "lem:ht-pythagoras-tv"
  (statement := /-- $\|\nu^*-\nu_0\|_\calM\le\sqrt{\kappa\,Q^{\nu_0}_\lambda(f)}$ and
    $1\le q\le e^{\kappa Q^{\nu_0}_\lambda(f)/2}$: Pinsker's inequality
    $\|\nu^*-\nu_0\|_\calM\le\sqrt{2\KL(\nu^*\|\nu_0)}$ (Lemma~\ref{lem:ht-tv-pinsker}) with
    $\KL(\nu^*\|\nu_0)\le\frac\kappa2Q^{\nu_0}_\lambda(f)$
    (Proposition~\ref{prop:energy-no-R-c}), and Lemma~\ref{lem:ht-partition-bounds}. -/)]
theorem massNorm_hiddenMarginal_sub_le_sqrt_Qlam :
    ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm ≤
        √(lam / β * Qlam Φ P ν₀ lam f) ∧
      1 ≤ hiddenPartition Φ P f ν₀ lam β ρ ∧
      hiddenPartition Φ P f ν₀ lam β ρ ≤ Real.exp (lam / β / 2 * Qlam Φ P ν₀ lam f) := by
  obtain ⟨hZ1, -, hZ2⟩ := hiddenPartition_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin
  refine ⟨?_, hZ1, hZ2⟩
  refine (massNorm_hiddenMarginal_sub_eq_and_le Φ P f ν₀ hlam hβ ρ hρ hmin).2.trans
    (Real.sqrt_le_sqrt ?_)
  have := (energy_consequences_no_R Φ P f ν₀ hlam hβ ρ hmin hρ).2.2.1
  linarith

end Pythagoras

/-! ### `lem:ht-master`: comparison with `S*h` in `L²(ν*)` -/

section Master

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-- `F_{ρ*} = S_{ν*} m*` in `L²(P)` (`thm:m1` (c), with `m*` as the element `meanAmpLp` of
`L²(ν*)`). -/
theorem realizationLp_eq_synthesis_meanAmpLp :
    realizationLp Φ P ρ =
      synthesis Φ P (hiddenMarginal ρ) (meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ) := by
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  refine Lp.ext ?_
  filter_upwards [coeFn_realizationLp Φ P ρ hfst,
    coeFn_synthesis Φ P (hiddenMarginal ρ) (meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ)]
    with x h1 h2
  rw [h1, h2, synthesisFun_congr_ae Φ (coeFn_meanAmpLp' Φ P f (lam := lam) (hiddenMarginal ρ) ρ),
    realization_eq_synthesisFun_meanAmpFun Φ P f ν₀ hlam hβ ρ hρ hmin]

/-- **The adjointness step of `lem:ht-master`.**
`⟪m*, S*h⟫_{L²(ν*)} = ⟪F_{ρ*}, h⟫ = ⟪f, h⟫ + ⟪r*, h⟫`. -/
@[blueprint "lem:ht-master-adjoint"
  (statement := /-- For $h\in L^2(P_X)$, $S^*h=S^*_{\nu^*}h$ in $L^2(\nu^*)$ and
    $S_{\nu^*}m^*=F_{\rho^*}$ (Theorem~\ref{thm:m1-krr}), so
    $\langle m^*,S^*h\rangle_{L^2(\nu^*)}=\langle F_{\rho^*},h\rangle
    =\langle f,h\rangle+\langle r^*,h\rangle$. -/)]
theorem inner_meanAmpLp_synthesisAdjoint (h : Lp ℝ 2 P) :
    ⟪meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ, synthesisAdjoint Φ P (hiddenMarginal ρ) h⟫ =
      ⟪f, h⟫ + ⟪residualLp Φ P f ρ, h⟫ := by
  rw [synthesisAdjoint, ContinuousLinearMap.adjoint_inner_right,
    ← realizationLp_eq_synthesis_meanAmpLp Φ P f ν₀ hlam hβ ρ hρ hmin, ← inner_add_left]
  congr 1
  unfold residualLp
  abel

/-- **The weighted-norm step of `lem:ht-master`.**
`‖S*h‖²_{L²(ν*)} = ∫ (S*h)² w dν₀ ≤ ⟪K_{ν₀} h, h⟫ + ‖h‖² ∫ |w − 1| dν₀`. -/
@[blueprint "lem:ht-master-weighted-norm"
  (statement := /-- For $h\in L^2(P_X)$, with $u=S^*h$, $|u|\le\|h\|$
    (Lemma~\ref{lem:operators-adjoint}) and
    $\|u\|^2_{L^2(\nu^*)}=\int u^2w\dd\nu_0\le\|u\|^2_{L^2(\nu_0)}+\|h\|^2\|w-1\|_{L^1(\nu_0)}$,
    where $\|u\|^2_{L^2(\nu_0)}=\langle K_{\nu_0}h,h\rangle$. -/)]
theorem norm_sq_synthesisAdjoint_hiddenMarginal_le (h : Lp ℝ 2 P) :
    ‖synthesisAdjoint Φ P (hiddenMarginal ρ) h‖ ^ 2 ≤
      ⟪kernelOp Φ P ν₀ h, h⟫ + ‖h‖ ^ 2 * ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ := by
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  set g : Z → ℝ := fun z => analysis Φ P h z ^ 2 with hg_def
  have hgm : Measurable g :=
    (measurable_analysis Φ P (Lp.memLp h).aestronglyMeasurable).pow_const 2
  have hgC : ∀ z, |g z| ≤ ‖h‖ ^ 2 := fun z => by
    simp only [hg_def, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_analysis_le Φ P h z) 2
  have hnorm : ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
      ‖synthesisAdjoint Φ P ν h‖ ^ 2 = ∫ z, g z ∂ν := by
    intro ν _
    rw [norm_sq_eq_integral_sq]
    exact integral_congr_ae ((coeFn_synthesisAdjoint Φ P ν h).mono fun z hz => by
      simp only [hz, hg_def])
  rw [hnorm, inner_kernelOp_eq_norm_sq, hnorm,
    integral_hiddenMarginal_eq_noR Φ P f ν₀ hlam hβ ρ hρ hmin]
  have hg1 : Integrable g ν₀ := integrable_of_abs_le hgm hgC
  have hwg : Integrable (fun z => w z * g z) ν₀ :=
    integrable_hiddenDensity_mul_noR Φ P f ν₀ hlam hβ ρ hρ hmin hgm hgC
  have hw1 := integrable_hiddenDensity_sub_one_noR Φ P f ν₀ hlam hβ ρ hρ hmin
  have hprod : Integrable (fun z => g z * (w z - 1)) ν₀ :=
    (hwg.sub hg1).congr (ae_of_all _ fun z => by
      change w z * g z - g z = g z * (w z - 1)
      ring)
  have hsplit : ∫ z, w z * g z ∂ν₀ = ∫ z, g z ∂ν₀ + ∫ z, g z * (w z - 1) ∂ν₀ := by
    rw [← integral_add hg1 hprod]
    congr 1
    funext z
    ring
  rw [hsplit]
  have hb := abs_integral_mul_le_of_abs_le hw1 hgC
  linarith [le_abs_self (∫ z, g z * (w z - 1) ∂ν₀)]

/-- **The energy step of `lem:ht-master`.** With `u = S*h ∈ L²(ν₀)`, `S_{ν₀} u = K_{ν₀} h` and
`‖u‖²_{L²(ν₀)} = ⟪K_{ν₀} h, h⟫`, so
`‖m*‖²_{L²(ν*)} ≤ λ⁻¹‖K_{ν₀} h − f‖² + ⟪K_{ν₀} h, h⟫ − λ⁻¹‖r*‖²`. -/
theorem norm_sq_meanAmpLp_le_of_adjoint (h : Lp ℝ 2 P) :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤
      lam⁻¹ * ‖kernelOp Φ P ν₀ h - f‖ ^ 2 + ⟪kernelOp Φ P ν₀ h, h⟫ -
        lam⁻¹ * ‖residualLp Φ P f ρ‖ ^ 2 := by
  have h1 := (pythagoras_consequences_general Φ P f ν₀ hlam hβ ρ hρ hmin
    (synthesisAdjoint Φ P ν₀ h)).1
  have e1 : synthesis Φ P ν₀ (synthesisAdjoint Φ P ν₀ h) = kernelOp Φ P ν₀ h := rfl
  rw [e1, ← inner_kernelOp_eq_norm_sq] at h1
  linarith

/-- **`lem:ht-master`, \eqref{eq:ht-master}.** For every `h ∈ L²(P_X)`,
`‖m* − S*h‖²_{L²(ν*)} ≤ λ⁻¹‖(K_{ν₀} + λ)h − f‖² + ‖h‖²‖ν* − ν₀‖_ℳ`, with
`‖ν* − ν₀‖_ℳ = |ν* − ν₀|(Z) = ∫ |w − 1| dν₀`. -/
@[blueprint "lem:ht-master"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:ht-pythagoras}, for every
    $h\in L^2(P_X)$,
    \[
      \|m^*-S^*h\|^2_{L^2(\nu^*)}\le\frac1\lambda\bigl\|(K_{\nu_0}+\lambda)h-f\bigr\|^2_{L^2(P_X)}
      +\|h\|^2_{L^2(P_X)}\,\|\nu^*-\nu_0\|_\calM ,
    \]
    where $\|\nu^*-\nu_0\|_\calM=|\nu^*-\nu_0|(Z)=\|w-1\|_{L^1(\nu_0)}$. (Expand
    $\|m^*-u\|^2_{L^2(\nu^*)}$ for $u=S^*h$; Lemma~\ref{lem:ht-master-adjoint} for the cross
    term, Lemma~\ref{lem:ht-master-weighted-norm} for $\|u\|^2_{L^2(\nu^*)}$ and
    Lemma~\ref{lem:ht-pythagoras-consequences} with this $u$ for $\|m^*\|^2_{L^2(\nu^*)}$; then
    $-\frac1\lambda\|r^*\|^2-2\langle r^*,h\rangle=-\frac1\lambda\|r^*+\lambda h\|^2
    +\lambda\|h\|^2\le\lambda\|h\|^2$ and
    $\frac1\lambda\|K_{\nu_0}h-f\|^2+2\langle K_{\nu_0}h-f,h\rangle+\lambda\|h\|^2
    =\frac1\lambda\|(K_{\nu_0}+\lambda)h-f\|^2$.) -/)]
theorem master_inequality (h : Lp ℝ 2 P) :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) h‖ ^ 2 ≤
      lam⁻¹ * ‖kernelOp Φ P ν₀ h + lam • h - f‖ ^ 2 +
        ‖h‖ ^ 2 * ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm := by
  rw [(massNorm_hiddenMarginal_sub_eq_and_le Φ P f ν₀ hlam hβ ρ hρ hmin).1]
  set m := meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ
  set u := synthesisAdjoint Φ P (hiddenMarginal ρ) h
  set r := residualLp Φ P f ρ
  set K := kernelOp Φ P ν₀ h
  set TV := ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀
  have hne : lam ≠ 0 := hlam.ne'
  /-- Step 1: expand `‖m* − u‖²` and collect the three estimates. -/
  have hexp : ‖m - u‖ ^ 2 = ‖m‖ ^ 2 - 2 * ⟪m, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real m u
  have hinner := inner_meanAmpLp_synthesisAdjoint Φ P f ν₀ hlam hβ ρ hρ hmin h
  have hU := norm_sq_synthesisAdjoint_hiddenMarginal_le Φ P f ν₀ hlam hβ ρ hρ hmin h
  have hM := norm_sq_meanAmpLp_le_of_adjoint Φ P f ν₀ hlam hβ ρ hρ hmin h
  /-- Step 2: the two completions of the square. -/
  have e1 : ‖K + lam • h - f‖ ^ 2 =
      ‖K - f‖ ^ 2 + 2 * lam * (⟪K, h⟫ - ⟪f, h⟫) + lam ^ 2 * ‖h‖ ^ 2 := by
    have : K + lam • h - f = (K - f) + lam • h := by abel
    rw [this, norm_add_sq_real, real_inner_smul_right, inner_sub_left, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have e3 : ‖r + lam • h‖ ^ 2 = ‖r‖ ^ 2 + 2 * lam * ⟪r, h⟫ + lam ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have key : 0 ≤ lam⁻¹ * (‖r‖ ^ 2 + 2 * lam * ⟪r, h⟫ + lam ^ 2 * ‖h‖ ^ 2) := by
    rw [← e3]; positivity
  have e4 : lam⁻¹ * (‖r‖ ^ 2 + 2 * lam * ⟪r, h⟫ + lam ^ 2 * ‖h‖ ^ 2) =
      lam⁻¹ * ‖r‖ ^ 2 + 2 * ⟪r, h⟫ + lam * ‖h‖ ^ 2 := by
    field_simp
  have e5 : lam⁻¹ * (‖K - f‖ ^ 2 + 2 * lam * (⟪K, h⟫ - ⟪f, h⟫) + lam ^ 2 * ‖h‖ ^ 2) =
      lam⁻¹ * ‖K - f‖ ^ 2 + 2 * (⟪K, h⟫ - ⟪f, h⟫) + lam * ‖h‖ ^ 2 := by
    field_simp
  rw [hexp, e1, e5, hinner]
  linarith [e4, key, hM, hU]

/-- **`lem:ht-master`, the `L²(ν₀)` bound.**
`‖m* − S*h‖²_{L²(ν₀)} ≤ q ‖m* − S*h‖²_{L²(ν*)}`, since `dν₀ = w⁻¹ dν*` and `w⁻¹ ≤ q`. -/
@[blueprint "lem:ht-master-ref"
  (statement := /-- $\|m^*-S^*h\|^2_{L^2(\nu_0)}\le q\,\|m^*-S^*h\|^2_{L^2(\nu^*)}$, since
    $\dd\nu_0=w^{-1}\dd\nu^*$ with $w^{-1}=qe^{-\kappa m^{*2}/2}\le q$. -/)]
theorem norm_sq_sub_ref_le_partition_mul (h : Lp ℝ 2 P) :
    ‖meanAmpLp Φ P f lam ν₀ ρ - synthesisAdjoint Φ P ν₀ h‖ ^ 2 ≤
      hiddenPartition Φ P f ν₀ lam β ρ *
        ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
          synthesisAdjoint Φ P (hiddenMarginal ρ) h‖ ^ 2 := by
  set g : Z → ℝ := fun z => (meanAmpFun Φ P f lam ρ z - analysis Φ P h z) ^ 2 with hg_def
  have hgm : Measurable g := ((measurable_meanAmpFun Φ P f ρ).sub
    (measurable_analysis Φ P (Lp.memLp h).aestronglyMeasurable)).pow_const 2
  have hgC : ∀ z, |g z| ≤ (‖f‖ / lam + ‖h‖) ^ 2 := fun z => by
    simp only [hg_def, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) 2
    · exact abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin z
    · exact abs_analysis_le Φ P h z
  have hg0 : ∀ z, 0 ≤ g z := fun z => sq_nonneg _
  have hnorm : ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
      ‖meanAmpLp Φ P f lam ν ρ - synthesisAdjoint Φ P ν h‖ ^ 2 = ∫ z, g z ∂ν := by
    intro ν _
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (meanAmpLp Φ P f lam ν ρ) (synthesisAdjoint Φ P ν h),
      coeFn_meanAmpLp' Φ P f (lam := lam) ν ρ, coeFn_synthesisAdjoint Φ P ν h] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [hnorm, hnorm, integral_hiddenMarginal_eq_noR Φ P f ν₀ hlam hβ ρ hρ hmin,
    ← integral_const_mul]
  have hZ1 := (hiddenPartition_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hqpos : 0 < hiddenPartition Φ P f ν₀ lam β ρ := by linarith
  refine integral_mono (integrable_of_abs_le hgm hgC)
    ((integrable_hiddenDensity_mul_noR Φ P f ν₀ hlam hβ ρ hρ hmin hgm hgC).const_mul _)
    fun z => ?_
  obtain ⟨-, h1, -⟩ := hiddenDensity_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin z
  rw [div_le_iff₀ hqpos] at h1
  nlinarith [mul_le_mul_of_nonneg_right h1 (hg0 z)]

/-- **`lem:ht-master`, \eqref{eq:ht-master-tikhonov}: comparison with the Tikhonov solution.**
For `h = g_λ = (K_{ν₀} + λ)⁻¹ f` (so that `S*g_λ = R_{λ,ν₀} f`),
`‖m* − R_{λ,ν₀} f‖²_{L²(ν*)} ≤ ‖g_λ‖² √(κ Q_λ) ≤ λ⁻¹ Q_λ √(κ Q_λ) = (√κ/λ) Q_λ^{3/2}`, using
`‖g_λ‖² ≤ λ⁻¹ Q_λ`. -/
@[blueprint "lem:ht-master-tikhonov"
  (statement := /-- For $h=(K_{\nu_0}+\lambda)^{-1}f$ (so that $S^*h=\Rlam{\nu_0}f$), the first
    term of \eqref{eq:ht-master} vanishes and
    \[
      \|m^*-\Rlam{\nu_0}f\|^2_{L^2(\nu^*)}
      \le\|(K_{\nu_0}+\lambda)^{-1}f\|^2\sqrt{\kappa\,Q^{\nu_0}_\lambda(f)}
      \le\frac{\sqrt\kappa}\lambda\,Q^{\nu_0}_\lambda(f)^{3/2},
    \]
    since $\|\nu^*-\nu_0\|_\calM\le\sqrt{\kappa Q^{\nu_0}_\lambda(f)}$
    (Lemma~\ref{lem:ht-pythagoras-tv}) and
    $\lambda\|(K_{\nu_0}+\lambda)^{-1}f\|^2\le Q^{\nu_0}_\lambda(f)$
    (Lemma~\ref{lem:ht-Q-identity}). -/)]
theorem master_tikhonov :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
        synthesisAdjoint Φ P (hiddenMarginal ρ) (kernelResolvent Φ P ν₀ lam f)‖ ^ 2 ≤
        ‖kernelResolvent Φ P ν₀ lam f‖ ^ 2 * √(lam / β * Qlam Φ P ν₀ lam f) ∧
      ‖kernelResolvent Φ P ν₀ lam f‖ ^ 2 ≤ lam⁻¹ * Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
        synthesisAdjoint Φ P (hiddenMarginal ρ) (kernelResolvent Φ P ν₀ lam f)‖ ^ 2 ≤
        lam⁻¹ * Qlam Φ P ν₀ lam f * √(lam / β * Qlam Φ P ν₀ lam f) := by
  have h := master_inequality Φ P f ν₀ hlam hβ ρ hρ hmin (kernelResolvent Φ P ν₀ lam f)
  rw [kernelOp_kernelResolvent_add_smul Φ P ν₀ lam hlam f, sub_self, norm_zero] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h
  have hTV := (massNorm_hiddenMarginal_sub_le_sqrt_Qlam Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have h1 : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
      synthesisAdjoint Φ P (hiddenMarginal ρ) (kernelResolvent Φ P ν₀ lam f)‖ ^ 2 ≤
      ‖kernelResolvent Φ P ν₀ lam f‖ ^ 2 * √(lam / β * Qlam Φ P ν₀ lam f) :=
    h.trans (mul_le_mul_of_nonneg_left hTV (sq_nonneg _))
  have hg : ‖kernelResolvent Φ P ν₀ lam f‖ ^ 2 ≤ lam⁻¹ * Qlam Φ P ν₀ lam f := by
    have hQ := Qlam_eq_inner_add Φ P ν₀ hlam f
    have hpos := inner_kernelOp_nonneg Φ P ν₀ (kernelResolvent Φ P ν₀ lam f)
    rw [le_inv_mul_iff₀ hlam]
    linarith
  exact ⟨h1, hg, h1.trans (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _))⟩

/-- **The coefficient measure against `(S*h) ν₀`.** For every `h ∈ L²(P_X)`, with `u = S*h`,
`‖Πρ* − u ν₀‖_ℳ ≤ ‖m* − u‖_{L²(ν*)} + ‖h‖ ‖ν* − ν₀‖_ℳ`, since `Πρ* = m* ν*` and
`m* ν* − u ν₀ = (m* − u) ν* + u (ν* − ν₀)`. -/
@[blueprint "lem:ht-coefficient-measure-bound"
  (statement := /-- For $h\in L^2(P_X)$ and $u=S^*h$ (so $|u|\le\|h\|$),
    $\|\Pi\rho^*-u\,\nu_0\|_\calM\le\|m^*-u\|_{L^1(\nu^*)}+\|h\|\,\|\nu^*-\nu_0\|_\calM
    \le\|m^*-u\|_{L^2(\nu^*)}+\|h\|\,\|\nu^*-\nu_0\|_\calM$, since $\Pi\rho^*=m^*\nu^*$
    (Theorem~\ref{thm:m1-coefficient}) and $m^*\nu^*-u\nu_0=(m^*-u)\nu^*+u(w-1)\nu_0$. -/)]
theorem massNorm_coeffMeasure_sub_le (h : Lp ℝ 2 P) :
    (coeffMeasure ρ - ν₀.withDensityᵥ (analysis Φ P h)).massNorm ≤
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) h‖ +
        ‖h‖ * ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm := by
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  set mf := meanAmpFun Φ P f lam ρ with hmf_def
  set uf := analysis Φ P h with huf_def
  have hmm : Measurable mf := measurable_meanAmpFun Φ P f ρ
  have hum : Measurable uf := measurable_analysis Φ P (Lp.memLp h).aestronglyMeasurable
  have hwm : Measurable w := measurable_hiddenDensity Φ P f ν₀ ρ
  have hmb : ∀ z, |mf z| ≤ ‖f‖ / lam := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  have hub : ∀ z, |uf z| ≤ ‖h‖ := abs_analysis_le Φ P h
  have hν := (normalizing_of_isMinimizer_noR Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hwpos : ∀ z, 0 < w z := fun z =>
    (hiddenDensity_bounds_noR Φ P f ν₀ hlam hβ ρ hρ hmin z).1
  have hmu_int : Integrable (fun z => mf z - uf z) (hiddenMarginal ρ) :=
    integrable_of_abs_le (hmm.sub hum) fun z => (abs_sub _ _).trans (add_le_add (hmb z) (hub z))
  have hm_int : Integrable mf (hiddenMarginal ρ) := integrable_of_abs_le hmm hmb
  have hu_int : Integrable uf (hiddenMarginal ρ) := integrable_of_abs_le hum hub
  have hu_int0 : Integrable uf ν₀ := integrable_of_abs_le hum hub
  have hwu_int : Integrable (fun z => w z * uf z) ν₀ :=
    integrable_hiddenDensity_mul_noR Φ P f ν₀ hlam hβ ρ hρ hmin hum hub
  have hwu1_int : Integrable (fun z => (w z - 1) * uf z) ν₀ :=
    (hwu_int.sub hu_int0).congr (ae_of_all _ fun z => by
      change w z * uf z - uf z = (w z - 1) * uf z
      ring)
  have hw1 := integrable_hiddenDensity_sub_one_noR Φ P f ν₀ hlam hβ ρ hρ hmin
  /-- Step 1: `Πρ* = m* ν*` and `u ν* = (w u) ν₀`. -/
  have hcoeff : coeffMeasure ρ = (hiddenMarginal ρ).withDensityᵥ mf :=
    coeffMeasure_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have h1 : (hiddenMarginal ρ).withDensityᵥ uf = ν₀.withDensityᵥ (fun z => w z * uf z) := by
    have hint : Integrable (fun z => (ENNReal.ofReal (w z)).toReal • uf z) ν₀ :=
      hwu_int.congr (ae_of_all _ fun z => by simp [ENNReal.toReal_ofReal (hwpos z).le])
    have h := withDensityᵥ_smul_eq_withDensityᵥ_withDensity' (μ := ν₀)
      (f := fun z => ENNReal.ofReal (w z)) (g := uf) hwm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top) hint
    rw [hν, ← h]
    congr 1
    funext z
    simp [ENNReal.toReal_ofReal (hwpos z).le]
  /-- Step 2: `Πρ* − u ν₀ = (m* − u) ν* + (w − 1) u ν₀`. -/
  have hA : (hiddenMarginal ρ).withDensityᵥ mf =
      (hiddenMarginal ρ).withDensityᵥ (fun z => mf z - uf z) +
        (hiddenMarginal ρ).withDensityᵥ uf := by
    rw [← withDensityᵥ_add' hmu_int hu_int]
    congr 1
    funext z
    ring
  have hB : ν₀.withDensityᵥ (fun z => w z * uf z) =
      ν₀.withDensityᵥ (fun z => (w z - 1) * uf z) + ν₀.withDensityᵥ uf := by
    rw [← withDensityᵥ_add' hwu1_int hu_int0]
    congr 1
    funext z
    ring
  have hdec : coeffMeasure ρ - ν₀.withDensityᵥ uf =
      (hiddenMarginal ρ).withDensityᵥ (fun z => mf z - uf z) +
        ν₀.withDensityᵥ (fun z => (w z - 1) * uf z) := by
    rw [hcoeff, hA, h1, hB]
    abel
  /-- Step 3: the two total variations. -/
  rw [hdec]
  refine (SignedMeasure.massNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [SignedMeasure.massNorm,
      totalVariation_withDensityᵥ_real_univ (φ := fun z => mf z - uf z) (hmm.sub hum) hmu_int]
    refine le_trans (le_of_eq ?_) (integral_abs_le_norm
      (meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) h))
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ)
      (synthesisAdjoint Φ P (hiddenMarginal ρ) h),
      coeFn_meanAmpLp' Φ P f (lam := lam) (hiddenMarginal ρ) ρ,
      coeFn_synthesisAdjoint Φ P (hiddenMarginal ρ) h] with z hz1 hz2 hz3
    rw [hz1, Pi.sub_apply, hz2, hz3]
  · rw [SignedMeasure.massNorm,
      totalVariation_withDensityᵥ_real_univ (φ := fun z => (w z - 1) * uf z)
        ((hwm.sub_const 1).mul hum) hwu1_int,
      (massNorm_hiddenMarginal_sub_eq_and_le Φ P f ν₀ hlam hβ ρ hρ hmin).1, ← integral_const_mul]
    refine integral_mono hwu1_int.abs (hw1.abs.const_mul _) fun z => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hub z) (abs_nonneg _)

end Master

/-! ### `thm:ht-double-limit`: convergence in the double limit for `f ∈ ran K_∞` -/

/-- `(δ/√λ + √λ)² = λ⁻¹(δ + λ)²` for `λ > 0`. -/
theorem sq_div_sqrt_add_sqrt {δ lam : ℝ} (hlam : 0 < lam) :
    (δ / √lam + √lam) ^ 2 = lam⁻¹ * (δ + lam) ^ 2 := by
  have hs : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hs0 : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have : δ / √lam + √lam = (δ + lam) / √lam := by
    rw [eq_div_iff hs0, add_mul, div_mul_cancel₀ _ hs0, ← sq, hs]
  rw [this, div_pow, hs, inv_mul_eq_div]

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

section DoubleLimitEnergy

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {lam : ℝ} (hlam : 0 < lam)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] (g : Lp ℝ 2 P)
include hlam

/-- **`thm:ht-double-limit` (a), the energy of the approximate representer.** For
`f = K_∞ g`, `u†_∞ = S*g ∈ L²(ν₀)` has `S_{ν₀} u†_∞ − f = (K_{ν₀} − K_∞) g` and
`‖u†_∞‖²_{L²(ν₀)} = ⟪K_{ν₀} g, g⟫`, so
`Q^{ν₀}_λ(f) ≤ E(u†_∞) = λ⁻¹‖(K_{ν₀} − K_∞) g‖² + ⟪K_{ν₀} g, g⟫ ≤ H + δG² + δ²G²/λ`, with
`G = ‖g‖`, `H = ⟪f, g⟫` and `δ = ‖K_{ν₀} − K_∞‖`. -/
@[blueprint "thm:ht-double-limit-energy"
  (statement := /-- Let $\nu_0\in\calP(Z)$, $K_\infty=K_{\varphi',\nu'}$ a second kernel operator
    on $L^2(P_X)$, $\delta:=\|K_{\nu_0}-K_\infty\|$, $f=K_\infty g$, $G:=\|g\|$,
    $H:=\langle f,g\rangle$ and $u^\dagger_\infty:=S^*g$. Then
    $S_{\nu_0}u^\dagger_\infty-f=(K_{\nu_0}-K_\infty)g$,
    $\|u^\dagger_\infty\|^2_{L^2(\nu_0)}=\langle K_{\nu_0}g,g\rangle$ and
    \[
      Q^{\nu_0}_\lambda(f)\le E(u^\dagger_\infty)=\frac{\eta^2}\lambda+\langle K_{\nu_0}g,g\rangle
      \le H+\delta G^2+\frac{\delta^2G^2}\lambda,\qquad
      \eta:=\|(K_{\nu_0}-K_\infty)g\|\le\delta G
    \]
    \eqref{eq:ht-double-limit} (the minimum \eqref{eq:ht-energy-competitor} and
    $\langle K_{\nu_0}g,g\rangle-H=\langle(K_{\nu_0}-K_\infty)g,g\rangle\le\eta G$). -/)]
theorem Qlam_le_energy_of_range :
    ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ≤ ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ * ‖g‖ ∧
      Qlam Φ P ν₀ lam (kernelOp Φ' P ν' g) ≤
        lam⁻¹ * ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫ ∧
      lam⁻¹ * ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫ ≤
        ⟪kernelOp Φ' P ν' g, g⟫ + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ * ‖g‖ ^ 2 +
          ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ ^ 2 * ‖g‖ ^ 2 / lam := by
  set D := kernelOp Φ P ν₀ - kernelOp Φ' P ν' with hD
  have hη : ‖D g‖ ≤ ‖D‖ * ‖g‖ := D.le_opNorm g
  refine ⟨hη, ?_, ?_⟩
  · have h := Qlam_le_tikhonov Φ P ν₀ hlam (kernelOp Φ' P ν' g) (synthesisAdjoint Φ P ν₀ g)
    have e1 : synthesis Φ P ν₀ (synthesisAdjoint Φ P ν₀ g) - kernelOp Φ' P ν' g = D g := by
      rw [hD, sub_apply]; rfl
    rw [e1, ← inner_kernelOp_eq_norm_sq] at h
    have hne : lam ≠ 0 := hlam.ne'
    have h2 : lam / 2 * Qlam Φ P ν₀ lam (kernelOp Φ' P ν' g) ≤
        lam / 2 * (lam⁻¹ * ‖D g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫) := by
      have e : lam / 2 * (lam⁻¹ * ‖D g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫) =
          1 / 2 * ‖D g‖ ^ 2 + lam / 2 * ⟪kernelOp Φ P ν₀ g, g⟫ := by
        field_simp
      rw [e]
      exact h
    exact le_of_mul_le_mul_left h2 (by positivity)
  · have h1 : ⟪kernelOp Φ P ν₀ g, g⟫ = ⟪kernelOp Φ' P ν' g, g⟫ + ⟪D g, g⟫ := by
      rw [hD, sub_apply, inner_sub_left]; ring
    have h2 : ⟪D g, g⟫ ≤ ‖D‖ * ‖g‖ ^ 2 := by
      calc ⟪D g, g⟫ ≤ ‖D g‖ * ‖g‖ := real_inner_le_norm _ _
        _ ≤ ‖D‖ * ‖g‖ * ‖g‖ := by gcongr
        _ = ‖D‖ * ‖g‖ ^ 2 := by ring
    have h3 : ‖D g‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖g‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hη 2
    have h4 : lam⁻¹ * ‖D g‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖g‖ ^ 2 / lam := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

end DoubleLimitEnergy

section DoubleLimit

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] (g : Lp ℝ 2 P)
  (hf : f = kernelOp Φ' P ν' g)
include hlam hβ hρ hmin hf

/-- **`thm:ht-double-limit` (a), the amplitude.** For `f = K_∞ g`, `G = ‖g‖`,
`δ = ‖K_{ν₀} − K_∞‖` and `u†_∞ = S*g`,
`‖m* − u†_∞‖²_{L²(ν*)} ≤ G²[(δ/√λ + √λ)² + √(κ Q_λ)]` and
`‖m* − u†_∞‖²_{L²(ν₀)} ≤ e^{κ Q_λ/2} G²[(δ/√λ + √λ)² + √(κ Q_λ)]`. -/
@[blueprint "thm:ht-double-limit-a"
  (statement := /-- Let $\nu_0\in\calP(Z)$ satisfy (A4), $K_\infty=K_{\varphi',\nu'}$,
    $\delta:=\|K_{\nu_0}-K_\infty\|_{L^2(P_X)\to L^2(P_X)}$, $f=K_\infty g$, $G:=\|g\|$,
    $u^\dagger_\infty:=S^*g$; let $\rho^*$, $\nu^*$, $m^*$, $q$ be the quantities of the
    minimizer for $(\lambda,\beta,\nu_0)$ and $Q_\lambda:=Q^{\nu_0}_\lambda(f)$. Then
    \emph{(Amplitude.)}
    \[
      \|m^*-u^\dagger_\infty\|^2_{L^2(\nu^*)}
      \le G^2\Bigl[\Bigl(\frac\delta{\sqrt\lambda}+\sqrt\lambda\Bigr)^2
      +\sqrt{\kappa Q_\lambda}\Bigr],\qquad
      \|m^*-u^\dagger_\infty\|^2_{L^2(\nu_0)}
      \le e^{\kappa Q_\lambda/2}\,G^2\Bigl[\Bigl(\frac\delta{\sqrt\lambda}+\sqrt\lambda\Bigr)^2
      +\sqrt{\kappa Q_\lambda}\Bigr].
    \]
    (Lemma~\ref{lem:ht-master} with $h=g$: $(K_{\nu_0}+\lambda)g-f=(K_{\nu_0}-K_\infty)g+\lambda g$
    has norm at most $(\delta+\lambda)G$, and $\frac1\lambda(\delta+\lambda)^2
    =(\delta/\sqrt\lambda+\sqrt\lambda)^2$; Lemma~\ref{lem:ht-pythagoras-tv} for
    $\|\nu^*-\nu_0\|_\calM$ and $q$; Lemma~\ref{lem:ht-master-ref}.) -/)]
theorem double_limit_amplitude :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤
        ‖g‖ ^ 2 * ((‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / √lam + √lam) ^ 2 +
          √(lam / β * Qlam Φ P ν₀ lam f)) ∧
      ‖meanAmpLp Φ P f lam ν₀ ρ - synthesisAdjoint Φ P ν₀ g‖ ^ 2 ≤
        Real.exp (lam / β / 2 * Qlam Φ P ν₀ lam f) *
          (‖g‖ ^ 2 * ((‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / √lam + √lam) ^ 2 +
            √(lam / β * Qlam Φ P ν₀ lam f))) := by
  set δ := ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ with hδ
  have h := master_inequality Φ P f ν₀ hlam hβ ρ hρ hmin g
  obtain ⟨hTV, hZ1, hZ2⟩ := massNorm_hiddenMarginal_sub_le_sqrt_Qlam Φ P f ν₀ hlam hβ ρ hρ hmin
  /-- `(K_{ν₀} + λ) g − f = (K_{ν₀} − K_∞) g + λ g`, of norm at most `(δ + λ) G`. -/
  have hres : ‖kernelOp Φ P ν₀ g + lam • g - f‖ ≤ (δ + lam) * ‖g‖ := by
    have e : kernelOp Φ P ν₀ g + lam • g - f =
        (kernelOp Φ P ν₀ - kernelOp Φ' P ν') g + lam • g := by
      rw [hf, sub_apply]; abel
    rw [e]
    calc ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g + lam • g‖ ≤
          ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ + ‖lam • g‖ := norm_add_le _ _
      _ ≤ δ * ‖g‖ + lam * ‖g‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
          gcongr
          exact (kernelOp Φ P ν₀ - kernelOp Φ' P ν').le_opNorm g
      _ = (δ + lam) * ‖g‖ := by ring
  have hres2 : ‖kernelOp Φ P ν₀ g + lam • g - f‖ ^ 2 ≤ (δ + lam) ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hres 2
  have h1 : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
      synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤
      ‖g‖ ^ 2 * ((δ / √lam + √lam) ^ 2 + √(lam / β * Qlam Φ P ν₀ lam f)) := by
    rw [sq_div_sqrt_add_sqrt hlam]
    have h2 : lam⁻¹ * ‖kernelOp Φ P ν₀ g + lam • g - f‖ ^ 2 ≤
        lam⁻¹ * ((δ + lam) ^ 2 * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left hres2 (by positivity)
    have h3 : ‖g‖ ^ 2 * ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm ≤
        ‖g‖ ^ 2 * √(lam / β * Qlam Φ P ν₀ lam f) :=
      mul_le_mul_of_nonneg_left hTV (sq_nonneg _)
    nlinarith
  refine ⟨h1, ?_⟩
  have h4 := norm_sq_sub_ref_le_partition_mul Φ P f ν₀ hlam hβ ρ hρ hmin g
  refine h4.trans ?_
  have h5 : 0 ≤ ‖g‖ ^ 2 * ((δ / √lam + √lam) ^ 2 + √(lam / β * Qlam Φ P ν₀ lam f)) := by
    positivity
  calc hiddenPartition Φ P f ν₀ lam β ρ *
        ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
          synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤
      Real.exp (lam / β / 2 * Qlam Φ P ν₀ lam f) *
        (‖g‖ ^ 2 * ((δ / √lam + √lam) ^ 2 + √(lam / β * Qlam Φ P ν₀ lam f))) :=
      mul_le_mul hZ2 h1 (sq_nonneg _) (Real.exp_pos _).le

/-- **`thm:ht-double-limit` (b), realization and hidden marginal.** For `f = K_∞ g`,
`‖F_{ρ*} − f‖² ≤ η² + λ⟪K_{ν₀} g, g⟫ ≤ δ²G² + λ(H + δG²)` and
`KL(ν*‖ν₀) + KL(ν₀‖ν*) ≤ (κ/2) E(u†_∞)`, `E(u†_∞) = η²/λ + ⟪K_{ν₀} g, g⟫`,
`η = ‖(K_{ν₀} − K_∞) g‖`. -/
@[blueprint "thm:ht-double-limit-b"
  (statement := /-- \emph{(Realization, hidden marginal.)} Under the hypotheses of
    Theorem~\ref{thm:ht-double-limit-a}, with $H:=\langle f,g\rangle$ and
    $\eta:=\|(K_{\nu_0}-K_\infty)g\|\le\delta G$,
    \[
      \|F_{\rho^*}-f\|^2\le\eta^2+\lambda\langle K_{\nu_0}g,g\rangle
      \le\delta^2G^2+\lambda(H+\delta G^2),\qquad
      \KL(\nu^*\|\nu_0)+\KL(\nu_0\|\nu^*)\le\frac\kappa2E(u^\dagger_\infty),
    \]
    where $E(u^\dagger_\infty)=\frac{\eta^2}\lambda+\langle K_{\nu_0}g,g\rangle$
    (Lemma~\ref{lem:ht-pythagoras-consequences} with $u=u^\dagger_\infty$ and
    Theorem~\ref{thm:ht-double-limit-energy}). -/)]
theorem double_limit_realization :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤
        ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + lam * ⟪kernelOp Φ P ν₀ g, g⟫ ∧
      ‖residualLp Φ P f ρ‖ ^ 2 ≤
        ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ ^ 2 * ‖g‖ ^ 2 +
          lam * (⟪f, g⟫ + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ * ‖g‖ ^ 2) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal ≤
        lam / β / 2 *
          (lam⁻¹ * ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫) := by
  set D := kernelOp Φ P ν₀ - kernelOp Φ' P ν' with hD
  obtain ⟨h1, h2, -⟩ := pythagoras_consequences_general Φ P f ν₀ hlam hβ ρ hρ hmin
    (synthesisAdjoint Φ P ν₀ g)
  have e1 : synthesis Φ P ν₀ (synthesisAdjoint Φ P ν₀ g) - f = D g := by
    rw [hf, hD, sub_apply]; rfl
  rw [e1, ← inner_kernelOp_eq_norm_sq] at h1 h2
  have hM : 0 ≤ ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := sq_nonneg _
  have hne : lam ≠ 0 := hlam.ne'
  have hr : ‖residualLp Φ P f ρ‖ ^ 2 ≤ ‖D g‖ ^ 2 + lam * ⟪kernelOp Φ P ν₀ g, g⟫ := by
    have h3 : lam⁻¹ * ‖residualLp Φ P f ρ‖ ^ 2 ≤
        lam⁻¹ * ‖D g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    have e : lam * (lam⁻¹ * ‖D g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫) =
        ‖D g‖ ^ 2 + lam * ⟪kernelOp Φ P ν₀ g, g⟫ := by field_simp
    rw [e, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h4
    exact h4
  refine ⟨hr, hr.trans ?_, h2⟩
  have hη := (Qlam_le_energy_of_range Φ P ν₀ hlam Φ' ν' g).1
  have h3 : ‖D g‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hη 2
  have h5 : ⟪kernelOp Φ P ν₀ g, g⟫ ≤ ⟪f, g⟫ + ‖D‖ * ‖g‖ ^ 2 := by
    have e : ⟪kernelOp Φ P ν₀ g, g⟫ = ⟪f, g⟫ + ⟪D g, g⟫ := by
      rw [hf, hD, sub_apply, inner_sub_left]; ring
    rw [e]
    have : ⟪D g, g⟫ ≤ ‖D‖ * ‖g‖ ^ 2 := by
      calc ⟪D g, g⟫ ≤ ‖D g‖ * ‖g‖ := real_inner_le_norm _ _
        _ ≤ ‖D‖ * ‖g‖ * ‖g‖ := by gcongr
        _ = ‖D‖ * ‖g‖ ^ 2 := by ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hlam.le]

/-- **`thm:ht-double-limit` (b), the coefficient measure.** For `f = K_∞ g` and
`u†_∞ = S*g`, `‖Πρ* − u†_∞ ν₀‖_ℳ ≤ ‖m* − u†_∞‖_{L²(ν*)} + G √(κ E(u†_∞))`. -/
@[blueprint "thm:ht-double-limit-coefficient"
  (statement := /-- \emph{(Coefficient measure.)} Under the hypotheses of
    Theorem~\ref{thm:ht-double-limit-a},
    $\|\Pi\rho^*-u^\dagger_\infty\nu_0\|_\calM\le\|m^*-u^\dagger_\infty\|_{L^2(\nu^*)}
    +G\sqrt{\kappa E(u^\dagger_\infty)}$, with
    $E(u^\dagger_\infty)=\frac{\eta^2}\lambda+\langle K_{\nu_0}g,g\rangle$
    (Lemma~\ref{lem:ht-coefficient-measure-bound} with $h=g$, $|u^\dagger_\infty|\le G$, and
    $\|\nu^*-\nu_0\|_\calM\le\sqrt{2\KL(\nu^*\|\nu_0)}\le\sqrt{\kappa E(u^\dagger_\infty)}$). -/)]
theorem double_limit_coeffMeasure :
    (coeffMeasure ρ - ν₀.withDensityᵥ (analysis Φ P g)).massNorm ≤
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ +
        ‖g‖ * √(lam / β *
          (lam⁻¹ * ‖(kernelOp Φ P ν₀ - kernelOp Φ' P ν') g‖ ^ 2 + ⟪kernelOp Φ P ν₀ g, g⟫)) := by
  have h := massNorm_coeffMeasure_sub_le Φ P f ν₀ hlam hβ ρ hρ hmin g
  have hTV := (massNorm_hiddenMarginal_sub_eq_and_le Φ P f ν₀ hlam hβ ρ hρ hmin).2
  have hKL := (double_limit_realization Φ P f ν₀ hlam hβ ρ hρ hmin Φ' ν' g hf).2.2
  have hK2 : 0 ≤ (klDiv ν₀ (hiddenMarginal ρ)).toReal := ENNReal.toReal_nonneg
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hTV.trans (Real.sqrt_le_sqrt ?_)) (norm_nonneg _)))
  linarith


/-- **`thm:ht-double-limit` (c), the rate \eqref{eq:ht-double-limit-rate} for `λ = δ`.** If
`λ = δ = ‖K_{ν₀} − K_∞‖` then `E(u†_∞) ≤ H + 2δG²`,
`‖m* − u†_∞‖²_{L²(ν*)} ≤ G²[4δ + √(κ(H + 2δG²))]`,
`‖m* − u†_∞‖_{L²(ν*)} ≤ G[2√δ + (κ(H + 2δG²))^{1/4}]`, and if `κ(H + 2δG²) ≤ 1` the same
bounds hold in `L²(ν₀)` with the factors `e^{1/2}` and `e^{1/4}`. -/
@[blueprint "thm:ht-double-limit-rate"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:ht-double-limit-a}, for the choice
    $\lambda=\delta$ one has $E(u^\dagger_\infty)\le H+2\delta G^2$ and
    \[
      \|m^*-u^\dagger_\infty\|_{L^2(\nu^*)}
      \le G\Bigl[2\sqrt\delta+\bigl(\kappa(H+2\delta G^2)\bigr)^{1/4}\Bigr],
    \]
    and if $\kappa(H+2\delta G^2)\le1$ the same bound times $e^{1/4}$ holds in $L^2(\nu_0)$
    \eqref{eq:ht-double-limit-rate}. (For $\lambda=\delta$,
    $(\delta/\sqrt\lambda+\sqrt\lambda)^2=4\delta$, $E(u^\dagger_\infty)\le H+2\delta G^2$,
    $\sqrt{a+b}\le\sqrt a+\sqrt b$ and $e^{\kappa Q_\lambda/2}\le e^{1/2}$.) -/)]
theorem double_limit_rate (hδ : lam = ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖) :
    Qlam Φ P ν₀ lam f ≤ ⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2 ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤
        ‖g‖ ^ 2 * (4 * lam + √(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2))) ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ - synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ≤
        ‖g‖ * (2 * √lam + √(√(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2)))) ∧
      (lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2) ≤ 1 →
        ‖meanAmpLp Φ P f lam ν₀ ρ - synthesisAdjoint Φ P ν₀ g‖ ^ 2 ≤
          Real.exp (1 / 2) *
            (‖g‖ ^ 2 * (4 * lam + √(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2))))) := by
  set S := √(lam / β * (⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2)) with hS_def
  /-- Step 1: `Q_λ ≤ H + 2δG²` for `λ = δ`. -/
  have hQ : Qlam Φ P ν₀ lam f ≤ ⟪f, g⟫ + 2 * lam * ‖g‖ ^ 2 := by
    obtain ⟨-, h1, h2⟩ := Qlam_le_energy_of_range Φ P ν₀ hlam Φ' ν' g
    rw [← hf, ← hδ] at h2
    rw [← hf] at h1
    have e : lam ^ 2 * ‖g‖ ^ 2 / lam = lam * ‖g‖ ^ 2 := by
      field_simp
    rw [e] at h2
    linarith
  obtain ⟨ha, hb⟩ := double_limit_amplitude Φ P f ν₀ hlam hβ ρ hρ hmin Φ' ν' g hf
  /-- Step 2: `(δ/√λ + √λ)² = 4λ` and `√(κ Q_λ) ≤ √(κ(H + 2δG²))`. -/
  have e4 : (‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / √lam + √lam) ^ 2 = 4 * lam := by
    rw [sq_div_sqrt_add_sqrt hlam, ← hδ]
    field_simp
    ring
  have hsq : √(lam / β * Qlam Φ P ν₀ lam f) ≤ S :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have h2 : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
      synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ^ 2 ≤ ‖g‖ ^ 2 * (4 * lam + S) := by
    rw [e4] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  refine ⟨hQ, h2, ?_, fun hκ => ?_⟩
  · /-- Step 3: `√(G²(4λ + S)) ≤ G(2√λ + √S)`. -/
    have h3 : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
        synthesisAdjoint Φ P (hiddenMarginal ρ) g‖ ≤ √(‖g‖ ^ 2 * (4 * lam + S)) := by
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      exact h2
    refine h3.trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (sqrt_add_le_add_sqrt (by positivity) hS0).trans (le_of_eq ?_)
    congr 1
    rw [show (4 : ℝ) * lam = 2 ^ 2 * lam by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  · /-- Step 4: `e^{κ Q_λ/2} ≤ e^{1/2}` when `κ(H + 2δG²) ≤ 1`. -/
    have hexp : Real.exp (lam / β / 2 * Qlam Φ P ν₀ lam f) ≤ Real.exp (1 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : lam / β * Qlam Φ P ν₀ lam f ≤ 1 :=
        (mul_le_mul_of_nonneg_left hQ (by positivity)).trans hκ
      linarith
    refine hb.trans ?_
    rw [e4]
    refine mul_le_mul hexp (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      (by positivity) (Real.exp_pos _).le

end DoubleLimit

/-! ### `thm:ht-double-limit` (c): the joint schedule -/

/-- `(δ/√λ + √λ)² = δ²/λ + 2δ + λ` for `λ > 0`. -/
theorem sq_div_sqrt_add_sqrt' {δ lam : ℝ} (hlam : 0 < lam) :
    (δ / √lam + √lam) ^ 2 = δ ^ 2 / lam + 2 * δ + lam := by
  rw [sq_div_sqrt_add_sqrt hlam]
  field_simp
  ring

section Schedule

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] (g : Lp ℝ 2 P)
  (hf : f = kernelOp Φ' P ν' g)
  (ν : ℕ → Measure Z) [∀ L, IsProbabilityMeasure (ν L)] (lam β : ℕ → ℝ)
  (hlam : ∀ L, 0 < lam L) (hβ : ∀ L, 0 < β L)
  (ρ : ℕ → Measure (ℝ × Z)) [∀ L, IsProbabilityMeasure (ρ L)]
  (hρ : ∀ L, klDiv (ρ L) (gibbsRef (lam L) (β L) (ν L)) ≠ ⊤)
  (hmin : ∀ L, ∀ ρ' ∈ Domain (lam L) (β L) (ν L),
    freeEnergy Φ P f (lam L) (β L) (ν L) (ρ L) ≤ freeEnergy Φ P f (lam L) (β L) (ν L) ρ')
  (hδ : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖) atTop (𝓝 0))
  (hlam0 : Tendsto lam atTop (𝓝 0))
  (hκ : Tendsto (fun L => lam L / β L) atTop (𝓝 0))
  (hδlam : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ ^ 2 / lam L) atTop (𝓝 0))
include hf hlam hβ hρ hmin hδ hlam0 hκ hδlam

/-- **`thm:ht-double-limit` (c), the joint schedule.** For reference measures `ν_L` with
`δ_L = ‖K_{ν_L} − K_∞‖ → 0` and `(λ_L, β_L)` with `λ_L → 0`, `κ_L = λ_L/β_L → 0` and
`δ_L²/λ_L → 0`, the minimizers `ρ*_L` for `(λ_L, β_L, ν_L)` satisfy
`m*_L → u†_∞` in `L²(ν*_L)` and in `L²(ν_L)`, `‖Πρ*_L − u†_∞ ν_L‖_ℳ → 0`, `F_{ρ*_L} → f` in
`L²(P_X)` and `KL(ν*_L‖ν_L) + KL(ν_L‖ν*_L) → 0`. -/
@[blueprint "thm:ht-double-limit-c"
  (statement := /-- \emph{(Joint schedule.)} Let $(\nu_L)_L$ be reference measures with
    $\delta_L:=\|K_{\nu_L}-K_\infty\|\to0$ (for $\nu_L=\tilde\nu_0^{(L)}$,
    $\delta_L\le(C_\alpha+1)L^{-\min(1,2\alpha)}$), $f=K_\infty g$, $u^\dagger_\infty=S^*g$,
    and let $(\lambda_L,\beta_L)$ satisfy $\lambda_L\to0$, $\kappa_L=\lambda_L/\beta_L\to0$ and
    $\delta_L^2/\lambda_L\to0$. Then, for the minimizers $\rho^*_L$ of the free energies for
    $(\lambda_L,\beta_L,\nu_L)$, $m^*_L\to u^\dagger_\infty$ in $L^2(\nu^*_L)$ and in
    $L^2(\nu_L)$, $\|\Pi\rho^*_L-u^\dagger_\infty\nu_L\|_\calM\to0$, $F_{\rho^*_L}\to f$ in
    $L^2(P_X)$ and $\KL(\nu^*_L\|\nu_L)+\KL(\nu_L\|\nu^*_L)\to0$. (Insert the schedule into
    Theorems~\ref{thm:ht-double-limit-a}, \ref{thm:ht-double-limit-b} and
    \ref{thm:ht-double-limit-coefficient}: $Q_{\lambda_L}$ and $E(u^\dagger_\infty)$ stay bounded
    by Theorem~\ref{thm:ht-double-limit-energy}, and every right-hand side tends to zero.) -/)]
theorem double_limit_schedule :
    Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
        synthesisAdjoint Φ P (hiddenMarginal (ρ L)) g‖) atTop (𝓝 0) ∧
      Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (ν L) (ρ L) - synthesisAdjoint Φ P (ν L) g‖)
        atTop (𝓝 0) ∧
      Tendsto (fun L => (coeffMeasure (ρ L) - (ν L).withDensityᵥ (analysis Φ P g)).massNorm)
        atTop (𝓝 0) ∧
      Tendsto (fun L => ‖residualLp Φ P f (ρ L)‖) atTop (𝓝 0) ∧
      Tendsto (fun L => (klDiv (hiddenMarginal (ρ L)) (ν L)).toReal +
        (klDiv (ν L) (hiddenMarginal (ρ L))).toReal) atTop (𝓝 0) := by
  set δ : ℕ → ℝ := fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ with hδ_def
  set Q : ℕ → ℝ := fun L => Qlam Φ P (ν L) (lam L) f with hQ_def
  set En : ℕ → ℝ := fun L => (lam L)⁻¹ * ‖(kernelOp Φ P (ν L) - kernelOp Φ' P ν') g‖ ^ 2 +
    ⟪kernelOp Φ P (ν L) g, g⟫ with hEn_def
  set Bnd : ℕ → ℝ := fun L => ⟪f, g⟫ + δ L * ‖g‖ ^ 2 + δ L ^ 2 / lam L * ‖g‖ ^ 2 with hBnd_def
  /-- Step 1: `0 ≤ Q_L ≤ E_L ≤ Bnd_L → H`, so `κ_L Q_L → 0`, `κ_L E_L → 0`. -/
  have hQ0 : ∀ L, 0 ≤ Q L := fun L => Qlam_nonneg Φ P (ν L) (hlam L) f
  have hQE : ∀ L, Q L ≤ En L := fun L => by
    have := (Qlam_le_energy_of_range Φ P (ν L) (hlam L) Φ' ν' g).2.1
    rw [← hf] at this
    exact this
  have hEB : ∀ L, En L ≤ Bnd L := fun L => by
    have := (Qlam_le_energy_of_range Φ P (ν L) (hlam L) Φ' ν' g).2.2
    rw [← hf] at this
    have e : δ L ^ 2 * ‖g‖ ^ 2 / lam L = δ L ^ 2 / lam L * ‖g‖ ^ 2 := by ring
    simp only [hBnd_def, hδ_def]
    rw [← e]
    exact this
  have hE0 : ∀ L, 0 ≤ En L := fun L => (hQ0 L).trans (hQE L)
  have hBnd : Tendsto Bnd atTop (𝓝 (⟪f, g⟫ + 0 * ‖g‖ ^ 2 + 0 * ‖g‖ ^ 2)) :=
    (tendsto_const_nhds.add (hδ.mul_const _)).add (hδlam.mul_const _)
  have hκE : Tendsto (fun L => lam L / β L * En L) atTop (𝓝 0) := by
    refine squeeze_zero (fun L => mul_nonneg (div_pos (hlam L) (hβ L)).le (hE0 L))
      (fun L => mul_le_mul_of_nonneg_left (hEB L) (div_pos (hlam L) (hβ L)).le) ?_
    have := hκ.mul hBnd
    simpa using this
  have hκQ : Tendsto (fun L => lam L / β L * Q L) atTop (𝓝 0) :=
    squeeze_zero (fun L => mul_nonneg (div_pos (hlam L) (hβ L)).le (hQ0 L))
      (fun L => mul_le_mul_of_nonneg_left (hQE L) (div_pos (hlam L) (hβ L)).le) hκE
  have hsqrtκQ : Tendsto (fun L => √(lam L / β L * Q L)) atTop (𝓝 0) := by
    simpa using hκQ.sqrt
  have hsqrtκE : Tendsto (fun L => √(lam L / β L * En L)) atTop (𝓝 0) := by
    simpa using hκE.sqrt
  have hexp : Tendsto (fun L => Real.exp (lam L / β L / 2 * Q L)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L => lam L / β L / 2 * Q L) atTop (𝓝 0) := by
      have := hκQ.div_const 2
      simp only [zero_div] at this
      refine this.congr fun L => ?_
      ring
    exact Real.tendsto_exp_nhds_zero_nhds_one.comp h1
  /-- Step 2: the right-hand side of Theorem (a) tends to zero. -/
  have hA : Tendsto (fun L => ‖g‖ ^ 2 * ((δ L / √(lam L) + √(lam L)) ^ 2 +
      √(lam L / β L * Q L))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L => δ L ^ 2 / lam L + 2 * δ L + lam L + √(lam L / β L * Q L))
        atTop (𝓝 (0 + 2 * 0 + 0 + 0)) :=
      ((hδlam.add (hδ.const_mul 2)).add hlam0).add hsqrtκQ
    have h2 := h1.const_mul (‖g‖ ^ 2)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun L => ?_
    rw [sq_div_sqrt_add_sqrt' (hlam L)]
  have hsqA : Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
      synthesisAdjoint Φ P (hiddenMarginal (ρ L)) g‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun L => sq_nonneg _) (fun L =>
      (double_limit_amplitude Φ P f (ν L) (hlam L) (hβ L) (ρ L) (hρ L) (hmin L) Φ' ν' g hf).1) hA
  have c1 : Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
      synthesisAdjoint Φ P (hiddenMarginal (ρ L)) g‖) atTop (𝓝 0) := by
    have := hsqA.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hsqA' : Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (ν L) (ρ L) -
      synthesisAdjoint Φ P (ν L) g‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun L => sq_nonneg _) (fun L =>
      (double_limit_amplitude Φ P f (ν L) (hlam L) (hβ L) (ρ L) (hρ L) (hmin L) Φ' ν' g hf).2) ?_
    have := hexp.mul hA
    simpa using this
  have c2 : Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (ν L) (ρ L) -
      synthesisAdjoint Φ P (ν L) g‖) atTop (𝓝 0) := by
    have := hsqA'.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  /-- Step 3: the coefficient measure, the realization and the relative entropies. -/
  have c3 : Tendsto (fun L => (coeffMeasure (ρ L) - (ν L).withDensityᵥ (analysis Φ P g)).massNorm)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun L => SignedMeasure.massNorm_nonneg _) (fun L =>
      double_limit_coeffMeasure Φ P f (ν L) (hlam L) (hβ L) (ρ L) (hρ L) (hmin L) Φ' ν' g hf) ?_
    have := c1.add (hsqrtκE.const_mul ‖g‖)
    simp only [add_zero, mul_zero] at this
    exact this
  have c4 : Tendsto (fun L => ‖residualLp Φ P f (ρ L)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun L => ‖residualLp Φ P f (ρ L)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun L => sq_nonneg _) (fun L =>
        (double_limit_realization Φ P f (ν L) (hlam L) (hβ L) (ρ L) (hρ L) (hmin L) Φ' ν' g
          hf).2.1) ?_
      have h1 : Tendsto (fun L => δ L ^ 2 * ‖g‖ ^ 2 + lam L * (⟪f, g⟫ + δ L * ‖g‖ ^ 2)) atTop
          (𝓝 (0 ^ 2 * ‖g‖ ^ 2 + 0 * (⟪f, g⟫ + 0 * ‖g‖ ^ 2))) :=
        ((hδ.pow 2).mul_const _).add (hlam0.mul (tendsto_const_nhds.add (hδ.mul_const _)))
      simpa using h1
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have c5 : Tendsto (fun L => (klDiv (hiddenMarginal (ρ L)) (ν L)).toReal +
      (klDiv (ν L) (hiddenMarginal (ρ L))).toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun L => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun L => (double_limit_realization Φ P f (ν L) (hlam L) (hβ L) (ρ L) (hρ L) (hmin L) Φ' ν'
        g hf).2.2) ?_
    have := hκE.div_const 2
    simp only [zero_div] at this
    refine this.congr fun L => ?_
    simp only [hEn_def]
    ring
  exact ⟨c1, c2, c3, c4, c5⟩

end Schedule

/-! ### `prop:ht-H1`: targets with `Q^∞_λ(f)` bounded uniformly in `λ` -/

section SharpResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A sum-of-squares inequality for a positive operator.** For `A ≥ 0`, `λ > 0`, `s ≥ 0` and
every `z`, `4λ‖(A + s)z‖² ≤ (1 + 4s/λ)⟪(A + s)(A + λ)² z, z⟫`, where
`(A + s)(A + λ)² z = A³z + (2λ + s)A²z + (λ² + 2λs)Az + sλ²z`. (The difference is
`⟪(A + s)v, v⟫ + (4s/λ)⟪(A + s)A(A + 2λ)z, z⟫ ≥ 0` with `v = (A − λ)z`: the scalar identity
`(1 + x)(t + λ)² − 4λ(t + s) = (t − λ)² + x t(t + 2λ)` for `x = 4s/λ`.) -/
@[blueprint "lem:ht-sos-resolvent"
  (statement := /-- Let $A\ge0$ be a positive operator on a real inner product space, $\lambda>0$,
    $s\ge0$ and $x:=4s/\lambda$. Then for every $z$,
    $4\lambda\|(A+s)z\|^2\le(1+x)\langle(A+s)(A+\lambda)^2z,z\rangle$. (The scalar identity
    $(1+x)(t+\lambda)^2-4\lambda(t+s)=(t-\lambda)^2+x\,t(t+2\lambda)$ gives
    $(1+x)\langle(A+s)(A+\lambda)^2z,z\rangle-4\lambda\|(A+s)z\|^2
    =\langle(A+s)v,v\rangle+x\langle(A+s)A(A+2\lambda)z,z\rangle\ge0$ with $v=(A-\lambda)z$,
    all operators being polynomials in $A$ with nonnegative coefficients or squares.) -/)]
theorem four_mul_norm_sq_le_of_isPositive {A : E →L[ℝ] E} (hA : A.IsPositive) {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) (z : E) :
    4 * lam * ‖A z + s • z‖ ^ 2 ≤
      (1 + 4 * s / lam) * (⟪A (A (A z)), z⟫ + (2 * lam + s) * ⟪A (A z), z⟫ +
        (lam ^ 2 + 2 * lam * s) * ⟪A z, z⟫ + s * lam ^ 2 * ‖z‖ ^ 2) := by
  have hsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := hA.inner_left_eq_inner_right
  have hp1 : 0 ≤ ⟪A z, z⟫ := hA.inner_nonneg_left z
  have hp2 : 0 ≤ ‖A z‖ ^ 2 := sq_nonneg _
  have hp3 : 0 ≤ ⟪A (A z), A z⟫ := hA.inner_nonneg_left (A z)
  have e3 : ⟪A (A (A z)), z⟫ = ⟪A (A z), A z⟫ := hsym _ _
  have e2 : ⟪A (A z), z⟫ = ‖A z‖ ^ 2 := by rw [hsym, real_inner_self_eq_norm_sq]
  /-- `‖(A + s)z‖²` and the square `v = (A − λ)z`. -/
  have eL : ‖A z + s • z‖ ^ 2 = ‖A z‖ ^ 2 + 2 * s * ⟪A z, z⟫ + s ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hv : 0 ≤ ⟪A (A z - lam • z), A z - lam • z⟫ + s * ‖A z - lam • z‖ ^ 2 :=
    add_nonneg (hA.inner_nonneg_left _) (mul_nonneg hs (sq_nonneg _))
  have ev1 : ⟪A (A z - lam • z), A z - lam • z⟫ =
      ⟪A (A z), A z⟫ - 2 * lam * ‖A z‖ ^ 2 + lam ^ 2 * ⟪A z, z⟫ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      e2, real_inner_self_eq_norm_sq]
    ring
  have ev2 : ‖A z - lam • z‖ ^ 2 = ‖A z‖ ^ 2 - 2 * lam * ⟪A z, z⟫ + lam ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [ev1, ev2] at hv
  /-- The remaining polynomial in `A` has nonnegative coefficients. -/
  have hx0 : 0 ≤ 4 * s / lam := by positivity
  have hp : 0 ≤ ⟪A (A z), A z⟫ + (2 * lam + s) * ‖A z‖ ^ 2 + 2 * lam * s * ⟪A z, z⟫ := by
    positivity
  have hxp := mul_nonneg hx0 hp
  have hx : 4 * s / lam * lam = 4 * s := by field_simp
  have hx' : (lam * ⟪A z, z⟫ + s * lam * ‖z‖ ^ 2) * (4 * s / lam * lam) =
      (lam * ⟪A z, z⟫ + s * lam * ‖z‖ ^ 2) * (4 * s) := by rw [hx]
  rw [eL, e3, e2]
  nlinarith [hv, hxp, hx']

end SharpResolvent

section H1Abstract

variable (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- The resolvent is symmetric: `⟪(K_ν + λ)⁻¹ x, y⟫ = ⟪x, (K_ν + λ)⁻¹ y⟫`. -/
theorem inner_kernelResolvent_symm (x y : Lp ℝ 2 P) :
    ⟪kernelResolvent Φ' P ν' lam x, y⟫ = ⟪x, kernelResolvent Φ' P ν' lam y⟫ := by
  have hK := kernelOp_isPositive Φ' P ν'
  have h1 := kernelOp_kernelResolvent_add_smul Φ' P ν' lam hlam y
  have h2 := kernelOp_kernelResolvent_add_smul Φ' P ν' lam hlam x
  calc ⟪kernelResolvent Φ' P ν' lam x, y⟫
      = ⟪kernelResolvent Φ' P ν' lam x, kernelOp Φ' P ν' (kernelResolvent Φ' P ν' lam y) +
          lam • kernelResolvent Φ' P ν' lam y⟫ := by rw [h1]
    _ = ⟪kernelOp Φ' P ν' (kernelResolvent Φ' P ν' lam x) + lam • kernelResolvent Φ' P ν' lam x,
          kernelResolvent Φ' P ν' lam y⟫ := by
        rw [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
          hK.inner_left_eq_inner_right]
    _ = ⟪x, kernelResolvent Φ' P ν' lam y⟫ := by rw [h2]

/-- **The sharp resolvent bound.** If `Q^ν_s(f) ≤ Hf` for every `s > 0`, then
`‖(K_ν + λ)⁻¹ f‖² ≤ Hf/(4λ)` (for `f = K_ν^{1/2} h̃` this is `‖h̃‖²/(4λ)`, the bound of
`prop:ht-H1` (a), here without spectral theory: `lem:ht-sos-resolvent` with `A = K_ν`,
`z = (K_ν + λ)⁻¹(K_ν + s)⁻¹ f` gives `4λ‖(K_ν + λ)⁻¹ f‖² ≤ (1 + 4s/λ) Q^ν_s(f) ≤ (1 + 4s/λ) Hf`,
and `s ↓ 0`). -/
@[blueprint "lem:ht-sharp-resolvent"
  (statement := /-- Let $\nu\in\calP(Z)$ and $f\in L^2(P_X)$ with $Q^\nu_s(f)\le H_f$ for all
    $s>0$ (for $f=K_\nu^{1/2}\tilde h$ one may take $H_f=\|\tilde h\|^2$). Then for every
    $\lambda>0$, $\|(K_\nu+\lambda)^{-1}f\|^2\le\frac{H_f}{4\lambda}$. (With
    $z:=(K_\nu+\lambda)^{-1}(K_\nu+s)^{-1}f$ one has $(K_\nu+\lambda)^{-1}f=(K_\nu+s)z$ and
    $Q^\nu_s(f)=\langle(K_\nu+s)(K_\nu+\lambda)^2z,z\rangle$, so
    Lemma~\ref{lem:ht-sos-resolvent} gives $4\lambda\|(K_\nu+\lambda)^{-1}f\|^2
    \le(1+4s/\lambda)Q^\nu_s(f)\le(1+4s/\lambda)H_f$ for every $s>0$; let $s\downarrow0$.) -/)]
theorem norm_sq_kernelResolvent_le_of_Qlam_le {Hf : ℝ}
    (hH : ∀ s, 0 < s → Qlam Φ' P ν' s f ≤ Hf) :
    ‖kernelResolvent Φ' P ν' lam f‖ ^ 2 ≤ Hf / (4 * lam) := by
  set K := kernelOp Φ' P ν' with hK_def
  have hK := kernelOp_isPositive Φ' P ν'
  have hsym : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫ := hK.inner_left_eq_inner_right
  /-- Step 1: for every `s > 0`, `4λ‖(K + λ)⁻¹ f‖² ≤ (1 + 4s/λ) Q_s(f)`. -/
  have key : ∀ s, 0 < s → 4 * lam * ‖kernelResolvent Φ' P ν' lam f‖ ^ 2 ≤
      (1 + 4 * s / lam) * Qlam Φ' P ν' s f := by
    intro s hs
    set y := kernelResolvent Φ' P ν' s f with hy
    set z := kernelResolvent Φ' P ν' lam y with hz
    have hfy : K y + s • y = f := kernelOp_kernelResolvent_add_smul Φ' P ν' s hs f
    have hyz : K z + lam • z = y := kernelOp_kernelResolvent_add_smul Φ' P ν' lam hlam y
    have hf' : f = K (K z) + (lam + s) • K z + (s * lam) • z := by
      rw [← hfy, ← hyz, map_add, map_smul]
      module
    have hR : kernelResolvent Φ' P ν' lam f = K z + s • z := by
      have h := kernelResolvent_kernelOp_add_smul Φ' P ν' lam hlam (K z + s • z)
      rw [kernelOp_add_smul_apply] at h
      have e : K (K z + s • z) + lam • (K z + s • z) = f := by
        rw [hf', map_add, map_smul]
        module
      rw [e] at h
      exact h
    have hQ : Qlam Φ' P ν' s f = ⟪K (K (K z)), z⟫ + (2 * lam + s) * ⟪K (K z), z⟫ +
        (lam ^ 2 + 2 * lam * s) * ⟪K z, z⟫ + s * lam ^ 2 * ‖z‖ ^ 2 := by
      have e1 : ⟪K (K (K z)), z⟫ = ⟪K (K z), K z⟫ := hsym _ _
      have e2 : ⟪K (K z), z⟫ = ⟪K z, K z⟫ := hsym _ _
      rw [e1, e2]
      unfold Qlam
      rw [← hy, ← hyz]
      conv_lhs => rw [hf']
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [e2, real_inner_comm z (K z)]
      simp only [real_inner_self_eq_norm_sq]
      ring
    rw [hR, hQ]
    exact four_mul_norm_sq_le_of_isPositive hK hlam hs.le z
  /-- Step 2: let `s ↓ 0`. -/
  have hH0 : 0 ≤ Hf := (Qlam_nonneg Φ' P ν' hlam f).trans (hH lam hlam)
  have h4 : 4 * lam * ‖kernelResolvent Φ' P ν' lam f‖ ^ 2 ≤ Hf := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set s := ε * lam / (4 * (Hf + 1)) with hs_def
    have hs : 0 < s := by positivity
    have h1 := (key s hs).trans (mul_le_mul_of_nonneg_left (hH s hs) (by positivity))
    have e : 4 * s / lam = ε / (Hf + 1) := by
      rw [hs_def]
      field_simp
    have h2 : ε / (Hf + 1) * Hf ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc 4 * lam * ‖kernelResolvent Φ' P ν' lam f‖ ^ 2 ≤ (1 + 4 * s / lam) * Hf := h1
      _ = Hf + ε / (Hf + 1) * Hf := by rw [e]; ring
      _ ≤ Hf + ε := by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

end H1Abstract

section H1

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] {Hf : ℝ}
  (hH : ∀ s, 0 < s → Qlam Φ' P ν' s f ≤ Hf)
include hlam hH

/-- **`prop:ht-H1` (a).** If `Q^∞_s(f) ≤ Hf` for all `s > 0` (for the sign network and
`f ∈ H¹(−1,1)`, `Hf = ‖f‖²_{ℋ_∞}`), then `‖h_λ‖² ≤ Hf/(4λ)` for `h_λ = (K_∞ + λ)⁻¹ f` and
`Q^{ν₀}_λ(f) ≤ Hf (1 + δ/(2λ))²`, `δ = ‖K_{ν₀} − K_∞‖`. -/
@[blueprint "prop:ht-H1-a"
  (statement := /-- Let $\nu_0$, $\delta=\|K_{\nu_0}-K_\infty\|$ be as in
    Theorem~\ref{thm:ht-double-limit-a} and let $f\in L^2(P_X)$ satisfy
    $Q^{(\infty)}_s(f)\le H_f$ for all $s>0$ (for the sign network and $f\in H^1(-1,1)$,
    $H_f=\|f\|^2_{\calH_\infty}$ by the Sobolev characterization of the limit RKHS); put
    $h_\lambda:=(K_\infty+\lambda)^{-1}f$. Then $\|h_\lambda\|\le\frac{\sqrt{H_f}}{2\sqrt\lambda}$
    and
    \[
      Q^{\nu_0}_\lambda(f)\le H_f\Bigl(1+\frac\delta{2\lambda}\Bigr)^2 .
    \]
    (Lemma~\ref{lem:ht-sharp-resolvent}; the resolvent identity gives
    $Q^{\nu_0}_\lambda(f)-Q^{(\infty)}_\lambda(f)=\langle(K_{\nu_0}+\lambda)^{-1}f,
    (K_\infty-K_{\nu_0})h_\lambda\rangle\le\sqrt{Q^{\nu_0}_\lambda(f)/\lambda}\;\delta\,
    \frac{\sqrt{H_f}}{2\sqrt\lambda}$, and $x\le A+c\sqrt{Ax}$ implies
    $\sqrt x\le(1+c)\sqrt A$.) -/)]
theorem H1_Qlam_le :
    ‖kernelResolvent Φ' P ν' lam f‖ ^ 2 ≤ Hf / (4 * lam) ∧
      Qlam Φ P ν₀ lam f ≤ Hf * (1 + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / (2 * lam)) ^ 2 := by
  set δ := ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ with hδ_def
  set h := kernelResolvent Φ' P ν' lam f with hh_def
  have hh : ‖h‖ ^ 2 ≤ Hf / (4 * lam) := norm_sq_kernelResolvent_le_of_Qlam_le P f Φ' ν' hlam hH
  refine ⟨hh, ?_⟩
  have hH0 : 0 ≤ Hf := (Qlam_nonneg Φ' P ν' hlam f).trans (hH lam hlam)
  have hQ0 : 0 ≤ Qlam Φ P ν₀ lam f := Qlam_nonneg Φ P ν₀ hlam f
  have hQinf : Qlam Φ' P ν' lam f ≤ Hf := hH lam hlam
  have hR0 : ‖kernelResolvent Φ P ν₀ lam f‖ ^ 2 ≤ lam⁻¹ * Qlam Φ P ν₀ lam f := by
    have hQ := Qlam_eq_inner_add Φ P ν₀ hlam f
    have hpos := inner_kernelOp_nonneg Φ P ν₀ (kernelResolvent Φ P ν₀ lam f)
    rw [le_inv_mul_iff₀ hlam]
    linarith
  /-- Step 1: the resolvent identity,
  `Q^{ν₀}_λ − Q^∞_λ = ⟪(K_{ν₀} + λ)⁻¹ f, (K_∞ − K_{ν₀}) h_λ⟫`. -/
  have hdiff : Qlam Φ P ν₀ lam f - Qlam Φ' P ν' lam f =
      ⟪kernelResolvent Φ P ν₀ lam f, (kernelOp Φ' P ν' - kernelOp Φ P ν₀) h⟫ := by
    unfold Qlam
    rw [← inner_sub_right, ← sub_apply, kernelResolvent_sub_eq Φ P ν₀ Φ' ν' hlam,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← inner_kernelResolvent_symm P Φ ν₀ hlam]
  have hbound : |Qlam Φ P ν₀ lam f - Qlam Φ' P ν' lam f| ≤
      ‖kernelResolvent Φ P ν₀ lam f‖ * (δ * ‖h‖) := by
    rw [hdiff]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ‖(kernelOp Φ' P ν' - kernelOp Φ P ν₀) h‖ ≤ ‖kernelOp Φ' P ν' - kernelOp Φ P ν₀‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = δ * ‖h‖ := by rw [hδ_def, norm_sub_rev]
  /-- Step 2: with `x = √Q^{ν₀}_λ`, `a = √Hf`, `c = δ/(2λ)`: `x² ≤ a² + c a x`, hence
  `x ≤ (1 + c) a`. -/
  set x := √(Qlam Φ P ν₀ lam f) with hx_def
  set a := √Hf with ha_def
  set c := δ / (2 * lam) with hc_def
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have hx2 : x ^ 2 = Qlam Φ P ν₀ lam f := Real.sq_sqrt hQ0
  have ha2 : a ^ 2 = Hf := Real.sq_sqrt hH0
  have hsq : (Qlam Φ P ν₀ lam f - Qlam Φ' P ν' lam f) ^ 2 ≤ (c * a * x) ^ 2 := by
    have h1 : (Qlam Φ P ν₀ lam f - Qlam Φ' P ν' lam f) ^ 2 ≤
        (‖kernelResolvent Φ P ν₀ lam f‖ * (δ * ‖h‖)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have e1 : (‖kernelResolvent Φ P ν₀ lam f‖ * (δ * ‖h‖)) ^ 2 =
        ‖kernelResolvent Φ P ν₀ lam f‖ ^ 2 * δ ^ 2 * ‖h‖ ^ 2 := by ring
    have e : (c * a * x) ^ 2 = (lam⁻¹ * Qlam Φ P ν₀ lam f) * δ ^ 2 * (Hf / (4 * lam)) := by
      rw [mul_pow, mul_pow, hx2, ha2, hc_def, div_pow]
      field_simp
      ring
    rw [e1] at h1
    rw [e]
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg _
    have h2 := mul_le_mul hR0 hh (sq_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h2 hδ2]
  have hlin : Qlam Φ P ν₀ lam f - Qlam Φ' P ν' lam f ≤ c * a * x :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hxax : x ^ 2 ≤ a ^ 2 + c * a * x := by rw [hx2, ha2]; linarith
  have hxle : x ≤ (1 + c) * a := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hxpos, mul_le_mul_of_nonneg_left hcon.le ha0,
      mul_nonneg hc0 (sq_nonneg a)]
  calc Qlam Φ P ν₀ lam f = x ^ 2 := hx2.symm
    _ ≤ ((1 + c) * a) ^ 2 := pow_le_pow_left₀ hx0 hxle 2
    _ = Hf * (1 + c) ^ 2 := by rw [mul_pow, ha2]; ring

variable (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hβ hρ hmin

/-- **`prop:ht-H1` (b), realization and hidden marginal, unconditionally.**
`‖F_{ρ*} − f‖² ≤ λ Q^{ν₀}_λ(f)`, `‖F_{ρ*} − f‖ ≤ √Hf (√λ + δ/(2√λ))`,
`KL(ν*‖ν₀) + KL(ν₀‖ν*) ≤ (κ/2) Q^{ν₀}_λ(f)` and `‖m*‖²_{L²(ν*)} ≤ Q^{ν₀}_λ(f)`. -/
@[blueprint "prop:ht-H1-b"
  (statement := /-- \emph{(Realization and hidden marginal, unconditionally.)} Under the
    hypotheses of Proposition~\ref{prop:ht-H1-a}, for the minimizer $\rho^*$ for
    $(\lambda,\beta,\nu_0)$,
    \[
      \|F_{\rho^*}-f\|\le\sqrt{\lambda Q^{\nu_0}_\lambda(f)}
      \le\sqrt{H_f}\Bigl(\sqrt\lambda+\frac\delta{2\sqrt\lambda}\Bigr),\qquad
      \KL(\nu^*\|\nu_0)+\KL(\nu_0\|\nu^*)\le\frac\kappa2Q^{\nu_0}_\lambda(f),\qquad
      \|m^*\|^2_{L^2(\nu^*)}\le Q^{\nu_0}_\lambda(f).
    \]
    Hence $F_{\rho^*_L}\to f$ in $L^2(P_X)$ along $\lambda_L\to0$, $\delta_L^2/\lambda_L\to0$
    for every $\beta$, and the symmetric relative entropy tends to zero if moreover
    $\kappa_L\to0$. (Proposition~\ref{prop:energy-no-R-c},
    Lemma~\ref{lem:ht-pythagoras-consequences} with $u=\Rlam{\nu_0}f$, and (a).) -/)]
theorem H1_realization :
    ‖residualLp Φ P f ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f ∧
      ‖residualLp Φ P f ρ‖ ≤
        √Hf * (√lam + ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ / (2 * √lam)) ∧
      (klDiv (hiddenMarginal ρ) ν₀).toReal + (klDiv ν₀ (hiddenMarginal ρ)).toReal ≤
        lam / β / 2 * Qlam Φ P ν₀ lam f ∧
      ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ Qlam Φ P ν₀ lam f := by
  set δ := ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ with hδ_def
  obtain ⟨hr, -, -, hm, -⟩ := energy_consequences_no_R Φ P f ν₀ hlam hβ ρ hmin hρ
  have hQ := (H1_Qlam_le Φ P f ν₀ hlam Φ' ν' hH).2
  have hH0 : 0 ≤ Hf := (Qlam_nonneg Φ' P ν' hlam f).trans (hH lam hlam)
  refine ⟨hr, ?_, ?_, hm⟩
  · /-- `λ(1 + δ/(2λ))² = (√λ + δ/(2√λ))²`. -/
    have hs : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
    have hs0 : 0 < √lam := Real.sqrt_pos.mpr hlam
    have e : √lam * (1 + δ / (2 * lam)) = √lam + δ / (2 * √lam) := by
      have e' : δ / (2 * √lam) = √lam * (δ / (2 * lam)) := by
        rw [eq_comm, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (2 * δ) * hs
      rw [mul_add, mul_one, e']
    have h1 : ‖residualLp Φ P f ρ‖ ^ 2 ≤ (√Hf * (√lam + δ / (2 * √lam))) ^ 2 := by
      rw [← e, mul_pow, mul_pow, Real.sq_sqrt hH0, Real.sq_sqrt hlam.le]
      calc ‖residualLp Φ P f ρ‖ ^ 2 ≤ lam * Qlam Φ P ν₀ lam f := hr
        _ ≤ lam * (Hf * (1 + δ / (2 * lam)) ^ 2) := mul_le_mul_of_nonneg_left hQ hlam.le
        _ = Hf * (lam * (1 + δ / (2 * lam)) ^ 2) := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  · have h := (pythagoras_consequences_general Φ P f ν₀ hlam hβ ρ hρ hmin
      (tikhonovSolution Φ P ν₀ lam f)).2.1
    rwa [← Qlam_eq_tikhonov Φ P ν₀ hlam f] at h

/-- **`prop:ht-H1` (c), the amplitude in the high-temperature regime.** With
`h_λ = (K_∞ + λ)⁻¹ f` and `R^∞_λ f = S*h_λ`,
`‖m* − R^∞_λ f‖²_{L²(ν*)} ≤ (Hf/(4λ))[δ²/λ + √(κ Q^{ν₀}_λ(f))]`. -/
@[blueprint "prop:ht-H1-c"
  (statement := /-- \emph{(Amplitude, high-temperature regime.)} Under the hypotheses of
    Proposition~\ref{prop:ht-H1-a}, with $R^{(\infty)}_\lambda f=S^*h_\lambda$,
    \[
      \|m^*-R^{(\infty)}_\lambda f\|^2_{L^2(\nu^*)}
      \le\frac{H_f}{4\lambda}\Bigl[\frac{\delta^2}\lambda+\sqrt{\kappa\,Q^{\nu_0}_\lambda(f)}\Bigr],
    \]
    so that $\|m^*_L-R^{(\infty)}_{\lambda_L}f\|_{L^2(\nu^*_L)}\to0$ whenever
    $\delta_L/\lambda_L\to0$ and $\sqrt{\kappa_L}/\lambda_L\to0$. (Lemma~\ref{lem:ht-master}
    with $h=h_\lambda$: $(K_{\nu_0}+\lambda)h_\lambda-f=(K_{\nu_0}-K_\infty)h_\lambda$ has norm at
    most $\delta\|h_\lambda\|$; then (a).) -/)]
theorem H1_amplitude :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
        synthesisAdjoint Φ P (hiddenMarginal ρ) (kernelResolvent Φ' P ν' lam f)‖ ^ 2 ≤
      Hf / (4 * lam) * (‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ ^ 2 / lam +
        √(lam / β * Qlam Φ P ν₀ lam f)) := by
  set δ := ‖kernelOp Φ P ν₀ - kernelOp Φ' P ν'‖ with hδ_def
  set h := kernelResolvent Φ' P ν' lam f with hh_def
  have hh : ‖h‖ ^ 2 ≤ Hf / (4 * lam) := (H1_Qlam_le Φ P f ν₀ hlam Φ' ν' hH).1
  have hm := master_inequality Φ P f ν₀ hlam hβ ρ hρ hmin h
  have hTV := (massNorm_hiddenMarginal_sub_le_sqrt_Qlam Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hres : kernelOp Φ P ν₀ h + lam • h - f = (kernelOp Φ P ν₀ - kernelOp Φ' P ν') h := by
    have := kernelOp_kernelResolvent_add_smul Φ' P ν' lam hlam f
    rw [← hh_def] at this
    rw [← this, sub_apply]
    abel
  have hres2 : ‖kernelOp Φ P ν₀ h + lam • h - f‖ ^ 2 ≤ δ ^ 2 * ‖h‖ ^ 2 := by
    rw [hres, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have hne : lam ≠ 0 := hlam.ne'
  calc ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ -
        synthesisAdjoint Φ P (hiddenMarginal ρ) h‖ ^ 2 ≤
      lam⁻¹ * ‖kernelOp Φ P ν₀ h + lam • h - f‖ ^ 2 +
        ‖h‖ ^ 2 * ((hiddenMarginal ρ).toSignedMeasure - ν₀.toSignedMeasure).massNorm := hm
    _ ≤ lam⁻¹ * (δ ^ 2 * ‖h‖ ^ 2) + ‖h‖ ^ 2 * √(lam / β * Qlam Φ P ν₀ lam f) :=
      add_le_add (mul_le_mul_of_nonneg_left hres2 (by positivity))
        (mul_le_mul_of_nonneg_left hTV (sq_nonneg _))
    _ = ‖h‖ ^ 2 * (δ ^ 2 / lam + √(lam / β * Qlam Φ P ν₀ lam f)) := by
      field_simp
    _ ≤ Hf / (4 * lam) * (δ ^ 2 / lam + √(lam / β * Qlam Φ P ν₀ lam f)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)

end H1

section H1Schedule

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (Φ' : Feature X Z') (ν' : Measure Z') [IsProbabilityMeasure ν'] {Hf : ℝ}
  (hH : ∀ s, 0 < s → Qlam Φ' P ν' s f ≤ Hf)
  (ν : ℕ → Measure Z) [∀ L, IsProbabilityMeasure (ν L)] (lam β : ℕ → ℝ)
  (hlam : ∀ L, 0 < lam L) (hβ : ∀ L, 0 < β L)
  (ρ : ℕ → Measure (ℝ × Z)) [∀ L, IsProbabilityMeasure (ρ L)]
  (hρ : ∀ L, klDiv (ρ L) (gibbsRef (lam L) (β L) (ν L)) ≠ ⊤)
  (hmin : ∀ L, ∀ ρ' ∈ Domain (lam L) (β L) (ν L),
    freeEnergy Φ P f (lam L) (β L) (ν L) (ρ L) ≤ freeEnergy Φ P f (lam L) (β L) (ν L) ρ')
include hH hlam hβ hρ hmin

/-- **`prop:ht-H1` (b), the schedule.** If `λ_L → 0` and `δ_L²/λ_L → 0` then `F_{ρ*_L} → f`
in `L²(P_X)` (for every `β_L`); if moreover `κ_L (1 + δ_L/(2λ_L))² → 0` (for instance
`κ_L → 0` with `δ_L/λ_L` bounded) then `KL(ν*_L‖ν_L) + KL(ν_L‖ν*_L) → 0`.  (The paper states the
second conclusion under `κ_L → 0` alone; the available bound
`(κ_L/2) Q^{ν_L}_{λ_L}(f) ≤ (κ_L/2) Hf (1 + δ_L/(2λ_L))²` needs the boundedness of `δ_L/λ_L`,
which `δ_L²/λ_L → 0` does not provide.) -/
@[blueprint "prop:ht-H1-b-schedule"
  (statement := /-- Under the hypotheses of Proposition~\ref{prop:ht-H1-b}, along a sequence
    $(\nu_L,\lambda_L,\beta_L)$ with $\lambda_L\to0$ and $\delta_L^2/\lambda_L\to0$,
    $F_{\rho^*_L}\to f$ in $L^2(P_X)$ for every choice of $\beta_L$; if moreover
    $\kappa_L(1+\delta_L/(2\lambda_L))^2\to0$ (e.g.\ $\kappa_L\to0$ with $\delta_L/\lambda_L$
    bounded) then $\KL(\nu^*_L\|\nu_L)+\KL(\nu_L\|\nu^*_L)\to0$. -/)]
theorem H1_schedule_realization
    (hlam0 : Tendsto lam atTop (𝓝 0))
    (hδlam : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ ^ 2 / lam L) atTop (𝓝 0)) :
    Tendsto (fun L => ‖residualLp Φ P f (ρ L)‖) atTop (𝓝 0) ∧
      (Tendsto (fun L => lam L / β L *
          (1 + ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ / (2 * lam L)) ^ 2) atTop (𝓝 0) →
        Tendsto (fun L => (klDiv (hiddenMarginal (ρ L)) (ν L)).toReal +
          (klDiv (ν L) (hiddenMarginal (ρ L))).toReal) atTop (𝓝 0)) := by
  constructor
  · /-- `‖r*_L‖ ≤ √Hf (√λ_L + √(δ_L²/λ_L)/2) → 0`. -/
    have hb : ∀ L, ‖residualLp Φ P f (ρ L)‖ ≤ √Hf * (√(lam L) +
        √(‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ ^ 2 / lam L) / 2) := by
      intro L
      have h := (H1_realization Φ P f (ν L) (hlam L) (hβ L) Φ' ν' hH (ρ L) (hρ L) (hmin L)).2.1
      have e : √(‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ ^ 2 / lam L) / 2 =
          ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ / (2 * √(lam L)) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        field_simp
      rw [e]
      exact h
    refine squeeze_zero (fun L => norm_nonneg _) hb ?_
    have h1 : Tendsto (fun L => √Hf * (√(lam L) +
        √(‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ ^ 2 / lam L) / 2)) atTop
        (𝓝 (√Hf * (√0 + √0 / 2))) :=
      tendsto_const_nhds.mul (hlam0.sqrt.add (hδlam.sqrt.div_const 2))
    simpa using h1
  · intro hκ
    refine squeeze_zero (g := fun L => lam L / β L / 2 * Qlam Φ P (ν L) (lam L) f)
      (fun L => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun L => ?_) ?_
    · exact (H1_realization Φ P f (ν L) (hlam L) (hβ L) Φ' ν' hH (ρ L) (hρ L) (hmin L)).2.2.1
    · have hκ0 : ∀ L, 0 ≤ lam L / β L / 2 := fun L => by
        have := hlam L
        have := hβ L
        positivity
      refine squeeze_zero (g := fun L => lam L / β L / 2 *
          (Hf * (1 + ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ / (2 * lam L)) ^ 2))
        (fun L => mul_nonneg (hκ0 L) (Qlam_nonneg Φ P (ν L) (hlam L) f)) (fun L => ?_) ?_
      · exact mul_le_mul_of_nonneg_left (H1_Qlam_le Φ P f (ν L) (hlam L) Φ' ν' hH).2 (hκ0 L)
      · have := (hκ.const_mul Hf).div_const 2
        simp only [mul_zero, zero_div] at this
        refine this.congr fun L => ?_
        ring

/-- **`prop:ht-H1` (c), the schedule.** If `δ_L/λ_L → 0` and `√κ_L/λ_L → 0` (the
high-temperature regime `λ_L β_L → ∞`), then `‖m*_L − R^∞_{λ_L} f‖_{L²(ν*_L)} → 0`. -/
@[blueprint "prop:ht-H1-c-schedule"
  (statement := /-- Under the hypotheses of Proposition~\ref{prop:ht-H1-c}, along a sequence
    with $\delta_L/\lambda_L\to0$ and $\sqrt{\kappa_L}/\lambda_L=(\lambda_L\beta_L)^{-1/2}\to0$,
    $\|m^*_L-R^{(\infty)}_{\lambda_L}f\|_{L^2(\nu^*_L)}\to0$
    (\eqref{eq:ht-H1-amplitude} with $Q^{\nu_L}_{\lambda_L}(f)\le H_f(1+\delta_L/(2\lambda_L))^2$
    bounded). -/)]
theorem H1_schedule_amplitude
    (hδlam : Tendsto (fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ / lam L) atTop (𝓝 0))
    (hκlam : Tendsto (fun L => √(lam L / β L) / lam L) atTop (𝓝 0)) :
    Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
      synthesisAdjoint Φ P (hiddenMarginal (ρ L)) (kernelResolvent Φ' P ν' (lam L) f)‖)
      atTop (𝓝 0) := by
  set δ : ℕ → ℝ := fun L => ‖kernelOp Φ P (ν L) - kernelOp Φ' P ν'‖ with hδ_def
  have hH0 : 0 ≤ Hf := (Qlam_nonneg Φ' P ν' (hlam 0) f).trans (hH _ (hlam 0))
  /-- The bound `(Hf/4)(δ/λ)² + (Hf√Hf/4)(√κ/λ)(1 + δ/(2λ))`, which tends to zero. -/
  set bnd : ℕ → ℝ := fun L => Hf / 4 * (δ L / lam L) ^ 2 +
    Hf * √Hf / 4 * (√(lam L / β L) / lam L) * (1 + δ L / lam L / 2) with hbnd_def
  have hle : ∀ L, ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
      synthesisAdjoint Φ P (hiddenMarginal (ρ L)) (kernelResolvent Φ' P ν' (lam L) f)‖ ^ 2 ≤
      bnd L := by
    intro L
    have h := H1_amplitude Φ P f (ν L) (hlam L) (hβ L) Φ' ν' hH (ρ L) (hρ L) (hmin L)
    have hQ := (H1_Qlam_le Φ P f (ν L) (hlam L) Φ' ν' hH).2
    have hl := hlam L
    have hb := hβ L
    have hne : lam L ≠ 0 := hl.ne'
    have hc0 : 0 ≤ 1 + δ L / (2 * lam L) := by positivity
    have hsq : √(lam L / β L * Qlam Φ P (ν L) (lam L) f) ≤
        √(lam L / β L) * √Hf * (1 + δ L / (2 * lam L)) := by
      calc √(lam L / β L * Qlam Φ P (ν L) (lam L) f) ≤
          √(lam L / β L * (Hf * (1 + δ L / (2 * lam L)) ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))
        _ = √(lam L / β L) * √Hf * (1 + δ L / (2 * lam L)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hH0, Real.sqrt_sq hc0, mul_assoc]
    refine h.trans ?_
    have e1 : Hf / (4 * lam L) * (δ L ^ 2 / lam L) = Hf / 4 * (δ L / lam L) ^ 2 := by
      field_simp
    have e2 : Hf / (4 * lam L) * (√(lam L / β L) * √Hf * (1 + δ L / (2 * lam L))) =
        Hf * √Hf / 4 * (√(lam L / β L) / lam L) * (1 + δ L / lam L / 2) := by
      field_simp
    calc Hf / (4 * lam L) * (δ L ^ 2 / lam L + √(lam L / β L * Qlam Φ P (ν L) (lam L) f)) =
        Hf / (4 * lam L) * (δ L ^ 2 / lam L) +
          Hf / (4 * lam L) * √(lam L / β L * Qlam Φ P (ν L) (lam L) f) := by ring
      _ ≤ Hf / (4 * lam L) * (δ L ^ 2 / lam L) +
          Hf / (4 * lam L) * (√(lam L / β L) * √Hf * (1 + δ L / (2 * lam L))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = bnd L := by rw [e1, e2]
  have hbnd : Tendsto bnd atTop (𝓝 (Hf / 4 * 0 ^ 2 + Hf * √Hf / 4 * 0 * (1 + 0 / 2))) :=
    ((hδlam.pow 2).const_mul _).add
      ((hκlam.const_mul _).mul (tendsto_const_nhds.add (hδlam.div_const 2)))
  have hsq : Tendsto (fun L => ‖meanAmpLp Φ P f (lam L) (hiddenMarginal (ρ L)) (ρ L) -
      synthesisAdjoint Φ P (hiddenMarginal (ρ L)) (kernelResolvent Φ' P ν' (lam L) f)‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun L => sq_nonneg _) hle (by simpa using hbnd)
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end H1Schedule

end LeanTends2Ridgelet
