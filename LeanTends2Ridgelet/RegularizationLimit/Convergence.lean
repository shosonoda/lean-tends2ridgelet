import Mathlib
import Architect
import LeanTends2Ridgelet.RegularizationLimit.Energy
import LeanTends2Ridgelet.ToMathlib.SignedMeasureIntegral
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# Convergence to the canonical ridgelet transform

Section 6.3 of the paper (`thm:m4-weak`, `lem:density-transfer`, `thm:m4-strong`,
`cor:m4-little-o`): along a schedule `λ_n → 0`, `κ_n = λ_n/β_n → 0` with minimizers `ρ_n^*` of
the free energy for `(λ_n, β_n)`, the conditional mean amplitudes `m_n^* = −s_n^*/λ_n`
converge to the canonical ridgelet transform `u₀† = S_{ν₀}† f` of the representable target
`f`, in the following senses:

* `thm:m4-weak` (a): `KL(ν_n^*‖ν₀) → 0`, `‖ν_n^* − ν₀‖_TV → 0` (Pinsker), `ν_n^* ⇀ ν₀`,
  `‖F_{ρ_n^*} − f‖ → 0` and `‖m_n^*‖_{L²(ν_n^*)} ≤ ‖u₀†‖`;
* `lem:density-transfer`: with `w_n = dν_n^*/dν₀ = e^{κ_n m_n^{*2}/2}/Z̃_n`, `Z̃_n → 1`,
  `‖m_n^*‖²_{L²(ν₀)} ≤ Z̃_n ‖m_n^*‖²_{L²(ν_n^*)}` and `∫ |m_n^*| |w_n − 1| dν₀ → 0`, so that
  `F_{ρ_n^*}` and `S_{ν₀} m_n^*` are uniformly close;
* `thm:m4-strong`: `m_n^* → u₀†` in `L²(ν₀)`, `‖m_n^*‖_{L²(ν₀)} → ‖u₀†‖`,
  `‖m_n^*‖_{L²(ν_n^*)} → ‖u₀†‖`, `S_{ν₀} m_n^* → f`, and total variation convergence
  `‖Πρ_n^* − u₀† ν₀‖_ℳ → 0` of the coefficient measures; hence (`thm:m4-weak` (b)) the weak
  convergence `Πρ_n^* ⇀ u₀† ν₀`;
* `cor:m4-little-o`: `L(ρ_n^*) = o(λ_n)` and `KL(ν_n^*‖ν₀) + KL(ν₀‖ν_n^*) = o(κ_n)`.

## The compactness-free route

The paper proves `thm:m4-weak` (b) first, by tightness and Prokhorov's theorem for the
coefficient measures together with the lower semicontinuity of the quadratic functional `I`,
and then `thm:m4-strong` by weak sequential compactness of bounded sets in the Hilbert space
`L²(ν₀)`. The formalization follows the paper's remark that `thm:m4-strong` (c) gives "a
second proof of `thm:m4-weak` (b)" and proves the strong convergence first, without any
compactness argument: the only ingredient beyond `lem:density-transfer` is that
`u₀† ∈ closure (ran S_{ν₀}*)` (`lem:minimum-norm-representer` (3)), which gives
`⟪m_n^*, u₀†⟫_{L²(ν₀)} → ‖u₀†‖²` by an `ε/3` argument (for `u₀† ≈ S_{ν₀}* g`,
`⟪m_n^*, S_{ν₀}* g⟫ = ⟪S_{ν₀} m_n^*, g⟫ → ⟪f, g⟫ = ⟪u₀†, S_{ν₀}* g⟫`, and `(m_n^*)` is bounded
in `L²(ν₀)`). Together with `limsup ‖m_n^*‖_{L²(ν₀)} ≤ ‖u₀†‖` this gives
`‖m_n^* − u₀†‖² = ‖m_n^*‖² − 2⟪m_n^*, u₀†⟫ + ‖u₀†‖² → 0`. Consequently no topological
assumption on `Z` is needed, except for the statements about bounded continuous test
functions (`[TopologicalSpace Z] [OpensMeasurableSpace Z]`); the paper's quadratic functional
`I(γ, ν)` and the Prokhorov route are not needed.

The proof of `lem:density-transfer` (3) is the paper's truncation argument, in the form of a
pointwise inequality: for `T > 0`,
`|m| |w − 1| ≤ ε(T) |m| + (m²/T)(w + 1)` with `ε(T) = (1 − 1/Z̃) + (e^{κT²/2} − 1)`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Two auxiliary lemmas -/

/-- The `L²` norm of an a.e.-bounded function on a probability space is bounded by the bound. -/
theorem norm_Lp_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (g : Lp ℝ 2 μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, |(g : α → ℝ) x| ≤ C) : ‖g‖ ≤ C := by
  have h := Lp.norm_le_of_ae_bound (f := g) hC0 (hC.mono fun x hx => by rwa [Real.norm_eq_abs])
  have h1 : (measureUnivNNReal μ : ℝ) = 1 := by
    change ((μ Set.univ).toNNReal : ℝ) = 1
    rw [ENNReal.coe_toNNReal_eq_toReal, measure_univ, ENNReal.toReal_one]
  rw [h1] at h
  simpa using h

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- The integral of a bounded measurable function against `h μ` is bounded by
`C ∫ |h| dμ`. -/
theorem abs_integral_mul_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g h : α → ℝ} (hh : Integrable h μ) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x * h x ∂μ| ≤ C * ∫ x, |h x| ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hh.abs.const_mul C) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

section OneStep

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

variable {lam β : ℝ}
/-- `meanAmpLp` is the class of `meanAmpFun`. -/
theorem meanAmpLp_eq_toLp (ν : Measure Z) [IsFiniteMeasure ν] (ρ : Measure (ℝ × Z)) :
    meanAmpLp Φ P f lam ν ρ =
      (memLp_neg_analysis_div Φ P ν (residualLp Φ P f ρ)).toLp (meanAmpFun Φ P f lam ρ) := rfl

theorem coeFn_meanAmpLp' (ν : Measure Z) [IsFiniteMeasure ν] (ρ : Measure (ℝ × Z)) :
    (meanAmpLp Φ P f lam ν ρ : Z → ℝ) =ᵐ[ν] meanAmpFun Φ P f lam ρ :=
  MemLp.coeFn_toLp _

/-- `‖meanAmpLp‖²_{L²(ν)} = ∫ m² dν`. -/
theorem norm_sq_meanAmpLp' (ν : Measure Z) [IsFiniteMeasure ν] (ρ : Measure (ℝ × Z)) :
    ‖meanAmpLp Φ P f lam ν ρ‖ ^ 2 = ∫ z, meanAmpFun Φ P f lam ρ z ^ 2 ∂ν := by
  rw [norm_sq_meanAmpLp]
  congr 1
  funext z
  simp only [meanAmpFun, neg_div, neg_sq]

/-- `∫ |meanAmpFun| dν ≤ ‖meanAmpLp‖_{L²(ν)}` for a probability measure `ν`. -/
theorem integral_abs_meanAmpFun_le (ν : Measure Z) [IsProbabilityMeasure ν]
    (ρ : Measure (ℝ × Z)) :
    ∫ z, |meanAmpFun Φ P f lam ρ z| ∂ν ≤ ‖meanAmpLp Φ P f lam ν ρ‖ := by
  refine le_trans (le_of_eq ?_) (integral_abs_le_norm (meanAmpLp Φ P f lam ν ρ))
  exact integral_congr_ae ((coeFn_meanAmpLp' Φ P f (lam := lam) ν ρ).mono fun z hz => by
    simp only [hz])

variable (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')
include hlam hβ hρ hmin

/-- The uniform bound `|m*| ≤ ‖f‖/λ` (`thm:m1` (d)). -/
theorem abs_meanAmpFun_le : ∀ z, |meanAmpFun Φ P f lam ρ z| ≤ ‖f‖ / lam :=
  (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2.2.1

/-- **`thm:m4-energy` (d) restated.** `ν* = w ν₀`. -/
theorem hiddenMarginal_eq_withDensity_hiddenDensity (hf : Representable Φ P ν₀ f) :
    hiddenMarginal ρ =
      ν₀.withDensity fun z => ENNReal.ofReal (hiddenDensity Φ P f ν₀ lam β ρ z) :=
  (normalizing_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hf).1

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ρ] hρ hmin in
/-- `1 ≤ Z̃` and `1/Z̃ ≤ w ≤ e^{κ m²/2}` pointwise; in particular `w > 0`. -/
theorem hiddenDensity_bounds (hZ : 1 ≤ hiddenPartition Φ P f ν₀ lam β ρ) (z : Z) :
    1 / hiddenPartition Φ P f ν₀ lam β ρ ≤ hiddenDensity Φ P f ν₀ lam β ρ z ∧
      hiddenDensity Φ P f ν₀ lam β ρ z ≤ Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2) ∧
      0 < hiddenDensity Φ P f ν₀ lam β ρ z := by
  have hZpos : 0 < hiddenPartition Φ P f ν₀ lam β ρ := by linarith
  unfold hiddenDensity
  refine ⟨?_, ?_, by positivity⟩
  · exact div_le_div_of_nonneg_right (Real.one_le_exp (by positivity)) hZpos.le
  · exact div_le_self (Real.exp_pos _).le hZ

variable (hf : Representable Φ P ν₀ f)
include hf

/-- `1 ≤ Z̃ ≤ exp((κ/2)‖u₀†‖²)` (`thm:m4-energy` (d)). -/
theorem hiddenPartition_bounds :
    1 ≤ hiddenPartition Φ P f ν₀ lam β ρ ∧
      hiddenPartition Φ P f ν₀ lam β ρ ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) :=
  ⟨(normalizing_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hf).2.2.1,
    (normalizing_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hf).2.2.2⟩

/-- The bound `w ≤ e^{κ (‖f‖/λ)²/2}` (from `|m*| ≤ ‖f‖/λ`). -/
theorem hiddenDensity_le (z : Z) :
    hiddenDensity Φ P f ν₀ lam β ρ z ≤ Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) := by
  refine (hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ
    (hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf).1 z).2.1.trans ?_
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin z) 2

theorem hiddenDensity_pos (z : Z) : 0 < hiddenDensity Φ P f ν₀ lam β ρ z :=
  (hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ
    (hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf).1 z).2.2

theorem integrable_hiddenDensity_mul {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) : Integrable (fun z => hiddenDensity Φ P f ν₀ lam β ρ z * g z) ν₀ := by
  refine integrable_of_abs_le (μ := ν₀)
    ((measurable_hiddenDensity Φ P f ν₀ ρ).mul hg)
    (C := Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) * C) fun z => ?_
  rw [abs_mul, abs_of_pos (hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z)]
  exact mul_le_mul (hiddenDensity_le Φ P f ν₀ hlam hβ ρ hρ hmin hf z) (hC z) (abs_nonneg _)
    (Real.exp_pos _).le

/-- **Integration against the hidden marginal through its density.**
`∫ g dν* = ∫ w g dν₀` for every `g` (no integrability needed). -/
@[blueprint "lem:hidden-marginal-integral"
  (statement := /-- For every $g\colon Z\to\R$, $\int g\,\dd\nu^*=\int w\,g\,\dd\nu_0$, since
    $\nu^*=w\,\nu_0$. -/)]
theorem integral_hiddenMarginal_eq (g : Z → ℝ) :
    ∫ z, g z ∂hiddenMarginal ρ = ∫ z, hiddenDensity Φ P f ν₀ lam β ρ z * g z ∂ν₀ := by
  rw [hiddenMarginal_eq_withDensity_hiddenDensity Φ P f ν₀ hlam hβ ρ hρ hmin hf,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_hiddenDensity Φ P f ν₀ ρ).ennreal_ofReal
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z).le, smul_eq_mul]

/-- `‖m*‖²_{L²(ν*)} = ∫ w m*² dν₀`. -/
theorem norm_sq_meanAmpLp_hidden :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 =
      ∫ z, hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z ^ 2 ∂ν₀ := by
  rw [norm_sq_meanAmpLp', integral_hiddenMarginal_eq Φ P f ν₀ hlam hβ ρ hρ hmin hf]

/-- **`lem:density-transfer` (2), one step.**
`‖m*‖²_{L²(ν₀)} ≤ Z̃ ‖m*‖²_{L²(ν*)} ≤ exp((κ/2)‖u₀†‖²) ‖u₀†‖²`. -/
@[blueprint "lem:density-transfer-norm-step"
  (statement := /-- $w^{-1}=\tilde Z\exp(-\frac\kappa2m^{*2})\le\tilde Z$, so
    $\|m^*\|^2_{L^2(\nu_0)}=\int m^{*2}w^{-1}\dd\nu^*\le\tilde Z\|m^*\|^2_{L^2(\nu^*)}
    \le\exp(\frac\kappa2\|u_0^\dagger\|^2)\|u_0^\dagger\|^2$. -/)]
theorem norm_sq_meanAmpLp_ref_le :
    ‖meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 ≤
        hiddenPartition Φ P f ν₀ lam β ρ * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ∧
      ‖meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 ≤
        Real.exp (lam / β / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  obtain ⟨hZ1, hZ2⟩ := hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hZpos : 0 < hiddenPartition Φ P f ν₀ lam β ρ := by linarith
  set m := meanAmpFun Φ P f lam ρ with hm_def
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  set Zt := hiddenPartition Φ P f ν₀ lam β ρ with hZt_def
  have hm2 : Integrable (fun z => m z ^ 2) ν₀ :=
    integrable_of_abs_le (μ := ν₀)
      ((measurable_meanAmpFun Φ P f ρ).pow_const 2) (C := (‖f‖ / lam) ^ 2) fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin z) 2
  have hwm2 : Integrable (fun z => w z * m z ^ 2) ν₀ :=
    integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf
      ((measurable_meanAmpFun Φ P f ρ).pow_const 2) (C := (‖f‖ / lam) ^ 2) fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin z) 2
  /-- Step 1: `m² ≤ Z̃ w m²` pointwise, since `w ≥ 1/Z̃`. -/
  have h1 : ‖meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2 ≤
      Zt * ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 := by
    rw [norm_sq_meanAmpLp', norm_sq_meanAmpLp_hidden Φ P f ν₀ hlam hβ ρ hρ hmin hf,
      ← integral_const_mul]
    refine integral_mono hm2 (hwm2.const_mul _) fun z => ?_
    have hw := (hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ hZ1 z).1
    have : 1 ≤ Zt * w z := by
      rw [div_le_iff₀ hZpos, mul_comm] at hw
      exact hw
    simp only
    nlinarith [sq_nonneg (m z)]
  /-- Step 2: `‖m*‖²_{L²(ν*)} ≤ ‖u₀†‖²` (energy bound) and `Z̃ ≤ exp((κ/2)‖u₀†‖²)`. -/
  have h2 : ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
    have hchain := energy_chain_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hf
    have hK0 : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal := ENNReal.toReal_nonneg
    have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
    have hL0 : 0 ≤ 2 / lam * populationRisk Φ P f ρ := by rw [hL]; positivity
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * β / lam) hK0
    linarith
  refine ⟨h1, h1.trans ?_⟩
  exact mul_le_mul hZ2 h2 (sq_nonneg _) (Real.exp_pos _).le

/-- **The energy bound restated.** `‖m*‖_{L²(ν*)} ≤ ‖u₀†‖` (eq. (m4-weak-bounds)). -/
theorem norm_meanAmpLp_hidden_le :
    ‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ≤ ‖canonicalRidgelet Φ P ν₀ f‖ := by
  have hchain := energy_chain_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hK0 : 0 ≤ (klDiv (hiddenMarginal ρ) ν₀).toReal := ENNReal.toReal_nonneg
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hL0 : 0 ≤ 2 / lam * populationRisk Φ P f ρ := by rw [hL]; positivity
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * β / lam) hK0
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- **`lem:density-transfer` (3), the truncation estimate at one step.** For `T > 0`,
`∫ |m*| |w − 1| dν₀ ≤ ε(T) ∫ |m*| dν₀ + (1/T)(‖m*‖²_{L²(ν*)} + ‖m*‖²_{L²(ν₀)})` with
`ε(T) = (1 − 1/Z̃) + (e^{κT²/2} − 1)`, from the pointwise inequality
`|m| |w − 1| ≤ ε(T) |m| + (m²/T)(w + 1)`. -/
@[blueprint "lem:density-transfer-truncation"
  (statement := /-- For $T>0$ put $\epsilon(T):=(1-\tilde Z^{-1})+(e^{\kappa T^2/2}-1)$. Where
    $|m^*|\le T$ one has $\tilde Z^{-1}\le w\le e^{\kappa T^2/2}$, hence $|w-1|\le\epsilon(T)$;
    where $|m^*|>T$ one has $|w-1|\le w+1$ and $|m^*|\le m^{*2}/T$. Hence pointwise
    $|m^*||w-1|\le\epsilon(T)|m^*|+\frac{m^{*2}}T(w+1)$ and
    \[
      \int|m^*||w-1|\dd\nu_0\le\epsilon(T)\|m^*\|_{L^1(\nu_0)}
      +\frac1T\bigl(\|m^*\|^2_{L^2(\nu^*)}+\|m^*\|^2_{L^2(\nu_0)}\bigr).
    \] -/)]
theorem integral_abs_meanAmpFun_mul_abs_hiddenDensity_sub_one_le {T : ℝ} (hT : 0 < T) :
    ∫ z, |meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ ≤
      ((1 - 1 / hiddenPartition Φ P f ν₀ lam β ρ) + (Real.exp (lam / β / 2 * T ^ 2) - 1)) *
          ∫ z, |meanAmpFun Φ P f lam ρ z| ∂ν₀ +
        1 / T * (‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
          ‖meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2) := by
  obtain ⟨hZ1, -⟩ := hiddenPartition_bounds Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hZpos : 0 < hiddenPartition Φ P f ν₀ lam β ρ := by linarith
  set m := meanAmpFun Φ P f lam ρ with hm_def
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  set Zt := hiddenPartition Φ P f ν₀ lam β ρ with hZt_def
  set ε := (1 - 1 / Zt) + (Real.exp (lam / β / 2 * T ^ 2) - 1) with hε_def
  have hε0 : 0 ≤ ε := by
    have : 1 / Zt ≤ 1 := by rw [div_le_one hZpos]; exact hZ1
    have := Real.one_le_exp (by positivity : 0 ≤ lam / β / 2 * T ^ 2)
    linarith
  have hmb := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  have hmm := measurable_meanAmpFun Φ P f ρ (lam := lam)
  have hwm := measurable_hiddenDensity Φ P f ν₀ ρ (lam := lam) (β := β)
  have hm2b : ∀ z, |m z ^ 2| ≤ (‖f‖ / lam) ^ 2 := fun z => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmb z) 2
  have hm1 : Integrable (fun z => |m z|) ν₀ :=
    integrable_of_abs_le (μ := ν₀) hmm.abs fun z => by
      rw [abs_abs]; exact hmb z
  have hm2 : Integrable (fun z => m z ^ 2) ν₀ :=
    integrable_of_abs_le (μ := ν₀) (hmm.pow_const 2) hm2b
  have hwm2 : Integrable (fun z => w z * m z ^ 2) ν₀ :=
    integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf (hmm.pow_const 2) hm2b
  have hlhs : Integrable (fun z => |m z| * |w z - 1|) ν₀ :=
    integrable_of_abs_le (μ := ν₀) (hmm.abs.mul (hwm.sub_const 1).abs)
      (C := ‖f‖ / lam * (Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) + 1)) fun z => by
        rw [abs_mul, abs_abs, abs_abs]
        refine mul_le_mul (hmb z) ?_ (abs_nonneg _) (by positivity)
        have h1 := hiddenDensity_le Φ P f ν₀ hlam hβ ρ hρ hmin hf z
        have h2 := hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z
        rw [abs_le]; constructor <;> linarith
  /-- Step 1: the pointwise inequality. -/
  have hpt : ∀ z, |m z| * |w z - 1| ≤ ε * |m z| + 1 / T * (w z * m z ^ 2 + m z ^ 2) := by
    intro z
    obtain ⟨hw1, hw2, hw0⟩ := hiddenDensity_bounds Φ P f ν₀ hlam hβ ρ hZ1 z
    simp only [← hZt_def, ← hw_def, ← hm_def] at hw1 hw2 hw0
    by_cases hz : |m z| ≤ T
    · have hexp : Real.exp (lam / β / 2 * m z ^ 2) ≤ Real.exp (lam / β / 2 * T ^ 2) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      have hw' : |w z - 1| ≤ ε := by
        have h1 : 1 / Zt ≤ 1 := by rw [div_le_one hZpos]; exact hZ1
        have h2 := Real.one_le_exp (by positivity : 0 ≤ lam / β / 2 * T ^ 2)
        rw [abs_le]
        constructor <;> linarith
      have : |m z| * |w z - 1| ≤ ε * |m z| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
      have : 0 ≤ 1 / T * (w z * m z ^ 2 + m z ^ 2) := by positivity
      linarith
    · push Not at hz
      have hw' : |w z - 1| ≤ w z + 1 := by
        rw [abs_le]; constructor <;> linarith
      have hm' : |m z| ≤ 1 / T * m z ^ 2 := by
        rw [← sq_abs, one_div, ← div_eq_inv_mul, le_div_iff₀ hT]
        nlinarith [abs_nonneg (m z)]
      have : |m z| * |w z - 1| ≤ 1 / T * m z ^ 2 * (w z + 1) :=
        mul_le_mul hm' hw' (abs_nonneg _) (by positivity)
      have : 0 ≤ ε * |m z| := mul_nonneg hε0 (abs_nonneg _)
      nlinarith
  /-- Step 2: integrate. -/
  have hA : Integrable (fun z => ε * |m z|) ν₀ := hm1.const_mul ε
  have hB : Integrable (fun z => w z * m z ^ 2 + m z ^ 2) ν₀ := hwm2.add hm2
  have hB' : Integrable (fun z => 1 / T * (w z * m z ^ 2 + m z ^ 2)) ν₀ := hB.const_mul _
  calc ∫ z, |m z| * |w z - 1| ∂ν₀
      ≤ ∫ z, (ε * |m z| + 1 / T * (w z * m z ^ 2 + m z ^ 2)) ∂ν₀ :=
        integral_mono hlhs (hA.add hB') hpt
    _ = ε * ∫ z, |m z| ∂ν₀ + 1 / T * (‖meanAmpLp Φ P f lam (hiddenMarginal ρ) ρ‖ ^ 2 +
          ‖meanAmpLp Φ P f lam ν₀ ρ‖ ^ 2) := by
        rw [integral_add hA hB', integral_const_mul, integral_const_mul, integral_add hwm2 hm2,
          norm_sq_meanAmpLp_hidden Φ P f ν₀ hlam hβ ρ hρ hmin hf, norm_sq_meanAmpLp' Φ P f ν₀]

omit hf in
/-- `F_{ρ*} = S_{ν*} m*` pointwise (`thm:m1` (a) and `lem:kl-gaussian-conditional`). -/
theorem realization_eq_synthesisFun_meanAmpFun :
    realization Φ ρ = synthesisFun Φ (hiddenMarginal ρ) (meanAmpFun Φ P f lam ρ) := by
  have h := realization_gaussianConditional (hiddenMarginal ρ) hlam hβ Φ
    (measurable_meanAmpFun Φ P f ρ (lam := lam))
    (memLp_neg_analysis_div Φ P (hiddenMarginal ρ) (residualLp Φ P f ρ))
  have h2 := eq_gaussianConditional_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  change ρ = gaussianConditional lam β (hiddenMarginal ρ) (meanAmpFun Φ P f lam ρ) at h2
  rw [← h2] at h
  exact h

/-- **`lem:density-transfer` (3), the transfer of the realization.**
`sup_x |F_{ρ*}(x) − (S_{ν₀} m*)(x)| ≤ ∫ |m*| |w − 1| dν₀`. -/
@[blueprint "lem:density-transfer-realization"
  (statement := /-- $F_{\rho^*}=S_{\nu^*}m^*=\int m^*\varphi_z\,w\dd\nu_0$ and $|\varphi_z|\le1$
    give $\sup_x|F_{\rho^*}(x)-(S_{\nu_0}m^*)(x)|\le\int|m^*||w-1|\dd\nu_0$. -/)]
theorem abs_realization_sub_synthesisFun_le (x : X) :
    |realization Φ ρ x - synthesisFun Φ ν₀ (meanAmpFun Φ P f lam ρ) x| ≤
      ∫ z, |meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ := by
  set m := meanAmpFun Φ P f lam ρ with hm_def
  set w := hiddenDensity Φ P f ν₀ lam β ρ with hw_def
  have hmb := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  have hmm := measurable_meanAmpFun Φ P f ρ (lam := lam)
  have hwm := measurable_hiddenDensity Φ P f ν₀ ρ (lam := lam) (β := β)
  have hmΦ : ∀ z, |m z * Φ z x| ≤ ‖f‖ / lam := fun z => by
    rw [abs_mul]
    calc |m z| * |Φ z x| ≤ ‖f‖ / lam * 1 :=
          mul_le_mul (hmb z) (Φ.abs_apply_le_one z x) (abs_nonneg _) (by positivity)
      _ = ‖f‖ / lam := mul_one _
  have h1 : Integrable (fun z => m z * Φ z x) ν₀ :=
    integrable_of_abs_le (μ := ν₀) (hmm.mul (Φ.measurable_swap x)) hmΦ
  have h2 : Integrable (fun z => w z * (m z * Φ z x)) ν₀ :=
    integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf (hmm.mul (Φ.measurable_swap x)) hmΦ
  have hlhs : Integrable (fun z => |m z| * |w z - 1|) ν₀ :=
    integrable_of_abs_le (μ := ν₀) (hmm.abs.mul (hwm.sub_const 1).abs)
      (C := ‖f‖ / lam * (Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) + 1)) fun z => by
        rw [abs_mul, abs_abs, abs_abs]
        refine mul_le_mul (hmb z) ?_ (abs_nonneg _) (by positivity)
        have h1 := hiddenDensity_le Φ P f ν₀ hlam hβ ρ hρ hmin hf z
        have h2 := hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z
        rw [abs_le]; constructor <;> linarith
  rw [realization_eq_synthesisFun_meanAmpFun Φ P f ν₀ hlam hβ ρ hρ hmin]
  unfold synthesisFun
  rw [integral_hiddenMarginal_eq Φ P f ν₀ hlam hβ ρ hρ hmin hf, ← integral_sub h2 h1,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hlhs (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  calc |w z * (m z * Φ z x) - m z * Φ z x| = |m z| * |w z - 1| * |Φ z x| := by
        rw [← abs_mul, ← abs_mul]; congr 1; ring
    _ ≤ |m z| * |w z - 1| * 1 := by gcongr; exact Φ.abs_apply_le_one z x
    _ = |m z| * |w z - 1| := mul_one _

/-- The `L²(P)` version: `‖S_{ν₀} m* − F_{ρ*}‖_{L²(P)} ≤ ∫ |m*| |w − 1| dν₀`. -/
theorem norm_synthesis_meanAmpLp_sub_realizationLp_le :
    ‖synthesis Φ P ν₀ (meanAmpLp Φ P f lam ν₀ ρ) - realizationLp Φ P ρ‖ ≤
      ∫ z, |meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀ := by
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  refine norm_Lp_le_of_ae_abs_le _ (integral_nonneg fun z => by positivity) ?_
  filter_upwards [Lp.coeFn_sub (synthesis Φ P ν₀ (meanAmpLp Φ P f lam ν₀ ρ)) (realizationLp Φ P ρ),
    coeFn_synthesis Φ P ν₀ (meanAmpLp Φ P f lam ν₀ ρ), coeFn_realizationLp Φ P ρ hfst]
    with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, synthesisFun_congr_ae Φ (coeFn_meanAmpLp' Φ P f ν₀ ρ),
    abs_sub_comm]
  exact abs_realization_sub_synthesisFun_le Φ P f ν₀ hlam hβ ρ hρ hmin hf x

/-- **The coefficient measure over the reference measure.** `Πρ* = m* ν* = (w m*) ν₀`. -/
@[blueprint "lem:coefficient-measure-ref-density"
  (statement := /-- $\Pi\rho^*=m^*\nu^*=h\,\nu_0$ with $h:=m^*w=\frac{\dd\Pi\rho^*}{\dd\nu_0}
    \in L^1(\nu_0)$ (Theorem~\ref{thm:m1-coefficient} and $\nu^*=w\nu_0$). -/)]
theorem coeffMeasure_eq_withDensityᵥ_ref :
    coeffMeasure ρ = ν₀.withDensityᵥ fun z =>
      hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z := by
  have hmb := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  have hmm := measurable_meanAmpFun Φ P f ρ (lam := lam)
  have hwm := measurable_hiddenDensity Φ P f ν₀ ρ (lam := lam) (β := β)
  have hwpos := hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf
  have hint : Integrable (fun z => (ENNReal.ofReal (hiddenDensity Φ P f ν₀ lam β ρ z)).toReal •
      meanAmpFun Φ P f lam ρ z) ν₀ := by
    refine (integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf hmm hmb).congr
      (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hwpos z).le]
  have h := withDensityᵥ_smul_eq_withDensityᵥ_withDensity'
    (μ := ν₀) (f := fun z => ENNReal.ofReal (hiddenDensity Φ P f ν₀ lam β ρ z))
    (g := meanAmpFun Φ P f lam ρ) hwm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top) hint
  rw [coeffMeasure_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin,
    hiddenMarginal_eq_withDensity_hiddenDensity Φ P f ν₀ hlam hβ ρ hρ hmin hf]
  change (ν₀.withDensity fun z => ENNReal.ofReal (hiddenDensity Φ P f ν₀ lam β ρ z)).withDensityᵥ
    (meanAmpFun Φ P f lam ρ) = _
  rw [← h]
  congr 1
  funext z
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hwpos z).le]

/-- **The total mass of `Πρ* − u ν₀`.** For `u ∈ L²(ν₀)`,
`‖Πρ* − u ν₀‖_ℳ = ∫ |w m* − u| dν₀ ≤ ∫ |m*| |w − 1| dν₀ + ‖m* − u‖_{L²(ν₀)}`. -/
@[blueprint "lem:coefficient-measure-mass-norm"
  (statement := /-- For $u\in L^2(\nu_0)$, $\Pi\rho^*-u\nu_0=(m^*w-u)\nu_0$, so
    $\|\Pi\rho^*-u\nu_0\|_\calM=\|m^*w-u\|_{L^1(\nu_0)}
    \le\int|m^*||w-1|\dd\nu_0+\|m^*-u\|_{L^1(\nu_0)}
    \le\int|m^*||w-1|\dd\nu_0+\|m^*-u\|_{L^2(\nu_0)}$. -/)]
theorem massNorm_coeffMeasure_sub_withDensityᵥ (u : Lp ℝ 2 ν₀) :
    SignedMeasure.massNorm (coeffMeasure ρ - ν₀.withDensityᵥ (u : Z → ℝ)) =
        ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z - u z| ∂ν₀ ∧
      SignedMeasure.massNorm (coeffMeasure ρ - ν₀.withDensityᵥ (u : Z → ℝ)) ≤
        (∫ z, |meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀) +
          ‖meanAmpLp Φ P f lam ν₀ ρ - u‖ := by
  have hmb := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  have hmm := measurable_meanAmpFun Φ P f ρ (lam := lam)
  have hwm := measurable_hiddenDensity Φ P f ν₀ ρ (lam := lam) (β := β)
  have hu : Measurable (u : Z → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hui : Integrable (u : Z → ℝ) ν₀ := (Lp.memLp u).integrable one_le_two
  have hwm_int := integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf hmm hmb
  have hm1 : Integrable (meanAmpFun Φ P f lam ρ) ν₀ :=
    integrable_of_abs_le (μ := ν₀) hmm hmb
  have hwm1 : Integrable (fun z => |meanAmpFun Φ P f lam ρ z| *
      |hiddenDensity Φ P f ν₀ lam β ρ z - 1|) ν₀ :=
    integrable_of_abs_le (μ := ν₀) (hmm.abs.mul (hwm.sub_const 1).abs)
      (C := ‖f‖ / lam * (Real.exp (lam / β / 2 * (‖f‖ / lam) ^ 2) + 1)) fun z => by
        rw [abs_mul, abs_abs, abs_abs]
        refine mul_le_mul (hmb z) ?_ (abs_nonneg _) (by positivity)
        have h1 := hiddenDensity_le Φ P f ν₀ hlam hβ ρ hρ hmin hf z
        have h2 := hiddenDensity_pos Φ P f ν₀ hlam hβ ρ hρ hmin hf z
        rw [abs_le]; constructor <;> linarith
  /-- Step 1: the total mass is the `L¹(ν₀)` norm of the density `w m* − u`. -/
  have h1 : SignedMeasure.massNorm (coeffMeasure ρ - ν₀.withDensityᵥ (u : Z → ℝ)) =
      ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z - u z| ∂ν₀ := by
    rw [coeffMeasure_eq_withDensityᵥ_ref Φ P f ν₀ hlam hβ ρ hρ hmin hf,
      ← withDensityᵥ_sub hwm_int hui, SignedMeasure.massNorm]
    exact totalVariation_withDensityᵥ_real_univ ((hwm.mul hmm).sub hu) (hwm_int.sub hui)
  refine ⟨h1, ?_⟩
  /-- Step 2: `|w m − u| ≤ |m| |w − 1| + |m − u|` and `∫ |m − u| dν₀ ≤ ‖m − u‖_{L²(ν₀)}`. -/
  have h2 : ∫ z, |meanAmpFun Φ P f lam ρ z - u z| ∂ν₀ ≤ ‖meanAmpLp Φ P f lam ν₀ ρ - u‖ := by
    refine le_trans (le_of_eq ?_) (integral_abs_le_norm (meanAmpLp Φ P f lam ν₀ ρ - u))
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (meanAmpLp Φ P f lam ν₀ ρ) u, coeFn_meanAmpLp' Φ P f ν₀ ρ]
      with z hz hm
    rw [hz, Pi.sub_apply, hm]
  rw [h1]
  calc ∫ z, |hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z - u z| ∂ν₀
      ≤ ∫ z, (|meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| +
          |meanAmpFun Φ P f lam ρ z - u z|) ∂ν₀ := by
        refine integral_mono (hwm_int.sub hui).abs (hwm1.add (hm1.sub hui).abs) fun z => ?_
        simp only
        calc |hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z - u z|
            = |meanAmpFun Φ P f lam ρ z * (hiddenDensity Φ P f ν₀ lam β ρ z - 1) +
                (meanAmpFun Φ P f lam ρ z - u z)| := by congr 1; ring
          _ ≤ |meanAmpFun Φ P f lam ρ z * (hiddenDensity Φ P f ν₀ lam β ρ z - 1)| +
                |meanAmpFun Φ P f lam ρ z - u z| := abs_add_le _ _
          _ = _ := by rw [abs_mul]
    _ = (∫ z, |meanAmpFun Φ P f lam ρ z| * |hiddenDensity Φ P f ν₀ lam β ρ z - 1| ∂ν₀) +
          ∫ z, |meanAmpFun Φ P f lam ρ z - u z| ∂ν₀ := integral_add hwm1 (hm1.sub hui).abs
    _ ≤ _ := add_le_add le_rfl h2

/-- **Integrals against the coefficient measure.** For a bounded measurable `g` and
`u ∈ L²(ν₀)`, `∫ g dΠρ* − ∫ g u dν₀ = ∫ g (w m* − u) dν₀`, hence
`|∫ g dΠρ* − ∫ g u dν₀| ≤ C ‖Πρ* − u ν₀‖_ℳ` when `|g| ≤ C`. -/
@[blueprint "lem:coefficient-measure-integral-bound"
  (statement := /-- For $g$ measurable with $|g|\le C$ and $u\in L^2(\nu_0)$,
    $\bigl|\int g\,\dd\Pi\rho^*-\int g\,u\,\dd\nu_0\bigr|
    =\bigl|\int g\,(m^*w-u)\dd\nu_0\bigr|\le C\,\|\Pi\rho^*-u\nu_0\|_\calM$. -/)]
theorem abs_integral_coeffMeasure_sub_le (u : Lp ℝ 2 ν₀) {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    |SignedMeasure.integral (coeffMeasure ρ) g - ∫ z, g z * u z ∂ν₀| ≤
      C * SignedMeasure.massNorm (coeffMeasure ρ - ν₀.withDensityᵥ (u : Z → ℝ)) := by
  have hmb := abs_meanAmpFun_le Φ P f ν₀ hlam hβ ρ hρ hmin
  have hmm := measurable_meanAmpFun Φ P f ρ (lam := lam)
  have hwm := measurable_hiddenDensity Φ P f ν₀ ρ (lam := lam) (β := β)
  have hui : Integrable (u : Z → ℝ) ν₀ := (Lp.memLp u).integrable one_le_two
  have hwm_int := integrable_hiddenDensity_mul Φ P f ν₀ hlam hβ ρ hρ hmin hf hmm hmb
  have hgwm : Integrable (fun z => g z * (hiddenDensity Φ P f ν₀ lam β ρ z *
      meanAmpFun Φ P f lam ρ z)) ν₀ :=
    hwm_int.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hC z)
  have hgu : Integrable (fun z => g z * u z) ν₀ :=
    hui.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hC z)
  rw [(massNorm_coeffMeasure_sub_withDensityᵥ Φ P f ν₀ hlam hβ ρ hρ hmin hf u).1,
    coeffMeasure_eq_withDensityᵥ_ref Φ P f ν₀ hlam hβ ρ hρ hmin hf,
    SignedMeasure.integral_withDensityᵥ hwm_int hg.aestronglyMeasurable hgwm,
    ← integral_sub hgwm hgu]
  have hsub : Integrable (fun z => hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z -
      u z) ν₀ := hwm_int.sub hui
  refine le_trans (le_of_eq ?_) (abs_integral_mul_le_of_abs_le hsub hC)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

end OneStep

/-! ### The regularization limit along a schedule -/

section Schedule

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

variable {lam β : ℕ → ℝ} {ρ : ℕ → Measure (ℝ × Z)} [∀ n, IsProbabilityMeasure (ρ n)]
  (hs : MinimizerSchedule Φ P f ν₀ lam β ρ)
include hs

/-! #### `thm:m4-weak` (a): the bounds -/

/-- **`thm:m4-weak` (a), relative entropy.** `KL(ν_n^*‖ν₀) ≤ (κ_n/2)‖u₀†‖² → 0`. -/
@[blueprint "thm:m4-weak-kl"
  (statement := /-- $\KL(\nu_n^*\|\nu_0)\le\frac{\kappa_n}2\|u_0^\dagger\|^2\to0$
    (Theorem~\ref{thm:m4-energy-consequences} with $(\lambda_n,\beta_n)$). -/)]
theorem klDiv_hiddenMarginal_tendsto :
    (∀ n, (klDiv (hiddenMarginal (ρ n)) ν₀).toReal ≤
      lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) ∧
    Tendsto (fun n => (klDiv (hiddenMarginal (ρ n)) ν₀).toReal) atTop (𝓝 0) := by
  have hb : ∀ n, (klDiv (hiddenMarginal (ρ n)) ν₀).toReal ≤
      lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := fun n => by
    exact (energy_consequences_of_isMinimizer Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n)
      (hs.min n) hs.rep).2.2
  refine ⟨hb, ?_⟩
  have h : Tendsto (fun n => lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hs.κ_tendsto.div_const 2).mul_const (‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => ENNReal.toReal_nonneg) hb

/-- **`thm:m4-weak` (a), total variation.** `‖ν_n^* − ν₀‖_TV ≤ √(KL(ν_n^*‖ν₀)/2) → 0`
(Pinsker). -/
@[blueprint "thm:m4-weak-tv"
  (statement := /-- $\|\nu_n^*-\nu_0\|_\TV\le\sqrt{\KL(\nu_n^*\|\nu_0)/2}\to0$ (Pinsker's
    inequality, Lemma~\ref{lem:pinsker}). -/)]
theorem tvDist_hiddenMarginal_tendsto :
    (∀ n, tvDist (hiddenMarginal (ρ n)) ν₀ ≤ √((klDiv (hiddenMarginal (ρ n)) ν₀).toReal / 2)) ∧
    Tendsto (fun n => tvDist (hiddenMarginal (ρ n)) ν₀) atTop (𝓝 0) := by
  have hb : ∀ n, tvDist (hiddenMarginal (ρ n)) ν₀ ≤
      √((klDiv (hiddenMarginal (ρ n)) ν₀).toReal / 2) := fun n => by
    exact tvDist_le_sqrt_klDiv (klDiv_hiddenMarginal_ne_top_of_isMinimizer Φ P f ν₀ (hs.lam_pos n)
      (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n)).1
  refine ⟨hb, ?_⟩
  have h : Tendsto (fun n => √((klDiv (hiddenMarginal (ρ n)) ν₀).toReal / 2)) atTop (𝓝 0) := by
    simpa using ((klDiv_hiddenMarginal_tendsto Φ P f ν₀ hs).2.div_const 2).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => tvDist_nonneg) hb

/-- **`thm:m4-weak` (a), weak convergence of the hidden marginals.** `ν_n^* ⇀ ν₀`. -/
@[blueprint "thm:m4-weak-hidden"
  (statement := /-- $\nu_n^*\rightharpoonup\nu_0$: for every $g\in C_b(Z)$,
    $|\int g\dd\nu_n^*-\int g\dd\nu_0|\le2\|g\|_\infty\|\nu_n^*-\nu_0\|_\TV\to0$. -/)]
theorem tendsto_integral_hiddenMarginal [TopologicalSpace Z] [OpensMeasurableSpace Z]
    (g : Z →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, g z ∂hiddenMarginal (ρ n)) atTop (𝓝 (∫ z, g z ∂ν₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : ∀ n, dist (∫ z, g z ∂hiddenMarginal (ρ n)) (∫ z, g z ∂ν₀) ≤
      2 * ‖g‖ * tvDist (hiddenMarginal (ρ n)) ν₀ := fun n => by
    rw [Real.dist_eq]
    exact abs_integral_sub_integral_le_tvDist g.continuous.measurable fun x => by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have h := (tvDist_hiddenMarginal_tendsto Φ P f ν₀ hs).2.const_mul (2 * ‖g‖)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => dist_nonneg) hb

/-- **`thm:m4-weak` (a), the residual.** `‖F_{ρ_n^*} − f‖² ≤ λ_n ‖u₀†‖² → 0`. -/
@[blueprint "thm:m4-weak-residual"
  (statement := /-- $\|F_{\rho_n^*}-f\|^2_{L^2(P_X)}\le\lambda_n\|u_0^\dagger\|^2\to0$
    (Theorem~\ref{thm:m4-energy-consequences}). -/)]
theorem norm_realizationLp_sub_tendsto :
    (∀ n, ‖realizationLp Φ P (ρ n) - f‖ ^ 2 ≤ lam n * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) ∧
    Tendsto (fun n => ‖realizationLp Φ P (ρ n) - f‖) atTop (𝓝 0) := by
  have hb : ∀ n, ‖realizationLp Φ P (ρ n) - f‖ ^ 2 ≤
      lam n * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := fun n => by
    exact (energy_consequences_of_isMinimizer Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n)
      (hs.min n) hs.rep).1
  refine ⟨hb, ?_⟩
  have h : Tendsto (fun n => √(lam n * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)) atTop (𝓝 0) := by
    have := (hs.lam_tendsto.mul_const (‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)).sqrt
    rwa [zero_mul, Real.sqrt_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => norm_nonneg _)
    fun n => (le_abs_self _).trans (Real.abs_le_sqrt (hb n))

/-- **`thm:m4-weak` (a), the energy bound.** `‖m_n^*‖_{L²(ν_n^*)} ≤ ‖u₀†‖` for all `n`. -/
@[blueprint "thm:m4-weak-norm"
  (statement := /-- $\|m_n^*\|_{L^2(\nu_n^*)}\le\|u_0^\dagger\|_{L^2(\nu_0)}$ for all $n$
    (Theorem~\ref{thm:m4-energy-chain}). -/)]
theorem norm_meanAmpLp_hidden_le' (n : ℕ) :
    ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖ ≤ ‖canonicalRidgelet Φ P ν₀ f‖ := by
  exact norm_meanAmpLp_hidden_le Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n)
    hs.rep

/-! #### `lem:density-transfer` -/

/-- **`lem:density-transfer` (1).** `1 ≤ Z̃_n ≤ exp((κ_n/2)‖u₀†‖²) → 1`. -/
@[blueprint "lem:density-transfer-partition"
  (statement := /-- $1\le\frac{Z_{*,n}}{Z_0}=\tilde Z_n\le\exp(\frac{\kappa_n}2\|u_0^\dagger\|^2)
    \to1$ (Theorem~\ref{thm:m4-energy-normalizing}). -/)]
theorem hiddenPartition_tendsto :
    (∀ n, 1 ≤ hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) ∧
      hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) ≤
        Real.exp (lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)) ∧
    Tendsto (fun n => hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n)) atTop (𝓝 1) := by
  have hb : ∀ n, 1 ≤ hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) ∧
      hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) ≤
        Real.exp (lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) := fun n => by
    exact hiddenPartition_bounds Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n)
      hs.rep
  refine ⟨hb, ?_⟩
  have h : Tendsto (fun n => Real.exp (lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)) atTop
      (𝓝 1) := by
    simpa using ((hs.κ_tendsto.div_const 2).mul_const (‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)).rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (hb n).1)
    fun n => (hb n).2

/-- **`lem:density-transfer` (2).**
`‖m_n^*‖²_{L²(ν₀)} ≤ Z̃_n ‖m_n^*‖²_{L²(ν_n^*)} ≤ exp((κ_n/2)‖u₀†‖²) ‖u₀†‖²`; in particular
`(m_n^*)` is bounded in `L²(ν₀)`. -/
@[blueprint "lem:density-transfer-norm"
  (statement := /-- $\|m_n^*\|^2_{L^2(\nu_0)}\le\tilde Z_n\|m_n^*\|^2_{L^2(\nu_n^*)}
    \le\exp(\frac{\kappa_n}2\|u_0^\dagger\|^2)\|u_0^\dagger\|^2$. In particular $(m_n^*)$ is
    bounded in $L^2(\nu_0)$ and $\limsup_n\|m_n^*\|_{L^2(\nu_0)}\le\|u_0^\dagger\|$. -/)]
theorem norm_sq_meanAmpLp_ref_le' (n : ℕ) :
    ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖ ^ 2 ≤
        hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) *
          ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖ ^ 2 ∧
      ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖ ^ 2 ≤
        Real.exp (lam n / β n / 2 * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2) *
          ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  exact norm_sq_meanAmpLp_ref_le Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n)
    hs.rep

/-- `‖m_n^*‖²_{L²(ν₀)} ≤ Z̃_n ‖u₀†‖²`. -/
theorem norm_sq_meanAmpLp_ref_le_hiddenPartition (n : ℕ) :
    ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖ ^ 2 ≤
      hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) * ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  have h1 := (norm_sq_meanAmpLp_ref_le' Φ P f ν₀ hs n).1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_meanAmpLp_hidden_le' Φ P f ν₀ hs n) 2
  have h3 := ((hiddenPartition_tendsto Φ P f ν₀ hs).1 n).1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- **`lem:density-transfer` (3), the transfer.** `∫ |m_n^*| |w_n − 1| dν₀ → 0`, and hence
`sup_x |F_{ρ_n^*}(x) − (S_{ν₀} m_n^*)(x)| → 0`. -/
@[blueprint "lem:density-transfer-transfer"
  (statement := /-- $\int_Z|m_n^*||w_n-1|\dd\nu_0\to0$; in particular
    $\sup_x|F_{\rho_n^*}(x)-(S_{\nu_0}m_n^*)(x)|\le\int|m_n^*||w_n-1|\dd\nu_0\to0$.
    (Truncation, Lemma~\ref{lem:density-transfer-truncation}: for every $T>0$,
    $\int|m_n^*||w_n-1|\dd\nu_0\le\epsilon_n(T)\sqrt{\tilde Z_n}\|u_0^\dagger\|
    +\frac1T(1+\tilde Z_n)\|u_0^\dagger\|^2$ with $\epsilon_n(T)\to0$ and $\tilde Z_n\to1$,
    so $\limsup_n\int|m_n^*||w_n-1|\dd\nu_0\le2\|u_0^\dagger\|^2/T$; let $T\to\infty$.) -/)]
theorem tendsto_integral_abs_meanAmpFun_mul_abs_hiddenDensity_sub_one :
    Tendsto (fun n => ∫ z, |meanAmpFun Φ P f (lam n) (ρ n) z| *
      |hiddenDensity Φ P f ν₀ (lam n) (β n) (ρ n) z - 1| ∂ν₀) atTop (𝓝 0) ∧
    ∀ n x, |realization Φ (ρ n) x - synthesisFun Φ ν₀ (meanAmpFun Φ P f (lam n) (ρ n)) x| ≤
      ∫ z, |meanAmpFun Φ P f (lam n) (ρ n) z| *
        |hiddenDensity Φ P f ν₀ (lam n) (β n) (ρ n) z - 1| ∂ν₀ := by
  set u := canonicalRidgelet Φ P ν₀ f with hu_def
  set a : ℕ → ℝ := fun n => ∫ z, |meanAmpFun Φ P f (lam n) (ρ n) z| *
    |hiddenDensity Φ P f ν₀ (lam n) (β n) (ρ n) z - 1| ∂ν₀ with ha_def
  set Zt : ℕ → ℝ := fun n => hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) with hZt_def
  have hZ : Tendsto Zt atTop (𝓝 1) := (hiddenPartition_tendsto Φ P f ν₀ hs).2
  have hZ1 : ∀ n, 1 ≤ Zt n := fun n => ((hiddenPartition_tendsto Φ P f ν₀ hs).1 n).1
  have ha0 : ∀ n, 0 ≤ a n := fun n =>
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨?_, fun n x => ?_⟩
  swap
  · exact abs_realization_sub_synthesisFun_le Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n)
      (hs.min n) hs.rep x
  /-- Step 1: the truncation bound at level `T`, uniformly in `n`. -/
  have hbound : ∀ T, 0 < T → ∀ n, a n ≤
      ((1 - 1 / Zt n) + (Real.exp (lam n / β n / 2 * T ^ 2) - 1)) * (√(Zt n) * ‖u‖) +
        1 / T * ((1 + Zt n) * ‖u‖ ^ 2) := by
    intro T hT n
    have h1 := integral_abs_meanAmpFun_mul_abs_hiddenDensity_sub_one_le Φ P f ν₀ (hs.lam_pos n)
      (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n) hs.rep hT
    have hZpos : 0 < Zt n := by linarith [hZ1 n]
    have hε0 : 0 ≤ (1 - 1 / Zt n) + (Real.exp (lam n / β n / 2 * T ^ 2) - 1) := by
      have := hs.lam_pos n
      have := hs.β_pos n
      have : 1 / Zt n ≤ 1 := by rw [div_le_one hZpos]; exact hZ1 n
      have := Real.one_le_exp (by positivity : 0 ≤ lam n / β n / 2 * T ^ 2)
      linarith
    have hm := norm_meanAmpLp_hidden_le' Φ P f ν₀ hs n
    have hm2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
    have hM2 := norm_sq_meanAmpLp_ref_le_hiddenPartition Φ P f ν₀ hs n
    have hM : ∫ z, |meanAmpFun Φ P f (lam n) (ρ n) z| ∂ν₀ ≤ √(Zt n) * ‖u‖ := by
      refine (integral_abs_meanAmpFun_le Φ P f ν₀ (ρ n)).trans ?_
      have : ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖ ^ 2 ≤ (√(Zt n) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hZpos.le]; exact hM2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
    calc a n ≤ _ := h1
      _ ≤ ((1 - 1 / Zt n) + (Real.exp (lam n / β n / 2 * T ^ 2) - 1)) * (√(Zt n) * ‖u‖) +
          1 / T * ((1 + Zt n) * ‖u‖ ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hM hε0)
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        nlinarith
  /-- Step 2: the bound tends to `2‖u₀†‖²/T` as `n → ∞`. -/
  have hlim : ∀ T, 0 < T → Tendsto (fun n =>
      ((1 - 1 / Zt n) + (Real.exp (lam n / β n / 2 * T ^ 2) - 1)) * (√(Zt n) * ‖u‖) +
        1 / T * ((1 + Zt n) * ‖u‖ ^ 2)) atTop (𝓝 (1 / T * (2 * ‖u‖ ^ 2))) := by
    intro T hT
    have e1 : Tendsto (fun n => (1 - 1 / Zt n) + (Real.exp (lam n / β n / 2 * T ^ 2) - 1)) atTop
        (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div hZ one_ne_zero)
      have h2 := (((hs.κ_tendsto.div_const 2).mul_const (T ^ 2)).rexp).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using h1.add h2
    have e2 : Tendsto (fun n => √(Zt n) * ‖u‖) atTop (𝓝 (√1 * ‖u‖)) := hZ.sqrt.mul_const _
    have e3 : Tendsto (fun n => 1 / T * ((1 + Zt n) * ‖u‖ ^ 2)) atTop
        (𝓝 (1 / T * ((1 + 1) * ‖u‖ ^ 2))) := ((tendsto_const_nhds.add hZ).mul_const _).const_mul _
    have := (e1.mul e2).add e3
    simpa [one_add_one_eq_two] using this
  /-- Step 3: conclude, choosing `T` with `2‖u₀†‖²/T < ε`. -/
  rw [Metric.tendsto_nhds]
  intro ε hε
  set T := 4 * (‖u‖ ^ 2 + 1) / ε with hT_def
  have hT : 0 < T := by positivity
  have hlt : 1 / T * (2 * ‖u‖ ^ 2) < ε := by
    have hTε : T * ε = 4 * (‖u‖ ^ 2 + 1) := by rw [hT_def]; field_simp
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hT, mul_comm ε, hTε]
    nlinarith [sq_nonneg ‖u‖]
  filter_upwards [(hlim T hT).eventually_lt_const hlt] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)]
  exact (hbound T hT n).trans_lt hn

/-! #### `thm:m4-strong` -/

/-- **`thm:m4-strong` (b), the synthesis over `ν₀`.** `‖S_{ν₀} m_n^* − f‖_{L²(P)} → 0`
(eq. (S-m-to-f) of the paper). -/
@[blueprint "thm:m4-strong-synthesis"
  (statement := /-- $\|S_{\nu_0}m_n^*-f\|_{L^2(P_X)}\le\|S_{\nu_0}m_n^*-F_{\rho_n^*}\|
    +\|F_{\rho_n^*}-f\|\le\int|m_n^*||w_n-1|\dd\nu_0+\sqrt{\lambda_n}\|u_0^\dagger\|\to0$
    (Lemma~\ref{lem:density-transfer-transfer} and Theorem~\ref{thm:m4-weak-residual}). -/)]
theorem tendsto_norm_synthesis_meanAmpLp_sub :
    Tendsto (fun n => ‖synthesis Φ P ν₀ (meanAmpLp Φ P f (lam n) ν₀ (ρ n)) - f‖) atTop (𝓝 0) := by
  have hb : ∀ n, ‖synthesis Φ P ν₀ (meanAmpLp Φ P f (lam n) ν₀ (ρ n)) - f‖ ≤
      (∫ z, |meanAmpFun Φ P f (lam n) (ρ n) z| *
        |hiddenDensity Φ P f ν₀ (lam n) (β n) (ρ n) z - 1| ∂ν₀) +
        ‖realizationLp Φ P (ρ n) - f‖ := fun n => by
    calc ‖synthesis Φ P ν₀ (meanAmpLp Φ P f (lam n) ν₀ (ρ n)) - f‖
        = ‖(synthesis Φ P ν₀ (meanAmpLp Φ P f (lam n) ν₀ (ρ n)) - realizationLp Φ P (ρ n)) +
            (realizationLp Φ P (ρ n) - f)‖ := by congr 1; abel
      _ ≤ ‖synthesis Φ P ν₀ (meanAmpLp Φ P f (lam n) ν₀ (ρ n)) - realizationLp Φ P (ρ n)‖ +
            ‖realizationLp Φ P (ρ n) - f‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_synthesis_meanAmpLp_sub_realizationLp_le Φ P f ν₀ (hs.lam_pos n)
            (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n) hs.rep) le_rfl
  have h := (tendsto_integral_abs_meanAmpFun_mul_abs_hiddenDensity_sub_one Φ P f ν₀ hs).1.add
    (norm_realizationLp_sub_tendsto Φ P f ν₀ hs).2
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => norm_nonneg _) hb

/-- **The inner products with `u₀†`.** `⟪m_n^*, u₀†⟫_{L²(ν₀)} → ‖u₀†‖²`: the compactness-free
step. Since `u₀† ∈ closure (ran S_{ν₀}*)`, for `u₀† ≈ S_{ν₀}* g` one has
`⟪m_n^*, S_{ν₀}* g⟫ = ⟪S_{ν₀} m_n^*, g⟫ → ⟪f, g⟫ = ⟪u₀†, S_{ν₀}* g⟫`, and `(m_n^*)` is bounded in
`L²(ν₀)`. -/
@[blueprint "lem:m4-strong-inner"
  (statement := /-- $\langle m_n^*,u_0^\dagger\rangle_{L^2(\nu_0)}\to\|u_0^\dagger\|^2$. (For
    $\eps>0$ pick $g\in L^2(P_X)$ with $\|u_0^\dagger-S_{\nu_0}^*g\|\le\eps$, possible since
    $u_0^\dagger\in(\ker S_{\nu_0})^\perp=\overline{\ran S_{\nu_0}^*}$; then
    $\langle m_n^*,S_{\nu_0}^*g\rangle=\langle S_{\nu_0}m_n^*,g\rangle\to\langle f,g\rangle
    =\langle u_0^\dagger,S_{\nu_0}^*g\rangle$ by Theorem~\ref{thm:m4-strong-synthesis}, and the
    remaining terms are bounded by $(\sup_n\|m_n^*\|_{L^2(\nu_0)}+\|u_0^\dagger\|)\eps$ by
    Lemma~\ref{lem:density-transfer-norm}.) -/)]
theorem tendsto_inner_meanAmpLp_canonicalRidgelet :
    Tendsto (fun n => ⟪meanAmpLp Φ P f (lam n) ν₀ (ρ n), canonicalRidgelet Φ P ν₀ f⟫) atTop
      (𝓝 (‖canonicalRidgelet Φ P ν₀ f‖ ^ 2)) := by
  set u := canonicalRidgelet Φ P ν₀ f with hu_def
  set M : ℕ → Lp ℝ 2 ν₀ := fun n => meanAmpLp Φ P f (lam n) ν₀ (ρ n) with hM_def
  set A := synthesisAdjoint Φ P ν₀ with hA_def
  have hSM : Tendsto (fun n => synthesis Φ P ν₀ (M n)) atTop (𝓝 f) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_synthesis_meanAmpLp_sub Φ P f ν₀ hs)
  /-- Step 1: `‖m_n^*‖_{L²(ν₀)} ≤ 2‖u₀†‖` eventually (`Z̃_n ≤ 4` eventually). -/
  have hbdd : ∀ᶠ n in atTop, ‖M n‖ ≤ 2 * ‖u‖ := by
    filter_upwards [(hiddenPartition_tendsto Φ P f ν₀ hs).2.eventually_le_const
      (by norm_num : (1 : ℝ) < 4)] with n hn
    have h := norm_sq_meanAmpLp_ref_le_hiddenPartition Φ P f ν₀ hs n
    have : ‖M n‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
      calc ‖M n‖ ^ 2 ≤ _ := h
        _ ≤ 4 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
        _ = (2 * ‖u‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
  /-- Step 2: `⟪m_n^*, S* g⟫ → ⟪u₀†, S* g⟫` for every `g ∈ L²(P)`. -/
  have hg : ∀ g : Lp ℝ 2 P, Tendsto (fun n => ⟪M n, A g⟫) atTop (𝓝 ⟪u, A g⟫) := by
    intro g
    have e : ∀ v : Lp ℝ 2 ν₀, ⟪v, A g⟫ = ⟪synthesis Φ P ν₀ v, g⟫ := fun v =>
      ContinuousLinearMap.adjoint_inner_right _ _ _
    simp_rw [e]
    rw [synthesis_canonicalRidgelet Φ P ν₀ hs.rep]
    exact hSM.inner tendsto_const_nhds
  have hmem : u ∈ closure (A.range : Set (Lp ℝ 2 ν₀)) := by
    have := canonicalRidgelet_mem_closure_range_adjoint Φ P ν₀ f
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
  /-- Step 3: the `ε/3` argument. -/
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * (3 * ‖u‖ + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.1 hmem δ hδ
  obtain ⟨g, rfl⟩ := LinearMap.mem_range.1 (SetLike.mem_coe.1 hv)
  filter_upwards [hbdd, (hg g).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn1 hn2
  rw [Real.dist_eq] at hn2
  rw [Real.dist_eq]
  have key : ⟪M n, u⟫ - ‖u‖ ^ 2 =
      ⟪M n, u - A g⟫ + (⟪M n, A g⟫ - ⟪u, A g⟫) + ⟪u, A g - u⟫ := by
    rw [inner_sub_right, inner_sub_right, ← real_inner_self_eq_norm_sq]; ring
  have hd : ‖u - A g‖ < δ := by rwa [dist_eq_norm] at hdist
  have b1 : |⟪M n, u - A g⟫| ≤ 2 * ‖u‖ * δ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hn1 hd.le (norm_nonneg _) (by positivity))
  have b3 : |⟪u, A g - u⟫| ≤ ‖u‖ * δ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_sub_rev]; exact hd.le
  have h3 : 3 * ‖u‖ * δ ≤ ε / 2 := by
    rw [hδ_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg u) hε.le]
  calc |⟪M n, u⟫ - ‖u‖ ^ 2|
      ≤ |⟪M n, u - A g⟫| + |⟪M n, A g⟫ - ⟪u, A g⟫| + |⟪u, A g - u⟫| := by
        rw [key]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- **`thm:m4-strong` (a), strong `L²(ν₀)` convergence.** `‖m_n^* − u₀†‖_{L²(ν₀)} → 0`. -/
@[blueprint "thm:m4-strong-l2"
  (statement := /-- $m_n^*\to u_0^\dagger$ in $L^2(\nu_0)$, i.e.
    $\|m_n^*-u_0^\dagger\|_{L^2(\nu_0)}\to0$. (In Lean, without compactness:
    $\|m_n^*-u_0^\dagger\|^2=\|m_n^*\|^2-2\langle m_n^*,u_0^\dagger\rangle+\|u_0^\dagger\|^2
    \le\tilde Z_n\|u_0^\dagger\|^2-2\langle m_n^*,u_0^\dagger\rangle+\|u_0^\dagger\|^2\to0$ by
    Lemmas~\ref{lem:density-transfer-norm} and~\ref{lem:m4-strong-inner}.) -/)]
theorem tendsto_norm_meanAmpLp_sub_canonicalRidgelet :
    Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n) - canonicalRidgelet Φ P ν₀ f‖) atTop
      (𝓝 0) := by
  set u := canonicalRidgelet Φ P ν₀ f with hu_def
  set M : ℕ → Lp ℝ 2 ν₀ := fun n => meanAmpLp Φ P f (lam n) ν₀ (ρ n) with hM_def
  set Zt : ℕ → ℝ := fun n => hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) with hZt_def
  have hZ : Tendsto Zt atTop (𝓝 1) := (hiddenPartition_tendsto Φ P f ν₀ hs).2
  have hinner := tendsto_inner_meanAmpLp_canonicalRidgelet Φ P f ν₀ hs
  have hsq : Tendsto (fun n => ‖M n - u‖ ^ 2) atTop (𝓝 0) := by
    have hub : ∀ n, ‖M n - u‖ ^ 2 ≤ Zt n * ‖u‖ ^ 2 - 2 * ⟪M n, u⟫ + ‖u‖ ^ 2 := fun n => by
      rw [norm_sub_sq_real]
      have := norm_sq_meanAmpLp_ref_le_hiddenPartition Φ P f ν₀ hs n
      linarith
    have hlim : Tendsto (fun n => Zt n * ‖u‖ ^ 2 - 2 * ⟪M n, u⟫ + ‖u‖ ^ 2) atTop
        (𝓝 (1 * ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2)) :=
      ((hZ.mul_const _).sub (hinner.const_mul 2)).add tendsto_const_nhds
    have e : (1 : ℝ) * ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2 = 0 := by ring
    rw [e] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => sq_nonneg _)
      hub
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- `m_n^* → u₀†` in `L²(ν₀)`, as a limit in the Hilbert space. -/
theorem tendsto_meanAmpLp :
    Tendsto (fun n => meanAmpLp Φ P f (lam n) ν₀ (ρ n)) atTop (𝓝 (canonicalRidgelet Φ P ν₀ f)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_meanAmpLp_sub_canonicalRidgelet Φ P f ν₀ hs)

/-- **`thm:m4-strong` (b), the norms.** `‖m_n^*‖_{L²(ν₀)} → ‖u₀†‖`,
`‖m_n^*‖_{L²(ν_n^*)} → ‖u₀†‖` and `‖S_{ν₀} m_n^* − f‖ → 0`. -/
@[blueprint "thm:m4-strong-norms"
  (statement := /-- $\|m_n^*\|_{L^2(\nu_0)}\to\|u_0^\dagger\|$,
    $\|m_n^*\|_{L^2(\nu_n^*)}\to\|u_0^\dagger\|$ and $\|S_{\nu_0}m_n^*-f\|_{L^2(P_X)}\to0$.
    (The first from (a); for the second, $\tilde Z_n^{-1}\|m_n^*\|^2_{L^2(\nu_0)}
    \le\|m_n^*\|^2_{L^2(\nu_n^*)}\le\|u_0^\dagger\|^2$ with $\tilde Z_n\to1$; the third is
    \eqref{eq:S-m-to-f}.) -/)]
theorem norms_tendsto :
    Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖) atTop
        (𝓝 ‖canonicalRidgelet Φ P ν₀ f‖) ∧
      Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖) atTop
        (𝓝 ‖canonicalRidgelet Φ P ν₀ f‖) ∧
      Tendsto (fun n => ‖synthesis Φ P ν₀ (meanAmpLp Φ P f (lam n) ν₀ (ρ n)) - f‖) atTop
        (𝓝 0) := by
  set u := canonicalRidgelet Φ P ν₀ f with hu_def
  set Zt : ℕ → ℝ := fun n => hiddenPartition Φ P f ν₀ (lam n) (β n) (ρ n) with hZt_def
  have hZ : Tendsto Zt atTop (𝓝 1) := (hiddenPartition_tendsto Φ P f ν₀ hs).2
  have h1 : Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖) atTop (𝓝 ‖u‖) :=
    (tendsto_meanAmpLp Φ P f ν₀ hs).norm
  refine ⟨h1, ?_, tendsto_norm_synthesis_meanAmpLp_sub Φ P f ν₀ hs⟩
  have hsq : Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖ ^ 2) atTop
      (𝓝 (‖u‖ ^ 2)) := by
    have hlo : Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖ ^ 2 / Zt n) atTop
        (𝓝 (‖u‖ ^ 2 / 1)) := (h1.pow 2).div hZ one_ne_zero
    rw [div_one] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n => ?_)
      fun n => pow_le_pow_left₀ (norm_nonneg _) (norm_meanAmpLp_hidden_le' Φ P f ν₀ hs n) 2
    have hZ1 := ((hiddenPartition_tendsto Φ P f ν₀ hs).1 n).1
    have := (norm_sq_meanAmpLp_ref_le' Φ P f ν₀ hs n).1
    rw [div_le_iff₀ (by linarith), mul_comm]
    exact this
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- **`thm:m4-strong` (c), total variation convergence of the coefficient measures.**
`‖Πρ_n^* − u₀† ν₀‖_ℳ = ‖h_n − u₀†‖_{L¹(ν₀)} → 0`, `h_n = m_n^* w_n = dΠρ_n^*/dν₀`. -/
@[blueprint "thm:m4-strong-tv"
  (statement := /-- With $h_n:=m_n^*w_n=\frac{\dd\gamma_n}{\dd\nu_0}\in L^1(\nu_0)$,
    $\|h_n-u_0^\dagger\|_{L^1(\nu_0)}=\|\gamma_n-\gamma_\infty\|_\calM\to0$:
    $\|h_n-u_0^\dagger\|_{L^1(\nu_0)}\le\int|m_n^*||w_n-1|\dd\nu_0
    +\|m_n^*-u_0^\dagger\|_{L^2(\nu_0)}\to0$ by Lemma~\ref{lem:density-transfer-transfer}
    and (a). -/)]
theorem tendsto_massNorm_coeffMeasure_sub :
    Tendsto (fun n => SignedMeasure.massNorm (coeffMeasure (ρ n) -
      ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ))) atTop (𝓝 0) := by
  have hb : ∀ n, SignedMeasure.massNorm (coeffMeasure (ρ n) -
      ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) ≤
      (∫ z, |meanAmpFun Φ P f (lam n) (ρ n) z| *
        |hiddenDensity Φ P f ν₀ (lam n) (β n) (ρ n) z - 1| ∂ν₀) +
        ‖meanAmpLp Φ P f (lam n) ν₀ (ρ n) - canonicalRidgelet Φ P ν₀ f‖ := fun n => by
    exact (massNorm_coeffMeasure_sub_withDensityᵥ Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n)
      (hs.kl n) (hs.min n) hs.rep _).2
  have h := (tendsto_integral_abs_meanAmpFun_mul_abs_hiddenDensity_sub_one Φ P f ν₀ hs).1.add
    (tendsto_norm_meanAmpLp_sub_canonicalRidgelet Φ P f ν₀ hs)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => SignedMeasure.massNorm_nonneg _) hb

/-- **Convergence of the integrals of bounded measurable functions.** For measurable `g` with
`|g| ≤ C`, `∫ g dΠρ_n^* → ∫ g u₀† dν₀`. -/
@[blueprint "thm:m4-strong-integral"
  (statement := /-- For every bounded measurable $g$,
    $|\int g\dd\Pi\rho_n^*-\int g\,u_0^\dagger\dd\nu_0|
    \le\|g\|_\infty\|\Pi\rho_n^*-u_0^\dagger\nu_0\|_\calM\to0$. -/)]
theorem tendsto_integral_coeffMeasure {g : Z → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun n => SignedMeasure.integral (coeffMeasure (ρ n)) g) atTop
      (𝓝 (∫ z, g z * canonicalRidgelet Φ P ν₀ f z ∂ν₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_massNorm_coeffMeasure_sub Φ P f ν₀ hs).const_mul C
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => dist_nonneg)
    fun n => ?_
  rw [Real.dist_eq]
  exact abs_integral_coeffMeasure_sub_le Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n)
    (hs.min n) hs.rep _ hg hC

/-- **`thm:m4-weak` (b).** `Πρ_n^* ⇀ u₀† ν₀` weakly (integrals of bounded continuous
functions), and `‖m_n^*‖_{L²(ν_n^*)} → ‖u₀†‖` (derived from `thm:m4-strong`, the paper's
"second proof"). -/
@[blueprint "thm:m4-weak"
  (statement := /-- $\gamma_n=\Pi\rho_n^*\rightharpoonup\gamma_\infty=u_0^\dagger\nu_0$, and
    $\|m_n^*\|_{L^2(\nu_n^*)}\to\|u_0^\dagger\|_{L^2(\nu_0)}$: the learned coefficient measure
    converges to the canonical (minimum-norm) ridgelet transform with respect to the reference
    measure $\nu_0$. (In Lean this is deduced from Theorem~\ref{thm:m4-strong-tv}: convergence in
    total mass implies weak convergence.) -/)]
theorem coeffMeasure_tendsto_weak [TopologicalSpace Z] [OpensMeasurableSpace Z] :
    (∀ g : Z →ᵇ ℝ, Tendsto (fun n => SignedMeasure.integral (coeffMeasure (ρ n)) g) atTop
      (𝓝 (SignedMeasure.integral (ν₀.withDensityᵥ (canonicalRidgelet Φ P ν₀ f : Z → ℝ)) g))) ∧
    Tendsto (fun n => ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖) atTop
      (𝓝 ‖canonicalRidgelet Φ P ν₀ f‖) := by
  refine ⟨fun g => ?_, (norms_tendsto Φ P f ν₀ hs).2.1⟩
  have hui : Integrable (canonicalRidgelet Φ P ν₀ f : Z → ℝ) ν₀ :=
    (Lp.memLp _).integrable one_le_two
  have hgb : ∀ z, |g z| ≤ ‖g‖ := fun z => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z
  rw [SignedMeasure.integral_withDensityᵥ hui g.continuous.measurable.aestronglyMeasurable
    (hui.bdd_mul g.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hgb z))]
  exact tendsto_integral_coeffMeasure Φ P f ν₀ hs g.continuous.measurable hgb

/-! #### `cor:m4-little-o` -/

/-- **`cor:m4-little-o`.** `L(ρ_n^*) = o(λ_n)`, `KL(ν_n^*‖ν₀) + KL(ν₀‖ν_n^*) = o(κ_n)` and
`‖u₀† − m_n^*‖_{L²(ν₀)} → 0`, from the Pythagorean identity. -/
@[blueprint "cor:m4-little-o"
  (statement := /-- $L(\rho_n^*)=o(\lambda_n)$,
    $\KL(\nu_n^*\|\nu_0)+\KL(\nu_0\|\nu_n^*)=o(\kappa_n)$ and
    $\|u_0^\dagger-m_n^*\|_{L^2(\nu_0)}\to0$. (The Pythagorean identity
    \eqref{eq:pythagoras} with $u_0=u_0^\dagger$ and $(\lambda_n,\beta_n)$ gives
    $\frac4{\lambda_n}L(\rho_n^*)+\|u_0^\dagger-m_n^*\|^2_{L^2(\nu_0)}
    +\frac2{\kappa_n}[\KL(\nu_n^*\|\nu_0)+\KL(\nu_0\|\nu_n^*)]
    =\|u_0^\dagger\|^2-\|m_n^*\|^2_{L^2(\nu_n^*)}\to0$ by
    Theorem~\ref{thm:m4-strong-norms}; the three terms on the left are nonnegative.) -/)]
theorem little_o :
    Tendsto (fun n => populationRisk Φ P f (ρ n) / lam n) atTop (𝓝 0) ∧
      Tendsto (fun n => ((klDiv (hiddenMarginal (ρ n)) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal (ρ n))).toReal) / (lam n / β n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖canonicalRidgelet Φ P ν₀ f - meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖) atTop
        (𝓝 0) := by
  set u := canonicalRidgelet Φ P ν₀ f with hu_def
  /-- The defect `‖u₀†‖² − ‖m_n^*‖²_{L²(ν_n^*)} → 0`. -/
  have hD : Tendsto (fun n => ‖u‖ ^ 2 -
      ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖ ^ 2) atTop (𝓝 0) := by
    have := tendsto_const_nhds (x := ‖u‖ ^ 2) |>.sub ((norms_tendsto Φ P f ν₀ hs).2.1.pow 2)
    rwa [← hu_def, sub_self] at this
  have hpyth : ∀ n, ‖u‖ ^ 2 = 4 / lam n * populationRisk Φ P f (ρ n) +
      ‖meanAmpLp Φ P f (lam n) (hiddenMarginal (ρ n)) (ρ n)‖ ^ 2 +
      ‖u - meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖ ^ 2 +
      2 / (lam n / β n) * ((klDiv (hiddenMarginal (ρ n)) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal (ρ n))).toReal) := fun n => by
    exact pythagoras_of_isMinimizer Φ P f ν₀ (hs.lam_pos n) (hs.β_pos n) (ρ n) (hs.kl n) (hs.min n)
      (synthesis_canonicalRidgelet Φ P ν₀ hs.rep)
  have hL0 : ∀ n, 0 ≤ populationRisk Φ P f (ρ n) := fun n => by
    rw [populationRisk_eq Φ P f (ρ n)
      (integrable_fst_of_klDiv_ne_top (hs.lam_pos n) (hs.β_pos n) ν₀ (ρ n) (hs.kl n)).1]
    positivity
  have hK0 : ∀ n, 0 ≤ (klDiv (hiddenMarginal (ρ n)) ν₀).toReal +
      (klDiv ν₀ (hiddenMarginal (ρ n))).toReal := fun n =>
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_⟩
  · have h4 : Tendsto (fun n => 4 / lam n * populationRisk Φ P f (ρ n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
        (fun n => mul_nonneg (by have := hs.lam_pos n; positivity) (hL0 n)) fun n => ?_
      have := hpyth n
      have := hK0 n
      have hκ : 0 ≤ 2 / (lam n / β n) := by have := hs.lam_pos n; have := hs.β_pos n; positivity
      nlinarith [sq_nonneg ‖u - meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖]
    have := h4.const_mul (1 / 4)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have := (hs.lam_pos n).ne'
    field_simp
  · have h2 : Tendsto (fun n => 2 / (lam n / β n) * ((klDiv (hiddenMarginal (ρ n)) ν₀).toReal +
        (klDiv ν₀ (hiddenMarginal (ρ n))).toReal)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
        (fun n => mul_nonneg (by have := hs.lam_pos n; have := hs.β_pos n; positivity) (hK0 n))
        fun n => ?_
      have := hpyth n
      have := hL0 n
      have h4 : 0 ≤ 4 / lam n := by have := hs.lam_pos n; positivity
      nlinarith [sq_nonneg ‖u - meanAmpLp Φ P f (lam n) ν₀ (ρ n)‖]
    have := h2.const_mul (1 / 2)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have := (hs.lam_pos n).ne'
    have := (hs.β_pos n).ne'
    field_simp
  · have := tendsto_norm_meanAmpLp_sub_canonicalRidgelet Φ P f ν₀ hs
    simpa [norm_sub_rev] using this

end Schedule

end LeanTends2Ridgelet
