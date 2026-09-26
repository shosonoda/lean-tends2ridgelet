import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.DonskerVaradhan

/-!
# The Donsker–Varadhan variational formula and lower semicontinuity of the relative entropy

For probability measures `ρ, μ` on a metrizable Borel space the relative entropy is the
supremum of the Donsker–Varadhan functional `g ↦ ∫ g dρ − log ∫ e^g dμ` (`dvGap`) over the
bounded continuous functions `g`:

`KL(ρ‖μ) = ⨆ g ∈ C_b, [∫ g dρ − log ∫ e^g dμ]`   (`klDiv_eq_iSup_boundedContinuous`).

The inequality `≥` is the Donsker–Varadhan inequality (`ToMathlib/DonskerVaradhan`).  For `≤`
one first reduces to bounded measurable `g` (bounded continuous functions are dense in
`L¹(ρ + μ)` on a metrizable space, and clamping preserves the bound), and then takes the
truncations `gₙ = min n (log (max (dρ/dμ) e^{−n}))` of the log-likelihood ratio: they satisfy
`∫ e^{gₙ} dμ ≤ 1 + e^{−n}`, and `∫ gₙ dρ → ∫ log (dρ/dμ) dρ = KL(ρ‖μ)` by dominated convergence
when the latter is finite, while a uniform bound on `∫ gₙ dρ` forces the integrability of
the log-likelihood ratio (its negative part is always integrable, `∫ (log dρ/dμ)⁻ dρ ≤ 1`).
If `ρ` is not absolutely continuous, the functions `t 1_A` with `μ(A) = 0 < ρ(A)` make the
functional unbounded.

Since each `∫ g dρ` is continuous in `ρ` for the weak topology, the relative entropy is a
supremum of continuous functions, hence lower semicontinuous
(`klDiv_le_liminf_of_tendsto`): if `ρₙ → ρ` weakly then `KL(ρ‖μ) ≤ liminf KL(ρₙ‖μ)`.

This material belongs upstream (Mathlib, `Mathlib/InformationTheory/KullbackLeibler`).
-/

open MeasureTheory Real Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α} {ρ μ : Measure α}

/-! ### The Donsker–Varadhan functional -/

/-- The Donsker–Varadhan functional `g ↦ ∫ g dρ − log ∫ e^g dμ`. -/
@[blueprint "def:dv-functional"
  (statement := /-- For measures $\rho,\mu$ and $g\colon\alpha\to\R$ the \emph{Donsker--Varadhan
    functional} is $\mathrm{DV}_{\rho,\mu}(g):=\int g\dd\rho-\log\int e^g\dd\mu$. -/)]
noncomputable def dvGap (ρ μ : Measure α) (g : α → ℝ) : ℝ :=
  ∫ x, g x ∂ρ - Real.log (∫ x, Real.exp (g x) ∂μ)

/-- The Donsker–Varadhan inequality in `ℝ≥0∞`: `(DV(g))⁺ ≤ KL(ρ‖μ)` for bounded measurable
`g` (trivial when the divergence is infinite). -/
@[blueprint "lem:dv-le-klDiv"
  (statement := /-- For probability measures $\rho,\mu$ and bounded measurable $g$,
    $\mathrm{DV}_{\rho,\mu}(g)\le\KL(\rho\|\mu)$ in $[0,\infty]$
    (Lemma~\ref{lem:donsker-varadhan-bounded}). -/)]
theorem ofReal_dvGap_le_klDiv [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] {g : α → ℝ}
    (hgm : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ENNReal.ofReal (dvGap ρ μ g) ≤ klDiv ρ μ := by
  rcases eq_or_ne (klDiv ρ μ) ⊤ with h | h
  · rw [h]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal h, dvGap, sub_le_iff_le_add]
  exact integral_le_toReal_klDiv_add_log_integral_exp_of_bound h hgm C hC

/-- The Donsker–Varadhan inequality for bounded continuous `g`. -/
@[blueprint "lem:dv-le-klDiv-continuous"
  (statement := /-- For probability measures $\rho,\mu$ on a topological space with its Borel
    $\sigma$-algebra and $g\in C_b$, $\mathrm{DV}_{\rho,\mu}(g)\le\KL(\rho\|\mu)$. -/)]
theorem ofReal_dvGap_le_klDiv_of_boundedContinuous [TopologicalSpace α] [OpensMeasurableSpace α]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (g : α →ᵇ ℝ) :
    ENNReal.ofReal (dvGap ρ μ g) ≤ klDiv ρ μ :=
  ofReal_dvGap_le_klDiv g.continuous.measurable fun x => by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x

/-! ### Elementary facts about clamping -/

/-- Clamping to `[−n, n]` does not increase the absolute value. -/
theorem abs_min_max_le {n y : ℝ} (hn : 0 ≤ n) : |min n (max y (-n))| ≤ |y| := by
  refine abs_le.mpr ⟨le_min (by linarith [abs_nonneg y]) (le_max_of_le_left (neg_abs_le y)), ?_⟩
  exact min_le_of_right_le (max_le (le_abs_self y) (by linarith [abs_nonneg y]))

/-- The clamped value is eventually the value itself. -/
theorem tendsto_min_max_natCast (y : ℝ) :
    Tendsto (fun n : ℕ => min (n : ℝ) (max y (-(n : ℝ)))) atTop (𝓝 y) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨⌈|y|⌉₊, fun n hn => ?_⟩)
  have h : |y| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  change y = min (n : ℝ) (max y (-(n : ℝ)))
  rw [max_eq_left (by linarith [neg_abs_le y]), min_eq_right ((le_abs_self y).trans h)]

/-- The truncated positive part is at most the clamped value plus the negative part. -/
theorem min_max_zero_le_min_max_add {n y : ℝ} (hn : 0 ≤ n) :
    min n (max y 0) ≤ min n (max y (-n)) + max (-y) 0 := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Clamping to `[−C, C]` is nonexpansive and fixes `[−C, C]`. -/
theorem abs_sub_max_min_le {C y z : ℝ} (hy : |y| ≤ C) : |y - max (-C) (min C z)| ≤ |y - z| := by
  rw [abs_le] at hy
  simp only [min_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    first | linarith [le_abs_self (y - z), neg_abs_le (y - z)]

/-- A Lipschitz bound for the exponential on `[−C, C]`. -/
theorem abs_exp_sub_exp_le_of_abs_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
  have h1 := Real.add_one_le_exp (b - a)
  have h2 : Real.exp (b - a) * Real.exp a = Real.exp b := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp a ≤ Real.exp C := Real.exp_le_exp.mpr ((le_abs_self a).trans ha)
  have h4 : 0 < Real.exp a := Real.exp_pos a
  nlinarith [mul_le_mul_of_nonneg_right h1 h4.le, mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hab)]

/-! ### The negative part of the log-likelihood ratio is integrable -/

/-- For `ρ ≪ μ` finite measures, the negative part of `log (dρ/dμ)` is `ρ`-integrable, since
`r (log r)⁻ ≤ 1` for `r ≥ 0`. -/
@[blueprint "lem:llr-neg-part-integrable"
  (statement := /-- Let $\rho\ll\mu$ be finite measures. Then $(\log\frac{d\rho}{d\mu})^-$ is
    $\rho$-integrable:
    $\int(\log\frac{d\rho}{d\mu})^-\dd\rho=\int r\,(\log r)^-\dd\mu\le\mu(\alpha)$
    with $r=\frac{d\rho}{d\mu}$, since $r(\log r)^-\le1-r\le1$ on $(0,1)$. -/)]
theorem integrable_neg_llr_pos [IsFiniteMeasure ρ] [IsFiniteMeasure μ] (hac : ρ ≪ μ) :
    Integrable (fun x => max (-llr ρ μ x) 0) ρ := by
  /-- Step 1: `r (−log r)⁺ ≤ 1` for `r ≥ 0`, from `log (1/r) ≤ 1/r − 1`. -/
  have key : ∀ r : ℝ, 0 ≤ r → r * max (-Real.log r) 0 ≤ 1 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · simp
    rcases le_or_gt 0 (Real.log r) with h | h
    · rw [max_eq_right (by linarith)]; simp
    · rw [max_eq_left (by linarith)]
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
      rw [Real.log_inv] at this
      calc r * -Real.log r ≤ r * (r⁻¹ - 1) := by gcongr
        _ = 1 - r := by field_simp
        _ ≤ 1 := by linarith
  /-- Step 2: transfer to `μ` through the density and bound the integrand by `1`. -/
  rw [← integrable_rnDeriv_smul_iff hac]
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
  · exact ((Measure.measurable_rnDeriv ρ μ).ennreal_toReal.smul
      (((measurable_llr ρ μ).neg).max measurable_const)).aestronglyMeasurable
  · rw [smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
    exact key _ ENNReal.toReal_nonneg

/-! ### The variational formula over bounded measurable functions -/

/-- If the Donsker–Varadhan functional is bounded by `K` on the bounded measurable functions,
then `KL(ρ‖μ) ≤ K`. -/
@[blueprint "lem:klDiv-le-of-dv-bounded"
  (statement := /-- Let $\rho,\mu$ be probability measures and $K\in[0,\infty]$ with
    $\mathrm{DV}_{\rho,\mu}(g)\le K$ for every bounded measurable $g$. Then $\KL(\rho\|\mu)\le K$.
    Proof: if $\rho\not\ll\mu$, the functions $t\mathbf 1_A$ with $\mu(A)=0<\rho(A)$ give
    $\mathrm{DV}=t\rho(A)\to\infty$. Otherwise let $r=d\rho/d\mu$ and
    $g_n:=\min(n,\log\max(r,e^{-n}))$, so that $|g_n|\le n$ and
    $\int e^{g_n}\dd\mu\le\int(r+e^{-n})\dd\mu=1+e^{-n}$; hence
    $\int g_n\dd\rho\le K+\log(1+e^{-n})$. Since $\min(n,(\log r)^+)\le g_n+(\log r)^-$ and
    $(\log r)^-\in L^1(\rho)$ (Lemma~\ref{lem:llr-neg-part-integrable}), monotone convergence
    gives $(\log r)^+\in L^1(\rho)$, so $\KL(\rho\|\mu)=\int\log r\dd\rho=\lim\int g_n\dd\rho\le K$
    by dominated convergence. -/)]
theorem klDiv_le_of_forall_measurable_bounded [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞}
    (h : ∀ g : α → ℝ, Measurable g → ∀ C : ℝ, (∀ x, |g x| ≤ C) →
      ENNReal.ofReal (dvGap ρ μ g) ≤ K) :
    klDiv ρ μ ≤ K := by
  /-- Step 0: the case `K = ∞` is trivial. -/
  rcases eq_or_ne K ⊤ with rfl | hK
  · exact le_top
  /-- Step 1: `ρ ≪ μ`; otherwise a `μ`-null set `A` with `ρ(A) > 0` and the test functions
  `t 1_A`, for which `DV = t ρ(A)`, show that `K = ∞`. -/
  have hac : ρ ≪ μ := by
    by_contra hnac
    simp only [Measure.AbsolutelyContinuous, not_forall] at hnac
    obtain ⟨s, hs, hρs⟩ := hnac
    set A := toMeasurable μ s with hA_def
    have hA : MeasurableSet A := measurableSet_toMeasurable μ s
    have hμA : μ A = 0 := by rw [hA_def, measure_toMeasurable]; exact hs
    have hρA : 0 < ρ.real A := by
      have : 0 < ρ A :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr hρs) (measure_mono (subset_toMeasurable μ s))
      exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
    have hdv : ∀ t : ℝ, dvGap ρ μ (A.indicator fun _ => t) = t * ρ.real A := by
      intro t
      unfold dvGap
      rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      have : ∀ᵐ x ∂μ, Real.exp (A.indicator (fun _ => t) x) = 1 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμA] with x hx
        simp [hx]
      rw [integral_congr_ae this]
      simp
    refine hK (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
    have hr : 0 ≤ (r : ℝ) / ρ.real A := by positivity
    have := h (A.indicator fun _ => (r : ℝ) / ρ.real A) (measurable_const.indicator hA)
      ((r : ℝ) / ρ.real A) fun x => by
        by_cases hx : x ∈ A <;> simp [hx, abs_of_nonneg hr, hr]
    rwa [hdv, div_mul_cancel₀ _ hρA.ne', ENNReal.ofReal_coe_nnreal] at this
  /-- Step 2: the truncations `gₙ = min n (log (max r e^{−n}))` of the log-likelihood ratio,
  with `|gₙ| ≤ n` and `e^{gₙ} ≤ r + e^{−n}`, so that `∫ e^{gₙ} dμ ≤ 1 + e^{−n}`. -/
  set r : α → ℝ := fun x => (ρ.rnDeriv μ x).toReal with hr_def
  set g : ℕ → α → ℝ := fun n x => min (n : ℝ) (Real.log (max (r x) (Real.exp (-(n : ℝ)))))
    with hg_def
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv ρ μ).ennreal_toReal
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    measurable_const.min ((hr_meas.max measurable_const).log)
  have hg_bound : ∀ n x, |g n x| ≤ n := by
    intro n x
    refine abs_le.mpr ⟨le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) ?_, min_le_left _ _⟩
    calc -(n : ℝ) = Real.log (Real.exp (-(n : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (max (r x) (Real.exp (-(n : ℝ)))) :=
          Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hexp_le : ∀ n x, Real.exp (g n x) ≤ r x + Real.exp (-(n : ℝ)) := by
    intro n x
    have hpos : 0 < max (r x) (Real.exp (-(n : ℝ))) := lt_max_of_lt_right (Real.exp_pos _)
    calc Real.exp (g n x) ≤ Real.exp (Real.log (max (r x) (Real.exp (-(n : ℝ))))) :=
          Real.exp_le_exp.mpr (min_le_right _ _)
      _ = max (r x) (Real.exp (-(n : ℝ))) := Real.exp_log hpos
      _ ≤ r x + Real.exp (-(n : ℝ)) :=
          max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
            (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have hexp_int : ∀ n, Integrable (fun x => Real.exp (g n x)) μ := fun n =>
    Integrable.of_bound (hg_meas n).exp.aestronglyMeasurable (Real.exp n) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_bound n x)))
  have hexp_integral : ∀ n, ∫ x, Real.exp (g n x) ∂μ ≤ 1 + Real.exp (-(n : ℝ)) := by
    intro n
    have hint : Integrable (fun x => r x + Real.exp (-(n : ℝ))) μ :=
      (Measure.integrable_toReal_rnDeriv).add (integrable_const _)
    calc ∫ x, Real.exp (g n x) ∂μ ≤ ∫ x, r x + Real.exp (-(n : ℝ)) ∂μ :=
          integral_mono (hexp_int n) hint (hexp_le n)
      _ = 1 + Real.exp (-(n : ℝ)) := by
          rw [integral_add Measure.integrable_toReal_rnDeriv (integrable_const _),
            integral_const]
          simp [Measure.integral_toReal_rnDeriv hac]
  have hg_int : ∀ n, Integrable (g n) ρ := fun n =>
    Integrable.of_bound (hg_meas n).aestronglyMeasurable n (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hg_bound n x)
  /-- Step 3: the bound `∫ gₙ dρ ≤ K + log (1 + e^{−n})`. -/
  have hint_le : ∀ n, ∫ x, g n x ∂ρ ≤ K.toReal + Real.log (1 + Real.exp (-(n : ℝ))) := by
    intro n
    have := h (g n) (hg_meas n) n (hg_bound n)
    rw [ENNReal.ofReal_le_iff_le_toReal hK, dvGap, sub_le_iff_le_add] at this
    refine this.trans ?_
    have := Real.log_le_log (integral_exp_pos (hexp_int n)) (hexp_integral n)
    linarith
  /-- Step 4: `ρ`-a.e. `r > 0`, and there `gₙ = min n (max (log r) (−n))` is the clamped
  log-likelihood ratio: `|gₙ| ≤ |log r|`, `gₙ → log r`, `min n (log r)⁺ ≤ gₙ + (log r)⁻`. -/
  have hr_pos : ∀ᵐ x ∂ρ, 0 < r x := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top ρ μ)] with x h1 h2
    exact ENNReal.toReal_pos h1.ne' h2.ne
  have hg_eq : ∀ x, 0 < r x → ∀ n, g n x = min (n : ℝ) (max (llr ρ μ x) (-(n : ℝ))) := by
    intro x hx n
    simp only [hg_def, llr]
    congr 1
    rcases le_total (Real.exp (-(n : ℝ))) (r x) with h | h
    · rw [max_eq_left h, max_eq_left]
      calc -(n : ℝ) = Real.log (Real.exp (-(n : ℝ))) := (Real.log_exp _).symm
        _ ≤ Real.log (r x) := Real.log_le_log (Real.exp_pos _) h
    · rw [max_eq_right h, Real.log_exp, max_eq_right]
      calc Real.log (r x) ≤ Real.log (Real.exp (-(n : ℝ))) := Real.log_le_log hx h
        _ = -(n : ℝ) := Real.log_exp _
  /-- Step 5: the negative part of `log r` is `ρ`-integrable, and the uniform bound of Step 3
  gives, by monotone convergence, that the positive part is `ρ`-integrable too. -/
  have hneg : Integrable (fun x => max (-llr ρ μ x) 0) ρ := integrable_neg_llr_pos hac
  set c : ℝ := ∫ x, max (-llr ρ μ x) 0 ∂ρ with hc_def
  have hpos_le : ∀ n : ℕ, ∫ x, min (n : ℝ) (max (llr ρ μ x) 0) ∂ρ ≤
      K.toReal + Real.log 2 + c := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmin_int : Integrable (fun x => min (n : ℝ) (max (llr ρ μ x) 0)) ρ :=
      Integrable.of_bound (measurable_const.min
        ((measurable_llr ρ μ).max measurable_const)).aestronglyMeasurable n (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min hn (le_max_right _ _))]
          exact min_le_left _ _)
    calc ∫ x, min (n : ℝ) (max (llr ρ μ x) 0) ∂ρ
        ≤ ∫ x, g n x + max (-llr ρ μ x) 0 ∂ρ := by
          refine integral_mono_ae hmin_int ((hg_int n).add hneg) ?_
          filter_upwards [hr_pos] with x hx
          rw [hg_eq x hx n]
          exact min_max_zero_le_min_max_add hn
      _ = ∫ x, g n x ∂ρ + c := integral_add (hg_int n) hneg
      _ ≤ K.toReal + Real.log 2 + c := by
          have h1 := hint_le n
          have h2 : Real.log (1 + Real.exp (-(n : ℝ))) ≤ Real.log 2 := by
            refine Real.log_le_log (by positivity) ?_
            have := Real.exp_le_exp.mpr (neg_nonpos.mpr hn)
            rw [Real.exp_zero] at this
            linarith
          linarith
  have hpos_int : Integrable (fun x => max (llr ρ μ x) 0) ρ := by
    refine ⟨((measurable_llr ρ μ).max measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_max_right (llr ρ μ x) 0)]
    have hsup : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (min (n : ℝ) (max (llr ρ μ x) 0)) =
        ENNReal.ofReal (max (llr ρ μ x) 0) := by
      intro x
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (max (llr ρ μ x) 0)
      exact le_iSup_of_le n (by rw [min_eq_right hn])
    have hmono : Monotone fun (n : ℕ) (x : α) =>
        ENNReal.ofReal (min (n : ℝ) (max (llr ρ μ x) 0)) :=
      fun n m hnm x => ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hnm))
    calc ∫⁻ x, ENNReal.ofReal (max (llr ρ μ x) 0) ∂ρ
        = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (min (n : ℝ) (max (llr ρ μ x) 0)) ∂ρ := by
          simp_rw [hsup]
      _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (n : ℝ) (max (llr ρ μ x) 0)) ∂ρ :=
          lintegral_iSup (fun n => (measurable_const.min
            ((measurable_llr ρ μ).max measurable_const)).ennreal_ofReal) hmono
      _ ≤ ENNReal.ofReal (K.toReal + Real.log 2 + c) := by
          refine iSup_le fun n => ?_
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hmin_int : Integrable (fun x => min (n : ℝ) (max (llr ρ μ x) 0)) ρ :=
            Integrable.of_bound (measurable_const.min
              ((measurable_llr ρ μ).max measurable_const)).aestronglyMeasurable n
              (ae_of_all _ fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (le_min hn (le_max_right _ _))]
                exact min_le_left _ _)
          rw [← ofReal_integral_eq_lintegral_ofReal hmin_int
            (ae_of_all _ fun x => le_min hn (le_max_right _ _))]
          exact ENNReal.ofReal_le_ofReal (hpos_le n)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hllr_int : Integrable (llr ρ μ) ρ := by
    have := hpos_int.sub hneg
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    exact max_zero_sub_max_neg_zero_eq_self _
  /-- Step 6: `KL(ρ‖μ) = ∫ log r dρ = lim ∫ gₙ dρ ≤ K` by dominated convergence (with the
  bound `|log r|`), since `∫ gₙ dρ ≤ K + log (1 + e^{−n}) → K`. -/
  have hlim : Tendsto (fun n => ∫ x, g n x ∂ρ) atTop (𝓝 (∫ x, llr ρ μ x ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |llr ρ μ x|)
      (fun n => (hg_meas n).aestronglyMeasurable) hllr_int.abs (fun n => ?_) ?_
    · filter_upwards [hr_pos] with x hx
      rw [Real.norm_eq_abs, hg_eq x hx n]
      exact abs_min_max_le (Nat.cast_nonneg n)
    · filter_upwards [hr_pos] with x hx
      simp_rw [hg_eq x hx]
      exact tendsto_min_max_natCast _
  have hlim' : Tendsto (fun n : ℕ => K.toReal + Real.log (1 + Real.exp (-(n : ℝ)))) atTop
      (𝓝 K.toReal) := by
    have h1 : Tendsto (fun n : ℕ => 1 + Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    have h2 := ((Real.continuousAt_log one_ne_zero).tendsto).comp h1
    simpa using tendsto_const_nhds.add h2
  have hle : ∫ x, llr ρ μ x ∂ρ ≤ K.toReal := le_of_tendsto_of_tendsto' hlim hlim' hint_le
  rw [klDiv_of_ac_of_integrable hac hllr_int, ← ENNReal.ofReal_toReal hK]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Reduction from bounded measurable to bounded continuous test functions -/

/-- On a metrizable Borel space, a bound on the Donsker–Varadhan functional over bounded
continuous functions extends to bounded measurable functions, by density of `C_b` in
`L¹(ρ + μ)` and clamping. -/
@[blueprint "lem:dv-bounded-measurable-of-continuous"
  (statement := /-- Let $\rho,\mu$ be probability measures on a metrizable space with its Borel
    $\sigma$-algebra, and $K\in[0,\infty]$ with $\mathrm{DV}_{\rho,\mu}(g)\le K$ for every
    $g\in C_b$. Then $\mathrm{DV}_{\rho,\mu}(g)\le K$ for every bounded measurable $g$. Proof:
    given $|g|\le C$ and $\eps>0$, choose $g_1\in C_b$ with $\int|g-g_1|\dd(\rho+\mu)\le\eps$
    (density of $C_b$ in $L^1$ of a finite measure on a metrizable space) and clamp it to
    $g_2:=\max(-C,\min(C,g_1))\in C_b$, which still satisfies $\int|g-g_2|\dd(\rho+\mu)\le\eps$.
    Then $|\int g\dd\rho-\int g_2\dd\rho|\le\eps$ and
    $|\int e^g\dd\mu-\int e^{g_2}\dd\mu|\le e^C\eps$, so
    $\mathrm{DV}(g)\le\mathrm{DV}(g_2)+\eps+\log(\int e^g\dd\mu+e^C\eps)-\log\int e^g\dd\mu$, and
    the error tends to $0$ as $\eps\to0$. -/)]
theorem ofReal_dvGap_le_of_forall_boundedContinuous [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] {K : ℝ≥0∞}
    (h : ∀ g : α →ᵇ ℝ, ENNReal.ofReal (dvGap ρ μ g) ≤ K)
    {g : α → ℝ} (hgm : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ENNReal.ofReal (dvGap ρ μ g) ≤ K := by
  /-- Step 0: the case `K = ∞` is trivial; otherwise it suffices to show
  `DV(g) ≤ K + δ` for every `δ > 0`. -/
  rcases eq_or_ne K ⊤ with rfl | hK
  · exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hK]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hgρ : Integrable g ρ :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  have hgμ : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  have hexpg : Integrable (fun x => Real.exp (g x)) μ :=
    Integrable.of_bound hgm.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))
  set I : ℝ := ∫ x, Real.exp (g x) ∂μ with hI_def
  have hI : 0 < I := integral_exp_pos hexpg
  /-- Step 1: choose `ε > 0` with `ε + log (I + e^C ε) < log I + δ`, `I = ∫ e^g dμ`. -/
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε + Real.log (I + Real.exp C * ε) < Real.log I + δ := by
    have hlim : Tendsto (fun ε : ℝ => ε + Real.log (I + Real.exp C * ε)) (𝓝 0)
        (𝓝 (Real.log I)) := by
      have h1 : Tendsto (fun ε : ℝ => I + Real.exp C * ε) (𝓝 0) (𝓝 I) :=
        (continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 I
          (by simp [hI_def])
      have h2 := ((Real.continuousAt_log hI.ne').tendsto).comp h1
      simpa using tendsto_id.add h2
    have := (hlim.eventually (gt_mem_nhds (by linarith : Real.log I < Real.log I + δ)))
    obtain ⟨ε, hε, hεδ⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    exact ⟨ε, hεδ, hε⟩
  /-- Step 2: a bounded continuous `g₁` with `∫ |g − g₁| d(ρ + μ) ≤ ε`, clamped to `[−C, C]`
  as `g₂`; then `∫ |g − g₂| dρ ≤ ε` and `∫ |g − g₂| dμ ≤ ε`. -/
  have hgν : Integrable g (ρ + μ) := hgρ.add_measure hgμ
  obtain ⟨g₁, hg₁, hg₁int⟩ := hgν.exists_boundedContinuous_integral_sub_le hε
  let g₂ : α →ᵇ ℝ := ofNormedAddCommGroup (fun x => max (-C) (min C (g₁ x)))
    (continuous_const.max (continuous_const.min g₁.continuous)) C fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (g x), hC x]) (min_le_left _ _)⟩
  have hg₂ : ∀ x, g₂ x = max (-C) (min C (g₁ x)) := fun x => rfl
  have hg₂C : ∀ x, |g₂ x| ≤ C := fun x => by
    rw [hg₂, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (g x), hC x]) (min_le_left _ _)⟩
  have hsub : ∀ x, |g x - g₂ x| ≤ |g x - g₁ x| := fun x => by
    rw [hg₂]; exact abs_sub_max_min_le (hC x)
  have hsubint : Integrable (fun x => |g x - g₁ x|) (ρ + μ) := (hgν.sub hg₁int).abs
  have hg₂ρ : Integrable g₂ ρ := g₂.integrable ρ
  have hg₂μ : Integrable g₂ μ := g₂.integrable μ
  have hρ_le : ∫ x, |g x - g₂ x| ∂ρ ≤ ε := by
    calc ∫ x, |g x - g₂ x| ∂ρ ≤ ∫ x, |g x - g₁ x| ∂ρ :=
          integral_mono (hgρ.sub hg₂ρ).abs
            (hsubint.mono_measure (Measure.le_add_right le_rfl)) hsub
      _ ≤ ∫ x, |g x - g₁ x| ∂(ρ + μ) :=
          integral_mono_measure (Measure.le_add_right le_rfl)
            (ae_of_all _ fun x => abs_nonneg _) hsubint
      _ ≤ ε := by simpa [Real.norm_eq_abs] using hg₁
  have hμ_le : ∫ x, |g x - g₂ x| ∂μ ≤ ε := by
    calc ∫ x, |g x - g₂ x| ∂μ ≤ ∫ x, |g x - g₁ x| ∂μ :=
          integral_mono (hgμ.sub hg₂μ).abs
            (hsubint.mono_measure (Measure.le_add_left le_rfl)) hsub
      _ ≤ ∫ x, |g x - g₁ x| ∂(ρ + μ) :=
          integral_mono_measure (Measure.le_add_left le_rfl)
            (ae_of_all _ fun x => abs_nonneg _) hsubint
      _ ≤ ε := by simpa [Real.norm_eq_abs] using hg₁
  /-- Step 3: `∫ g₂ dρ ≥ ∫ g dρ − ε` and `∫ e^{g₂} dμ ≤ I + e^C ε`. -/
  have h1 : ∫ x, g x ∂ρ - ε ≤ ∫ x, g₂ x ∂ρ := by
    have : |∫ x, g x ∂ρ - ∫ x, g₂ x ∂ρ| ≤ ε := by
      rw [← integral_sub hgρ hg₂ρ]
      exact abs_integral_le_integral_abs.trans hρ_le
    linarith [(abs_le.mp this).2]
  have hexpg₂ : Integrable (fun x => Real.exp (g₂ x)) μ :=
    Integrable.of_bound (g₂.continuous.measurable.exp).aestronglyMeasurable (Real.exp C)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg₂C x)))
  have h2 : ∫ x, Real.exp (g₂ x) ∂μ ≤ I + Real.exp C * ε := by
    have : |∫ x, Real.exp (g₂ x) ∂μ - I| ≤ Real.exp C * ε := by
      rw [hI_def, ← integral_sub hexpg₂ hexpg]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ x, |Real.exp (g₂ x) - Real.exp (g x)| ∂μ
          ≤ ∫ x, Real.exp C * |g x - g₂ x| ∂μ := by
            refine integral_mono (hexpg₂.sub hexpg).abs ((hgμ.sub hg₂μ).abs.const_mul _)
              fun x => ?_
            rw [abs_sub_comm (g x)]
            exact abs_exp_sub_exp_le_of_abs_le (hg₂C x) (hC x)
        _ = Real.exp C * ∫ x, |g x - g₂ x| ∂μ := integral_const_mul _ _
        _ ≤ Real.exp C * ε := by gcongr
    linarith [(abs_le.mp this).2]
  /-- Step 4: combine with `DV(g₂) ≤ K`. -/
  have h3 := h g₂
  rw [ENNReal.ofReal_le_iff_le_toReal hK] at h3
  have h4 : Real.log (∫ x, Real.exp (g₂ x) ∂μ) ≤ Real.log (I + Real.exp C * ε) :=
    Real.log_le_log (integral_exp_pos hexpg₂) h2
  unfold dvGap at h3 ⊢
  rw [← hI_def]
  linarith

/-! ### The variational formula and lower semicontinuity -/

/-- If the Donsker–Varadhan functional is bounded by `K` on the bounded continuous functions,
then `KL(ρ‖μ) ≤ K` (metrizable Borel space). -/
@[blueprint "lem:klDiv-le-of-dv-continuous-bounded"
  (statement := /-- Let $\rho,\mu$ be probability measures on a metrizable space with its Borel
    $\sigma$-algebra and $K\in[0,\infty]$ with $\mathrm{DV}_{\rho,\mu}(g)\le K$ for every
    $g\in C_b$. Then $\KL(\rho\|\mu)\le K$
    (Lemmas~\ref{lem:dv-bounded-measurable-of-continuous}
    and~\ref{lem:klDiv-le-of-dv-bounded}). -/)]
theorem klDiv_le_of_forall_boundedContinuous [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] {K : ℝ≥0∞}
    (h : ∀ g : α →ᵇ ℝ, ENNReal.ofReal (dvGap ρ μ g) ≤ K) : klDiv ρ μ ≤ K :=
  klDiv_le_of_forall_measurable_bounded fun _ hgm _ hC =>
    ofReal_dvGap_le_of_forall_boundedContinuous h hgm hC

/-- **The Donsker–Varadhan variational formula.** On a metrizable Borel space,
`KL(ρ‖μ) = ⨆ g ∈ C_b, [∫ g dρ − log ∫ e^g dμ]` (in `ℝ≥0∞`). -/
@[blueprint "lem:donsker-varadhan-sup"
  (statement := /-- Let $\rho,\mu$ be probability measures on a metrizable space with its Borel
    $\sigma$-algebra. Then
    $\KL(\rho\|\mu)=\sup_{g\in C_b}\Bigl[\int g\dd\rho-\log\int e^g\dd\mu\Bigr]$ in $[0,\infty]$
    (the supremum of the nonnegative parts; the inequality $\ge$ is the Donsker--Varadhan
    inequality, and $\le$ is Lemma~\ref{lem:klDiv-le-of-dv-continuous-bounded}). -/)]
theorem klDiv_eq_iSup_boundedContinuous [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] :
    klDiv ρ μ = ⨆ g : α →ᵇ ℝ, ENNReal.ofReal (dvGap ρ μ g) :=
  le_antisymm
    (klDiv_le_of_forall_boundedContinuous fun g =>
      le_iSup (fun g : α →ᵇ ℝ => ENNReal.ofReal (dvGap ρ μ g)) g)
    (iSup_le fun g => ofReal_dvGap_le_klDiv_of_boundedContinuous g)

/-- **Lower semicontinuity of the relative entropy for the weak topology.** If `ρᵢ → ρ` weakly
(as probability measures on a metrizable Borel space) then
`KL(ρ‖μ) ≤ liminf KL(ρᵢ‖μ)`. -/
@[blueprint "lem:kl-lsc"
  (statement := /-- Let $\mu$ be a probability measure on a metrizable space with its Borel
    $\sigma$-algebra, and let $\rho_i\to\rho$ weakly (along a filter) in $\calP$. Then
    $\KL(\rho\|\mu)\le\liminf_i\KL(\rho_i\|\mu)$. Proof: for $g\in C_b$,
    $\mathrm{DV}_{\rho,\mu}(g)=\lim_i\mathrm{DV}_{\rho_i,\mu}(g)\le\liminf_i\KL(\rho_i\|\mu)$
    by the Donsker--Varadhan inequality and the weak convergence, and the supremum over $g$ is
    $\KL(\rho\|\mu)$ by Lemma~\ref{lem:donsker-varadhan-sup}. -/)]
theorem klDiv_le_liminf_of_tendsto [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    {ι : Type*} {F : Filter ι} [F.NeBot] {ρs : ι → ProbabilityMeasure α}
    {ρ : ProbabilityMeasure α} (hρ : Tendsto ρs F (𝓝 ρ)) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    klDiv (ρ : Measure α) μ ≤ liminf (fun i => klDiv (ρs i : Measure α) μ) F := by
  refine klDiv_le_of_forall_boundedContinuous fun g => ?_
  /-- `DV_{ρᵢ}(g) → DV_ρ(g)` by weak convergence, and `DV_{ρᵢ}(g) ≤ KL(ρᵢ‖μ)`. -/
  have h1 : Tendsto (fun i => ENNReal.ofReal (dvGap (ρs i : Measure α) μ g)) F
      (𝓝 (ENNReal.ofReal (dvGap (ρ : Measure α) μ g))) :=
    ENNReal.tendsto_ofReal
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ g).sub tendsto_const_nhds)
  rw [← h1.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun i =>
    ofReal_dvGap_le_klDiv_of_boundedContinuous (ρ := (ρs i : Measure α)) g)

end InformationTheory
