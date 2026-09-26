import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Defs

/-!
# From the log-Sobolev inequality to its KL form

The consequence (L1) of the paper: if `μ` satisfies `LSI(α)` then
`KL(ρ‖μ) ≤ (1/(2α)) I(ρ|μ)` for every probability measure `ρ` with a smooth density with respect
to `μ` (`SatisfiesLSI.satisfiesLSIKL`; the statement of `Dynamics/Convergence.lean`, with the
additional hypotheses `ProperSpace E` (finite dimension) and `OpensMeasurableSpace E`).

The proof substitutes `g = √p`, `p = dρ/dμ`, in the LSI.  Since `√p` has no compact support it
is cut off: `g_n = χ_n √p` with the smooth cutoffs `χ_n = χ_{R_n}`, `R_n = n + 1`, of the first
section (`cutoff`: `χ_R = 1` on the ball of radius `R`, `χ_R = 0` outside the ball of radius
`√2 R`, `0 ≤ χ_R ≤ 1`, `‖∇χ_R‖ ≤ C/R`, `exists_norm_fderiv_cutoff_le`).  Then

* `Ent_μ(g_n²) → Ent_μ(p) = ∫ p log p dμ = KL(ρ‖μ)` by dominated convergence, with the
  domination `|u log u| ≤ 1 + |p log p|` for `0 ≤ u ≤ p` and the integrability of `p log p`
  (which is `KL(ρ‖μ) < ∞`);
* `∇g_n = χ_n ∇√p + √p ∇χ_n`, so that
  `‖∇g_n‖² ≤ ‖∇√p‖² + (C/R_n)(p + ‖∇√p‖²) + (C/R_n)² p`, whose integral tends to
  `∫ ‖∇√p‖² dμ = ¼ ∫ ‖∇ log p‖² p dμ = ¼ I(ρ|μ)`.

Passing to the limit in `Ent_μ(g_n²) ≤ (2/α) ∫ ‖∇g_n‖² dμ` gives `KL(ρ‖μ) ≤ (1/(2α)) I(ρ|μ)`.
The finite-dimensionality (`ProperSpace E`) is needed for the cutoffs to have compact support;
in infinite dimension the LSI as defined is vacuous and (L1) is false.

This material belongs upstream (Mathlib).
-/

namespace LeanTends2Ridgelet.LogSobolev

open MeasureTheory Real Filter InformationTheory
open scoped ENNReal Topology

/-! ### Smooth cutoffs with small gradients -/

section Cutoff

/-- The derivative of `Real.smoothTransition` vanishes on `(−∞, 0)`. -/
theorem deriv_smoothTransition_of_neg {s : ℝ} (hs : s < 0) : deriv smoothTransition s = 0 := by
  have : smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact smoothTransition.zero_of_nonpos (le_of_lt ht)
  rw [this.deriv_eq, deriv_const]

/-- The derivative of `Real.smoothTransition` vanishes on `(1, ∞)`. -/
theorem deriv_smoothTransition_of_one_lt {s : ℝ} (hs : 1 < s) : deriv smoothTransition s = 0 := by
  have : smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact smoothTransition.one_of_one_le (le_of_lt ht)
  rw [this.deriv_eq, deriv_const]

/-- The derivative of `Real.smoothTransition` is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, |deriv smoothTransition s| ≤ K := by
  have hcont : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (-1 : ℝ) 2
  · exact (Real.norm_eq_abs _ ▸ hC s hs).trans (le_max_left _ _)
  · have h0 : deriv smoothTransition s = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · exact deriv_smoothTransition_of_neg (by linarith)
      · exact deriv_smoothTransition_of_one_lt (by linarith)
    rw [h0, abs_zero]
    exact le_max_right _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The smooth cutoff `χ_R(x) = ϕ(2 − ‖x‖²/R²)` with `ϕ = Real.smoothTransition`: `χ_R = 1` on
the ball of radius `R`, `χ_R = 0` outside the ball of radius `√2 R`, `0 ≤ χ_R ≤ 1`, and
`‖∇χ_R‖ ≤ C/R` with a constant `C` independent of `R` and of the space. -/
@[blueprint "def:lsi-cutoff"
  (statement := /-- For $R>0$ let $\chi_R(x):=\phi(2-|x|^2/R^2)$, where $\phi\in C^\infty(\R)$
    is nondecreasing with $\phi=0$ on $(-\infty,0]$ and $\phi=1$ on $[1,\infty)$. Then
    $0\le\chi_R\le1$, $\chi_R=1$ on $\{|x|\le R\}$, $\chi_R=0$ on $\{|x|\ge\sqrt2R\}$ and
    $|\nabla\chi_R|\le C/R$ with $C=4\sup|\phi'|$. -/)]
noncomputable def cutoff (R : ℝ) (x : E) : ℝ := smoothTransition (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem cutoff_nonneg (R : ℝ) (x : E) : 0 ≤ cutoff R x := smoothTransition.nonneg _

omit [InnerProductSpace ℝ E] in
theorem cutoff_le_one (R : ℝ) (x : E) : cutoff R x ≤ 1 := smoothTransition.le_one _

omit [InnerProductSpace ℝ E] in
/-- `χ_R = 1` on the ball of radius `R`. -/
theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  apply smoothTransition.one_of_one_le
  have h1 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2 : (R ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  linarith

omit [InnerProductSpace ℝ E] in
/-- The support of `χ_R` lies in the closed ball of radius `2R`. -/
theorem support_cutoff_subset {R : ℝ} (hR : 0 < R) :
    Function.support (cutoff (E := E) R) ⊆ Metric.closedBall 0 (2 * R) := by
  intro x hx
  rw [Function.mem_support] at hx
  have h1 : 0 < 2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    by_contra h
    exact hx (smoothTransition.zero_of_nonpos (not_lt.mp h))
  have h1' : (R ^ 2)⁻¹ * ‖x‖ ^ 2 < 2 := by linarith
  have h2 : ‖x‖ ^ 2 < R ^ 2 * 2 := (inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < R ^ 2)).mp h1'
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] in
/-- `χ_R` has compact support (in finite dimension). -/
theorem hasCompactSupport_cutoff [ProperSpace E] {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoff (E := E) R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    (support_cutoff_subset hR)

/-- `χ_R` is `C¹`. -/
theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ 1 (cutoff (E := E) R) :=
  (smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- **The gradient bound of the cutoffs:** `‖∇χ_R‖ ≤ C/R` with `C` independent of `R`. -/
@[blueprint "lem:lsi-cutoff-gradient"
  (statement := /-- There is $C\ge0$ such that $|\nabla\chi_R(x)|\le C/R$ for all $R>0$ and
    $x$. -/)
  (proof := /-- $\nabla\chi_R(x)=-\phi'(2-|x|^2/R^2)\,2x/R^2$ vanishes for $|x|>2R$ (where
    the argument of $\phi'$ is negative) and is bounded by $\sup|\phi'|\cdot4R/R^2$
    otherwise. -/)]
theorem exists_norm_fderiv_cutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : E, ‖fderiv ℝ (cutoff R) x‖ ≤ C / R := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨4 * K, by positivity, fun R hR x => ?_⟩
  set s := 2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2 with hs_def
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  /-- Step 1: `∇χ_R(x) = ϕ'(s) · (−2x/R²)`, so `‖∇χ_R(x)‖ = |ϕ'(s)| · 2‖x‖/R²`. -/
  have hd1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (R ^ 2)⁻¹).const_sub (2 : ℝ)
  have hd2 : HasDerivAt smoothTransition (deriv smoothTransition s) s :=
    (((smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt
  have hd : HasFDerivAt (cutoff R) _ x := hd2.comp_hasFDerivAt x hd1
  have h1 : ‖fderiv ℝ (cutoff R) x‖ = |deriv smoothTransition s| * ((R ^ 2)⁻¹ * (2 * ‖x‖)) := by
    rw [hd.fderiv, norm_smul, norm_neg, norm_smul, two_nsmul, ← two_smul ℝ, norm_smul,
      innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR2), abs_two]
  rw [h1]
  rcases le_or_gt ‖x‖ (2 * R) with hx | hx
  · /-- Step 2: on the ball of radius `2R`, `|ϕ'(s)| ≤ K` and `2‖x‖/R² ≤ 4/R`. -/
    calc |deriv smoothTransition s| * ((R ^ 2)⁻¹ * (2 * ‖x‖))
        ≤ K * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by gcongr; exact hK s
      _ = 4 * K / R := by field_simp; ring
  · /-- Step 3: outside, `s < 0` and `ϕ'(s) = 0`. -/
    have h2 : 4 * R ^ 2 < ‖x‖ ^ 2 := by nlinarith
    have h3 : s < 0 := by
      have : 4 < (R ^ 2)⁻¹ * ‖x‖ ^ 2 := by
        rw [lt_inv_mul_iff₀ hR2]
        linarith
      linarith
    rw [deriv_smoothTransition_of_neg h3, abs_zero, zero_mul]
    positivity

end Cutoff

/-! ### The KL form of the log-Sobolev inequality -/

section KLForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **(L1) for a given smooth density.** If `μ` satisfies `LSI(α)` and `ρ = p μ` is a probability
measure with `p > 0` of class `C¹` and `∇ log p ∈ L²(ρ)`, `KL(ρ‖μ) < ∞`, then
`KL(ρ‖μ) ≤ (1/(2α)) ∫ ‖∇ log p‖² dρ`. -/
@[blueprint "lem:lsi-kl-form-density"
  (statement := /-- Let $\mu$ satisfy $\mathrm{LSI}(\alpha)$ on a finite-dimensional space, and let
    $\rho=p\,\mu$ be a probability measure with $p>0$ of class $C^1$,
    $\nabla\log p\in L^2(\rho)$ and $\KL(\rho\|\mu)<\infty$. Then
    $\KL(\rho\|\mu)\le\frac1{2\alpha}\int|\nabla\log p|^2\dd\rho$. -/)
  (proof := /-- Apply the LSI to $g_n=\chi_n\sqrt p$ with the cutoffs $\chi_n=\chi_{n+1}$ of
    Definition~\ref{def:lsi-cutoff}. By dominated convergence ($|u\log u|\le1+|p\log p|$ for
    $0\le u\le p$, and $p\log p\in L^1(\mu)$ since $\KL(\rho\|\mu)<\infty$),
    $\Ent_\mu(g_n^2)\to\int p\log p\dd\mu=\KL(\rho\|\mu)$. Since
    $\nabla g_n=\chi_n\nabla\sqrt p+\sqrt p\,\nabla\chi_n$ and $|\nabla\chi_n|\le C/(n+1)$
    (Lemma~\ref{lem:lsi-cutoff-gradient}),
    $|\nabla g_n|^2\le|\nabla\sqrt p|^2+\frac C{n+1}(p+|\nabla\sqrt p|^2)+\frac{C^2}{(n+1)^2}p$,
    whose integral tends to $\int|\nabla\sqrt p|^2\dd\mu=\frac14\int|\nabla\log p|^2\dd\rho$. -/)]
theorem toReal_klDiv_withDensity_le {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hμ : SatisfiesLSI μ α) {p : E → ℝ} (hp : ContDiff ℝ 1 p) (hpos : ∀ x, 0 < p x)
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρeq : ρ = μ.withDensity fun x => ENNReal.ofReal (p x))
    (hI : Integrable (fun x => ‖gradient (fun y => log (p y)) x‖ ^ 2) ρ) (hkl : klDiv ρ μ ≠ ⊤) :
    (klDiv ρ μ).toReal ≤ 1 / (2 * α) * ∫ x, ‖gradient (fun y => log (p y)) x‖ ^ 2 ∂ρ := by
  subst hρeq
  set ρ := μ.withDensity fun x => ENNReal.ofReal (p x) with hρ_def
  have hpc : Continuous p := hp.continuous
  have hpm : Measurable fun x => ENNReal.ofReal (p x) := hpc.measurable.ennreal_ofReal
  have hplt : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (ENNReal.ofReal (p x)).toReal = p x := fun x =>
    ENNReal.toReal_ofReal (hpos x).le
  /-- Step 1: integrals against `ρ` are integrals against `μ` weighted by `p`; `∫ p dμ = 1`. -/
  have hint_iff : ∀ f : E → ℝ, Integrable f ρ ↔ Integrable (fun x => f x * p x) μ := fun f => by
    rw [hρ_def, integrable_withDensity_iff hpm hplt]
    simp only [htoReal]
  have hint_eq : ∀ f : E → ℝ, ∫ x, f x ∂ρ = ∫ x, f x * p x ∂μ := fun f => by
    rw [hρ_def, integral_withDensity_eq_integral_toReal_smul hpm hplt]
    simp only [htoReal, smul_eq_mul, mul_comm]
  have hpi : Integrable p μ := by
    have := (hint_iff fun _ => 1).mp (integrable_const 1)
    simpa using this
  have hp1 : ∫ x, p x ∂μ = 1 := by
    have := hint_eq fun _ => 1
    simp only [integral_const, probReal_univ, one_smul, one_mul] at this
    exact this.symm
  /-- Step 2: `KL(ρ‖μ) = ∫ p log p dμ`, and `p log p ∈ L¹(μ)`. -/
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hllr_ae : llr ρ μ =ᵐ[ρ] fun x => log (p x) := by
    have h1 : ρ.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (p x) := Measure.rnDeriv_withDensity μ hpm
    refine hac.ae_eq (h1.mono fun x hx => ?_)
    change log (ρ.rnDeriv μ x).toReal = log (p x)
    rw [hx, htoReal]
  have hlog_int : Integrable (fun x => log (p x)) ρ := hllr.congr hllr_ae
  have hpl : Integrable (fun x => p x * log (p x)) μ := by
    have := (hint_iff _).mp hlog_int
    have e : (fun x => log (p x) * p x) = fun x => p x * log (p x) := funext fun x => mul_comm _ _
    rwa [e] at this
  have hkl_eq : (klDiv ρ μ).toReal = ∫ x, p x * log (p x) ∂μ := by
    rw [toReal_klDiv hac hllr, probReal_univ, probReal_univ, add_sub_cancel_right,
      integral_congr_ae hllr_ae, hint_eq]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  /-- Step 3: `q = √p` is `C¹` with `‖∇q‖² = ¼ ‖∇ log p‖² p`, so `∫ ‖∇q‖² dμ = ¼ I(ρ|μ)`. -/
  have hGp : Integrable (fun x => ‖gradient (fun y => log (p y)) x‖ ^ 2 * p x) μ :=
    (hint_iff _).mp hI
  have hpd : Differentiable ℝ p := hp.differentiable (by simp)
  have hq : ContDiff ℝ 1 fun x => √(p x) := hp.sqrt fun x => (hpos x).ne'
  have hq' : ∀ x, HasFDerivAt (fun x => √(p x)) ((1 / (2 * √(p x))) • fderiv ℝ p x) x := fun x =>
    (hpd x).hasFDerivAt.sqrt (hpos x).ne'
  have hlog' : ∀ x, HasFDerivAt (fun y => log (p y)) ((p x)⁻¹ • fderiv ℝ p x) x := fun x =>
    (hpd x).hasFDerivAt.log (hpos x).ne'
  have hnq : ∀ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 =
      1 / 4 * (‖gradient (fun y => log (p y)) x‖ ^ 2 * p x) := fun x => by
    have hpx := hpos x
    have hsq : 0 < √(p x) := Real.sqrt_pos.mpr hpx
    have hsq2 : √(p x) ^ 2 = p x := Real.sq_sqrt hpx.le
    rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, (hq' x).fderiv,
      (hlog' x).fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr hpx)]
    calc (1 / (2 * √(p x)) * ‖fderiv ℝ p x‖) ^ 2
        = ‖fderiv ℝ p x‖ ^ 2 / (4 * √(p x) ^ 2) := by field_simp; ring
      _ = ‖fderiv ℝ p x‖ ^ 2 / (4 * p x) := by rw [hsq2]
      _ = 1 / 4 * (((p x)⁻¹ * ‖fderiv ℝ p x‖) ^ 2 * p x) := by field_simp
  have hq2 : Integrable (fun x => ‖gradient (fun x => √(p x)) x‖ ^ 2) μ := by
    simp_rw [hnq]
    exact hGp.const_mul _
  have hq2_eq : ∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ =
      1 / 4 * ∫ x, ‖gradient (fun y => log (p y)) x‖ ^ 2 ∂ρ := by
    simp_rw [hnq]
    rw [integral_const_mul, hint_eq]
  /-- Step 4: the test functions `g_n = χ_{n+1} √p`. -/
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_cutoff_le (E := E)
  set R : ℕ → ℝ := fun n => (n : ℝ) + 1 with hR_def
  have hRpos : ∀ n, 0 < R n := fun n => by simp only [hR_def]; positivity
  have hε0 : ∀ n, 0 ≤ C / R n := fun n => div_nonneg hC0 (hRpos n).le
  set g : ℕ → E → ℝ := fun n x => cutoff (R n) x * √(p x) with hg_def
  have hg : ∀ n, ContDiff ℝ 1 (g n) := fun n => (contDiff_cutoff _).mul hq
  have hgs : ∀ n, HasCompactSupport (g n) := fun n =>
    (hasCompactSupport_cutoff (hRpos n)).mul_right
  have hgsq : ∀ n x, g n x ^ 2 = cutoff (R n) x ^ 2 * p x := fun n x => by
    simp only [hg_def, mul_pow, Real.sq_sqrt (hpos x).le]
  have hgle : ∀ n x, g n x ^ 2 ≤ p x := fun n x => by
    rw [hgsq]
    have h1 : cutoff (R n) x ^ 2 ≤ 1 := pow_le_one₀ (cutoff_nonneg _ _) (cutoff_le_one _ _)
    calc cutoff (R n) x ^ 2 * p x ≤ 1 * p x := mul_le_mul_of_nonneg_right h1 (hpos x).le
      _ = p x := one_mul _
  have hLSI : ∀ n, ent μ (fun x => g n x ^ 2) ≤ 2 / α * ∫ x, ‖gradient (g n) x‖ ^ 2 ∂μ :=
    fun n => hμ (g n) (hg n) (hgs n)
  /-- Step 5: `Ent_μ(g_n²) → ∫ p log p dμ` by dominated convergence. -/
  have hev : ∀ x : E, ∀ n ≥ ⌈‖x‖⌉₊, g n x ^ 2 = p x := fun x n hn => by
    rw [hgsq, cutoff_eq_one (hRpos n) _, one_pow, one_mul]
    have : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    change ‖x‖ ≤ (n : ℝ) + 1
    linarith
  have hA : Tendsto (fun n => ∫ x, g n x ^ 2 * log (g n x ^ 2) ∂μ) atTop
      (𝓝 (∫ x, p x * log (p x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 1 + |p x * log (p x)|)
      (fun n => ?_) ((integrable_const 1).add hpl.abs) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · have : Continuous fun x => g n x ^ 2 * log (g n x ^ 2) :=
        continuous_mul_log.comp ((hg n).continuous.pow 2)
      exact this.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_mul_log_le_of_le (sq_nonneg _) (hgle n x)
    · exact tendsto_atTop_of_eventually_const fun n hn => by rw [hev x n hn]
  have hB : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 1) := by
    rw [← hp1]
    refine tendsto_integral_of_dominated_convergence p (fun n => ?_) hpi
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have : Continuous fun x => g n x ^ 2 := (hg n).continuous.pow 2
      exact this.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hgle n x
    · exact tendsto_atTop_of_eventually_const fun n hn => hev x n hn
  have hLHS : Tendsto (fun n => ent μ (fun x => g n x ^ 2)) atTop
      (𝓝 (∫ x, p x * log (p x) ∂μ)) := by
    have h2 : Tendsto (fun n => (∫ x, g n x ^ 2 ∂μ) * log (∫ x, g n x ^ 2 ∂μ)) atTop
        (𝓝 (1 * log 1)) :=
      (continuous_mul_log.tendsto 1).comp hB
    rw [log_one, mul_zero] at h2
    have h3 := hA.sub h2
    rw [sub_zero] at h3
    exact h3
  /-- Step 6: `‖∇g_n‖² ≤ ‖∇q‖² + (C/R_n)(p + ‖∇q‖²) + (C/R_n)² p`, integrated. -/
  have hnorm : ∀ n x, ‖gradient (g n) x‖ ≤
      ‖gradient (fun x => √(p x)) x‖ + √(p x) * (C / R n) := fun n x => by
    have hd : HasFDerivAt (g n)
        (cutoff (R n) x • fderiv ℝ (fun x => √(p x)) x + √(p x) • fderiv ℝ (cutoff (R n)) x) x :=
      (((contDiff_cutoff (R n)).differentiable (by simp)) x).hasFDerivAt.mul
        (hq.differentiable (by simp) x).hasFDerivAt
    rw [norm_gradient_eq_norm_fderiv, hd.fderiv, norm_gradient_eq_norm_fderiv]
    calc ‖cutoff (R n) x • fderiv ℝ (fun x => √(p x)) x + √(p x) • fderiv ℝ (cutoff (R n)) x‖
        ≤ ‖cutoff (R n) x • fderiv ℝ (fun x => √(p x)) x‖ +
          ‖√(p x) • fderiv ℝ (cutoff (R n)) x‖ := norm_add_le _ _
      _ = cutoff (R n) x * ‖fderiv ℝ (fun x => √(p x)) x‖ +
          √(p x) * ‖fderiv ℝ (cutoff (R n)) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (cutoff_nonneg _ _), abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ‖fderiv ℝ (fun x => √(p x)) x‖ + √(p x) * (C / R n) :=
          add_le_add (mul_le_mul_of_nonneg_right (cutoff_le_one _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hC _ (hRpos n) x) (Real.sqrt_nonneg _))
      _ = _ := by rw [one_mul]
  have hBle : ∀ n x, ‖gradient (g n) x‖ ^ 2 ≤ ‖gradient (fun x => √(p x)) x‖ ^ 2 +
      C / R n * (p x + ‖gradient (fun x => √(p x)) x‖ ^ 2) + (C / R n) ^ 2 * p x := fun n x => by
    have hq0 : 0 ≤ √(p x) := Real.sqrt_nonneg _
    have hsq2 : √(p x) ^ 2 = p x := Real.sq_sqrt (hpos x).le
    have h2 : ‖gradient (g n) x‖ ^ 2 ≤
        (‖gradient (fun x => √(p x)) x‖ + √(p x) * (C / R n)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm n x) 2
    have h3 : 2 * ‖gradient (fun x => √(p x)) x‖ * √(p x) ≤
        ‖gradient (fun x => √(p x)) x‖ ^ 2 + √(p x) ^ 2 := two_mul_le_add_sq _ _
    have h4 := hε0 n
    calc ‖gradient (g n) x‖ ^ 2
        ≤ (‖gradient (fun x => √(p x)) x‖ + √(p x) * (C / R n)) ^ 2 := h2
      _ = ‖gradient (fun x => √(p x)) x‖ ^ 2 +
          C / R n * (2 * ‖gradient (fun x => √(p x)) x‖ * √(p x)) +
          (C / R n) ^ 2 * √(p x) ^ 2 := by ring
      _ ≤ ‖gradient (fun x => √(p x)) x‖ ^ 2 +
          C / R n * (‖gradient (fun x => √(p x)) x‖ ^ 2 + √(p x) ^ 2) +
          (C / R n) ^ 2 * √(p x) ^ 2 := by gcongr
      _ = _ := by rw [hsq2]; ring
  have hBint : ∀ n, Integrable (fun x => ‖gradient (fun x => √(p x)) x‖ ^ 2 +
      C / R n * (p x + ‖gradient (fun x => √(p x)) x‖ ^ 2) + (C / R n) ^ 2 * p x) μ := fun n =>
    (hq2.add ((hpi.add hq2).const_mul _)).add (hpi.const_mul _)
  have hRHS : ∀ n, ∫ x, ‖gradient (g n) x‖ ^ 2 ∂μ ≤
      (∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ) +
        C / R n * (1 + (∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ)) +
        (C / R n) ^ 2 * 1 := fun n => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hBint n)
      (ae_of_all _ (hBle n))).trans_eq ?_
    have hi4 : Integrable (fun x => p x + ‖gradient (fun x => √(p x)) x‖ ^ 2) μ := hpi.add hq2
    have hi3 : Integrable (fun x => C / R n * (p x + ‖gradient (fun x => √(p x)) x‖ ^ 2)) μ :=
      hi4.const_mul _
    have hi1 : Integrable (fun x => ‖gradient (fun x => √(p x)) x‖ ^ 2 +
        C / R n * (p x + ‖gradient (fun x => √(p x)) x‖ ^ 2)) μ := hq2.add hi3
    have hi2 : Integrable (fun x => (C / R n) ^ 2 * p x) μ := hpi.const_mul _
    rw [integral_add hi1 hi2, integral_add hq2 hi3, integral_const_mul, integral_const_mul,
      integral_add hpi hq2, hp1]
  /-- Step 7: pass to the limit in the LSI. -/
  have hε : Tendsto (fun n => C / R n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => 2 / α * ((∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ) +
        C / R n * (1 + (∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ)) + (C / R n) ^ 2 * 1))
      atTop (𝓝 (2 / α * ((∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ) +
        0 * (1 + (∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ)) + 0 ^ 2 * 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (hε.mul tendsto_const_nhds)).add
      ((hε.pow 2).mul tendsto_const_nhds))
  have hfinal : ∫ x, p x * log (p x) ∂μ ≤
      2 / α * ((∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ) +
        0 * (1 + (∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ)) + 0 ^ 2 * 1) :=
    le_of_tendsto_of_tendsto' hLHS hlim fun n =>
      (hLSI n).trans (mul_le_mul_of_nonneg_left (hRHS n) (by positivity))
  rw [hkl_eq]
  calc ∫ x, p x * log (p x) ∂μ ≤ 2 / α * (∫ x, ‖gradient (fun x => √(p x)) x‖ ^ 2 ∂μ) := by
        simpa using hfinal
    _ = 1 / (2 * α) * ∫ x, ‖gradient (fun y => log (p y)) x‖ ^ 2 ∂ρ := by
        rw [hq2_eq]
        field_simp
        ring

/-- **(L1): the KL form of the log-Sobolev inequality.** If `μ` satisfies `LSI(α)` then
`KL(ρ‖μ) ≤ (1/(2α)) I(ρ|μ)` for every probability measure `ρ` with a smooth density with respect
to `μ`.  (The statement of `Dynamics/Convergence.lean`, with the additional hypotheses
`ProperSpace E` and `OpensMeasurableSpace E`.) -/
@[blueprint "lem:lsi-kl-form-proof"
  (statement := /-- \emph{(L1.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$ on a finite-dimensional
    space and $\rho\ll\mu$ is a probability measure with a smooth density and
    $\KL(\rho\|\mu)<\infty$, then $\KL(\rho\|\mu)\le\frac1{2\alpha}I(\rho|\mu)$. -/)
  (proof := /-- Lemma~\ref{lem:lsi-kl-form-density} applied to the density defining
    $I(\rho|\mu)$. -/)]
theorem SatisfiesLSI.satisfiesLSIKL {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (h : SatisfiesLSI μ α) : SatisfiesLSIKL μ α := by
  intro ρ hρ hsd hkl
  unfold relativeFisher
  rw [dif_pos hsd]
  obtain ⟨hp, hpos, hρeq, hI⟩ := hsd.choose_spec
  exact toReal_klDiv_withDensity_le hα h hp hpos hρeq hI hkl

end KLForm

end LeanTends2Ridgelet.LogSobolev
