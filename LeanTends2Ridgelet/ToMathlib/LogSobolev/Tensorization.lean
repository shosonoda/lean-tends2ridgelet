import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Defs

/-!
# Tensorization of the log-Sobolev inequality

The standard fact (F2) of the paper: if `μ₁` satisfies `LSI(α₁)` and `μ₂` satisfies `LSI(α₂)`,
then `μ₁ ⊗ μ₂`, as a measure on the Euclidean product `WithLp 2 (E₁ × E₂)`, satisfies
`LSI(min α₁ α₂)` (Bakry–Gentil–Ledoux, Prop. 5.2.7; `satisfiesLSI_map_toLp_prod`, and
`satisfiesLSI_prod` for the parameter space `Θ = ℝ × Z` of the paper).

The proof has three ingredients:

* the subadditivity of the entropy on a product (`ent_prod_le`):
  `Ent_{μ⊗ν}(f) ≤ ∫ Ent_μ(f(·,y)) dν(y) + ∫ Ent_ν(f(x,·)) dμ(x)` for bounded measurable
  `f ≥ 0`.  With `F(y) = ∫ f(x,y) dμ(x)` one has the chain rule
  `Ent_{μ⊗ν}(f) = ∫ Ent_μ(f(·,y)) dν(y) + Ent_ν(F)` (Fubini), and `Ent_ν(F) ≤ ∫ Ent_ν(f(x,·)) dμ(x)`
  by the variational formula: with `h = log (max (F/∫F) e^{−M})`, `∫ e^h dν ≤ 1 + e^{−M}`,
  `Ent_ν(F) ≤ ∫ F h dν = ∫∫ f h` and `∫ f(x,·) h dν ≤ Ent_ν(f(x,·)) + (∫ f(x,·) dν) e^{−M}`
  (`integral_mul_le_ent`); let `M → ∞`;
* the splitting of the gradient on `WithLp 2 (E₁ × E₂)`:
  `‖∇g(x,y)‖² = ‖∇_x g(·,y)(x)‖² + ‖∇_y g(x,·)(y)‖²` (`norm_gradient_sq_eq_add`), where
  the partial gradients are the components of the gradient (`gradient_left_eq_fst`,
  `gradient_right_eq_snd`);
* the slices `g(·,y)`, `g(x,·)` of a `C¹` test function with compact support are `C¹` test
  functions with compact support on the factors (`hasCompactSupport_left`, ...).

This material belongs upstream (Mathlib).
-/

namespace LeanTends2Ridgelet.LogSobolev

open MeasureTheory Real Filter
open scoped ENNReal Topology

/-! ### Subadditivity of the entropy on a product -/

section Subadditivity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

omit [MeasurableSpace Y] in
/-- A bounded measurable function is integrable against a finite measure. -/
theorem integrable_of_measurable_of_abs_le [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Subadditivity of the entropy on a product** (Bakry–Gentil–Ledoux, Prop. 5.2.7). For a
bounded measurable `f ≥ 0` on `X × Y`,
`Ent_{μ⊗ν}(f) ≤ ∫ Ent_μ(f(·,y)) dν(y) + ∫ Ent_ν(f(x,·)) dμ(x)`. -/
@[blueprint "lem:lsi-ent-subadditive"
  (statement := /-- For probability measures $\mu,\nu$ and a bounded measurable $f\ge0$ on
    $X\times Y$,
    \[
      \Ent_{\mu\otimes\nu}(f)\le\int\Ent_\mu(f(\cdot,y))\dd\nu(y)+\int\Ent_\nu(f(x,\cdot))\dd\mu(x).
    \] -/)
  (proof := /-- With $F(y)=\int f(x,y)\dd\mu(x)$ and $a=\int f\dd\mu\otimes\nu$, Fubini gives
    $\Ent_{\mu\otimes\nu}(f)=\int\Ent_\mu(f(\cdot,y))\dd\nu(y)+\Ent_\nu(F)$. For $M>0$ let
    $h=\log\max\{F/a,e^{-M}\}$, so that $\int e^h\dd\nu\le1+e^{-M}$ and
    $\Ent_\nu(F)\le\int Fh\dd\nu=\int\!\!\int f(x,y)h(y)\dd\nu(y)\dd\mu(x)$. By the variational
    inequality $\int f(x,\cdot)h\dd\nu\le\Ent_\nu(f(x,\cdot))+e^{-M}\int f(x,\cdot)\dd\nu$
    (Lemma~\ref{lem:lsi-ent-ge-sup}), hence $\Ent_\nu(F)\le\int\Ent_\nu(f(x,\cdot))\dd\mu(x)
    +ae^{-M}$; let $M\to\infty$. -/)]
theorem ent_prod_le {f : X × Y → ℝ} (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {C : ℝ}
    (hC : ∀ p, f p ≤ C) :
    ent (μ.prod ν) f ≤ ∫ y, ent μ (fun x => f (x, y)) ∂ν + ∫ x, ent ν (fun y => f (x, y)) ∂μ := by
  /-- Step 0: boundedness and integrability of `f`, `f log f` and of the slices. -/
  have habs : ∀ p, |f p| ≤ C := fun p => by rw [abs_of_nonneg (hf0 p)]; exact hC p
  have hlog : ∀ p, |f p * log (f p)| ≤ 1 + |C * log C| := fun p =>
    abs_mul_log_le_of_le (hf0 p) (hC p)
  have hfl_m : Measurable fun p => f p * log (f p) := hf.mul hf.log
  have hfi : Integrable f (μ.prod ν) := integrable_of_measurable_of_abs_le hf habs
  have hfl : Integrable (fun p => f p * log (f p)) (μ.prod ν) :=
    integrable_of_measurable_of_abs_le hfl_m hlog
  have hsl_m : ∀ x, Measurable fun y => f (x, y) := fun x => hf.comp measurable_prodMk_left
  have hsl_i : ∀ x, Integrable (fun y => f (x, y)) ν := fun x =>
    integrable_of_measurable_of_abs_le (hsl_m x) fun y => habs (x, y)
  have hsl_l : ∀ x, Integrable (fun y => f (x, y) * log (f (x, y))) ν := fun x =>
    integrable_of_measurable_of_abs_le ((hsl_m x).mul (hsl_m x).log) fun y => hlog (x, y)
  have hsr_i : ∀ y, Integrable (fun x => f (x, y)) μ := fun y =>
    integrable_of_measurable_of_abs_le (hf.comp measurable_prodMk_right) fun x => habs (x, y)
  have hsr_l : ∀ y, Integrable (fun x => f (x, y) * log (f (x, y))) μ := fun y =>
    integrable_of_measurable_of_abs_le (hfl_m.comp measurable_prodMk_right) fun x => hlog (x, y)
  /-- Step 1: the marginal `F(y) = ∫ f(x,y) dμ(x)` and the slice masses `a(x) = ∫ f(x,y) dν(y)`. -/
  set F : Y → ℝ := fun y => ∫ x, f (x, y) ∂μ with hF_def
  set a : X → ℝ := fun x => ∫ y, f (x, y) ∂ν with ha_def
  have hF_m : Measurable F := (hf.stronglyMeasurable.integral_prod_left').measurable
  have ha_m : Measurable a := (hf.stronglyMeasurable.integral_prod_right').measurable
  have hF0 : ∀ y, 0 ≤ F y := fun y => integral_nonneg fun x => hf0 (x, y)
  have hFC : ∀ y, F y ≤ C := fun y => by
    calc F y ≤ ∫ _, C ∂μ := integral_mono (hsr_i y) (integrable_const _) fun x => hC (x, y)
      _ = C := by simp
  have ha0 : ∀ x, 0 ≤ a x := fun x => integral_nonneg fun y => hf0 (x, y)
  have haC : ∀ x, a x ≤ C := fun x => by
    calc a x ≤ ∫ _, C ∂ν := integral_mono (hsl_i x) (integrable_const _) fun y => hC (x, y)
      _ = C := by simp
  have hF_i : Integrable F ν := integrable_of_measurable_of_abs_le hF_m fun y => by
    rw [abs_of_nonneg (hF0 y)]; exact hFC y
  have hFl_i : Integrable (fun y => F y * log (F y)) ν :=
    integrable_of_measurable_of_abs_le (hF_m.mul hF_m.log) fun y =>
      abs_mul_log_le_of_le (hF0 y) (hFC y)
  have ha_i : Integrable a μ := integrable_of_measurable_of_abs_le ha_m fun x => by
    rw [abs_of_nonneg (ha0 x)]; exact haC x
  have hal_i : Integrable (fun x => a x * log (a x)) μ :=
    integrable_of_measurable_of_abs_le (ha_m.mul ha_m.log) fun x =>
      abs_mul_log_le_of_le (ha0 x) (haC x)
  have htot : ∫ p, f p ∂μ.prod ν = ∫ y, F y ∂ν := integral_prod_symm f hfi
  have htot' : ∫ p, f p ∂μ.prod ν = ∫ x, a x ∂μ := integral_prod f hfi
  /-- Step 2: the chain rule `Ent_{μ⊗ν}(f) = ∫ Ent_μ(f(·,y)) dν(y) + Ent_ν(F)`. -/
  have hchain : ent (μ.prod ν) f = ∫ y, ent μ (fun x => f (x, y)) ∂ν + ent ν F := by
    have h1 : ∫ y, ent μ (fun x => f (x, y)) ∂ν =
        ∫ y, ∫ x, f (x, y) * log (f (x, y)) ∂μ ∂ν - ∫ y, F y * log (F y) ∂ν := by
      rw [← integral_sub hfl.integral_prod_right hFl_i]
      rfl
    rw [h1]
    unfold ent
    rw [integral_prod_symm _ hfl, htot]
    ring
  /-- Step 3: `Ent_ν(F) ≤ ∫ Ent_ν(f(x,·)) dμ(x)`. -/
  have hsub : ent ν F ≤ ∫ x, ent ν (fun y => f (x, y)) ∂μ := by
    have hent_i : Integrable (fun x => ent ν (fun y => f (x, y))) μ := by
      have : (fun x => ent ν (fun y => f (x, y))) =
          fun x => (∫ y, f (x, y) * log (f (x, y)) ∂ν) - a x * log (a x) := rfl
      rw [this]
      exact hfl.integral_prod_left.sub hal_i
    have hent_nn : ∀ x, 0 ≤ ent ν (fun y => f (x, y)) := fun x =>
      ent_nonneg (fun y => hf0 (x, y)) (hsl_i x) (hsl_l x)
    set A := ∫ y, F y ∂ν with hA_def
    have hA0 : 0 ≤ A := integral_nonneg hF0
    rcases hA0.eq_or_lt with hA | hA
    · /-- If `∫ F dν = 0` then `F = 0` a.e. and `Ent_ν(F) = 0`. -/
      have hF0' : F =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hF0 hF_i).mp hA.symm
      rw [ent_of_ae_eq_zero hF0']
      exact integral_nonneg hent_nn
    · /-- Otherwise, for `M : ℝ`, let `h = log (max (F/A) e^{−M})`. -/
      have key : ∀ M : ℝ, ent ν F ≤ ∫ x, ent ν (fun y => f (x, y)) ∂μ + A * exp (-M) := by
        intro M
        set h : Y → ℝ := fun y => log (max (F y / A) (exp (-M))) with hh_def
        have hmax_pos : ∀ y, 0 < max (F y / A) (exp (-M)) := fun y =>
          lt_max_of_lt_right (exp_pos _)
        have hh_m : Measurable h := ((hF_m.div_const _).max measurable_const).log
        have hh_lo : ∀ y, -M ≤ h y := fun y => by
          have := log_le_log (exp_pos (-M)) (le_max_right (F y / A) (exp (-M)))
          rwa [log_exp] at this
        have hh_hi : ∀ y, h y ≤ log (max (C / A) (exp (-M))) := fun y =>
          log_le_log (hmax_pos y) (max_le_max (div_le_div_of_nonneg_right (hFC y) hA.le) le_rfl)
        have hh_bd : ∀ y, |h y| ≤ |M| + |log (max (C / A) (exp (-M)))| := fun y => by
          rw [abs_le]
          constructor
          · linarith [hh_lo y, le_abs_self M, abs_nonneg (log (max (C / A) (exp (-M))))]
          · linarith [hh_hi y, le_abs_self (log (max (C / A) (exp (-M)))), abs_nonneg M]
        have hexp_le : ∀ y, exp (h y) ≤ F y / A + exp (-M) := fun y => by
          rw [hh_def]
          change exp (log (max (F y / A) (exp (-M)))) ≤ F y / A + exp (-M)
          rw [exp_log (hmax_pos y)]
          exact max_le (le_add_of_nonneg_right (exp_pos _).le)
            (le_add_of_nonneg_left (div_nonneg (hF0 y) hA.le))
        have hexp_m : Measurable fun y => exp (h y) := hh_m.exp
        have hexp_i : Integrable (fun y => exp (h y)) ν :=
          integrable_of_measurable_of_abs_le hexp_m fun y => by
            rw [abs_of_pos (exp_pos _)]
            exact (hexp_le y).trans (add_le_add (div_le_div_of_nonneg_right (hFC y) hA.le) le_rfl)
        /-- `∫ e^h dν ≤ 1 + e^{−M}`. -/
        have hexp_int : ∫ y, exp (h y) ∂ν ≤ 1 + exp (-M) := by
          calc ∫ y, exp (h y) ∂ν ≤ ∫ y, (F y / A + exp (-M)) ∂ν :=
                integral_mono hexp_i ((hF_i.div_const _).add (integrable_const _)) hexp_le
            _ = 1 + exp (-M) := by
                rw [integral_add (hF_i.div_const _) (integrable_const _), integral_div, ← hA_def,
                  div_self hA.ne', integral_const, probReal_univ, one_smul]
        /-- `Ent_ν(F) ≤ ∫ F h dν`. -/
        have h1 : ent ν F ≤ ∫ y, F y * h y ∂ν := by
          have hpt : ∀ y, F y * log (F y) - F y * log A ≤ F y * h y := fun y => by
            rcases (hF0 y).eq_or_lt with hFy | hFy
            · rw [← hFy]; simp
            · rw [← mul_sub, ← log_div hFy.ne' hA.ne']
              exact mul_le_mul_of_nonneg_left
                (log_le_log (div_pos hFy hA) (le_max_left _ _)) (hF0 y)
          have hFh_i : Integrable (fun y => F y * h y) ν :=
            hF_i.bdd_mul hh_m.aestronglyMeasurable (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs]; exact hh_bd y) |>.congr (ae_of_all _ fun y => mul_comm _ _)
          calc ent ν F = ∫ y, (F y * log (F y) - F y * log A) ∂ν := by
                unfold ent
                rw [integral_sub hFl_i (hF_i.mul_const _), integral_mul_const, ← hA_def]
            _ ≤ ∫ y, F y * h y ∂ν :=
                integral_mono (hFl_i.sub (hF_i.mul_const _)) hFh_i hpt
        /-- `∫ F h dν = ∫∫ f(x,y) h(y) dν(y) dμ(x)` (Fubini). -/
        have hfh_i : Integrable (fun p : X × Y => f p * h p.2) (μ.prod ν) :=
          hfi.bdd_mul (hh_m.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => by
              rw [Real.norm_eq_abs]; exact hh_bd p.2) |>.congr (ae_of_all _ fun p => mul_comm _ _)
        have h2 : ∫ y, F y * h y ∂ν = ∫ x, ∫ y, f (x, y) * h y ∂ν ∂μ := by
          rw [← integral_prod _ hfh_i, integral_prod_symm _ hfh_i]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          change F y * h y = ∫ x, f (x, y) * h y ∂μ
          rw [integral_mul_const]
        /-- For each `x`, `∫ f(x,·) h dν ≤ Ent_ν(f(x,·)) + a(x) e^{−M}`. -/
        have h3 : ∀ x, ∫ y, f (x, y) * h y ∂ν ≤ ent ν (fun y => f (x, y)) + a x * exp (-M) := by
          intro x
          have hfxh_i : Integrable (fun y => f (x, y) * h y) ν :=
            (hsl_i x).bdd_mul hh_m.aestronglyMeasurable (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs]; exact hh_bd y) |>.congr (ae_of_all _ fun y => mul_comm _ _)
          have := integral_mul_le_ent (fun y => hf0 (x, y)) (hsl_i x) (hsl_l x) hfxh_i hexp_i
          refine this.trans (add_le_add le_rfl ?_)
          exact mul_le_mul_of_nonneg_left (by linarith [hexp_int]) (ha0 x)
        /-- Integrate over `x`. -/
        have h4 : ∫ x, ∫ y, f (x, y) * h y ∂ν ∂μ ≤
            ∫ x, (ent ν (fun y => f (x, y)) + a x * exp (-M)) ∂μ :=
          integral_mono hfh_i.integral_prod_left (hent_i.add (ha_i.mul_const _)) h3
        rw [integral_add hent_i (ha_i.mul_const _), integral_mul_const, ← htot', htot] at h4
        exact h1.trans (h2.trans_le h4)
      /-- Let `M → ∞`. -/
      have hlim : Tendsto (fun M : ℝ => ∫ x, ent ν (fun y => f (x, y)) ∂μ + A * exp (-M)) atTop
          (𝓝 (∫ x, ent ν (fun y => f (x, y)) ∂μ + A * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_exp_neg_atTop_nhds_zero)
      have := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := ent ν F)) hlim key
      simpa using this
  rw [hchain]
  exact add_le_add le_rfl hsub

end Subadditivity

/-! ### The gradient on the Euclidean product -/

section Gradient

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The inclusion `x ↦ (x, 0)` of `E₁` into the Euclidean product `WithLp 2 (E₁ × E₂)`. -/
noncomputable def inlL2 : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E₁ E₂)

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The inclusion `y ↦ (0, y)` of `E₂` into the Euclidean product `WithLp 2 (E₁ × E₂)`. -/
noncomputable def inrL2 : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E₁ E₂)

omit [CompleteSpace E₁] [CompleteSpace E₂] in
@[simp] theorem inlL2_apply (x : E₁) : inlL2 (E₂ := E₂) x = WithLp.toLp 2 (x, 0) := rfl

omit [CompleteSpace E₁] [CompleteSpace E₂] in
@[simp] theorem inrL2_apply (y : E₂) : inrL2 (E₁ := E₁) y = WithLp.toLp 2 (0, y) := rfl

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The slice map `x ↦ (x, y)` is `C¹` (affine). -/
theorem contDiff_toLp_left (y : E₂) : ContDiff ℝ 1 fun x : E₁ => WithLp.toLp 2 (x, y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.comp (contDiff_prodMk_left y)

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The slice map `y ↦ (x, y)` is `C¹` (affine). -/
theorem contDiff_toLp_right (x : E₁) : ContDiff ℝ 1 fun y : E₂ => WithLp.toLp 2 (x, y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.comp (contDiff_prodMk_right x)

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The derivative of the slice map `x ↦ (x, y)`. -/
theorem hasFDerivAt_toLp_left (y : E₂) (x : E₁) :
    HasFDerivAt (fun x : E₁ => WithLp.toLp 2 (x, y)) (inlL2 (E₂ := E₂)) x := by
  have : (fun x : E₁ => WithLp.toLp 2 (x, y)) = fun x => inlL2 x + WithLp.toLp 2 ((0 : E₁), y) := by
    funext x
    simp [← WithLp.toLp_add]
  rw [this]
  exact inlL2.hasFDerivAt.add_const _

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The derivative of the slice map `y ↦ (x, y)`. -/
theorem hasFDerivAt_toLp_right (x : E₁) (y : E₂) :
    HasFDerivAt (fun y : E₂ => WithLp.toLp 2 (x, y)) (inrL2 (E₁ := E₁)) y := by
  have : (fun y : E₂ => WithLp.toLp 2 (x, y)) = fun y => inrL2 y + WithLp.toLp 2 (x, (0 : E₂)) := by
    funext y
    simp [← WithLp.toLp_add]
  rw [this]
  exact inrL2.hasFDerivAt.add_const _

variable {g : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}

/-- The partial gradient in `x` is the first component of the gradient. -/
theorem gradient_left_eq_fst (hg : DifferentiableAt ℝ g (WithLp.toLp 2 (x, y))) :
    gradient (fun x => g (WithLp.toLp 2 (x, y))) x = (gradient g (WithLp.toLp 2 (x, y))).fst := by
  have h1 : fderiv ℝ (fun x => g (WithLp.toLp 2 (x, y))) x =
      (fderiv ℝ g (WithLp.toLp 2 (x, y))).comp inlL2 :=
    (hg.hasFDerivAt.comp x (hasFDerivAt_toLp_left y x)).fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, h1, ContinuousLinearMap.comp_apply, ← inner_gradient_left, inlL2_apply,
    WithLp.prod_inner_apply]
  simp only [inner_zero_right, add_zero]
  rfl

/-- The partial gradient in `y` is the second component of the gradient. -/
theorem gradient_right_eq_snd (hg : DifferentiableAt ℝ g (WithLp.toLp 2 (x, y))) :
    gradient (fun y => g (WithLp.toLp 2 (x, y))) y = (gradient g (WithLp.toLp 2 (x, y))).snd := by
  have h1 : fderiv ℝ (fun y => g (WithLp.toLp 2 (x, y))) y =
      (fderiv ℝ g (WithLp.toLp 2 (x, y))).comp inrL2 :=
    (hg.hasFDerivAt.comp y (hasFDerivAt_toLp_right x y)).fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, h1, ContinuousLinearMap.comp_apply, ← inner_gradient_left, inrL2_apply,
    WithLp.prod_inner_apply]
  simp only [inner_zero_right, zero_add]
  rfl

/-- **Splitting of the gradient on the Euclidean product:**
`‖∇g(x,y)‖² = ‖∇_x g(·,y)(x)‖² + ‖∇_y g(x,·)(y)‖²`. -/
@[blueprint "lem:lsi-gradient-split"
  (statement := /-- For a differentiable $g$ on the Euclidean product $E_1\times E_2$,
    $|\nabla g(x,y)|^2=|\nabla_xg(\cdot,y)(x)|^2+|\nabla_yg(x,\cdot)(y)|^2$. -/)]
theorem norm_gradient_sq_eq_add (hg : DifferentiableAt ℝ g (WithLp.toLp 2 (x, y))) :
    ‖gradient g (WithLp.toLp 2 (x, y))‖ ^ 2 =
      ‖gradient (fun x => g (WithLp.toLp 2 (x, y))) x‖ ^ 2 +
        ‖gradient (fun y => g (WithLp.toLp 2 (x, y))) y‖ ^ 2 := by
  rw [gradient_left_eq_fst hg, gradient_right_eq_snd hg, WithLp.prod_norm_sq_eq_of_L2]

end Gradient

/-! ### Slices of test functions -/

section Slices

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  {g : WithLp 2 (E₁ × E₂) → ℝ}

/-- The slice `g(·, y)` of a function with compact support has compact support. -/
theorem hasCompactSupport_left (hs : HasCompactSupport g) (y : E₂) :
    HasCompactSupport fun x : E₁ => g (WithLp.toLp 2 (x, y)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hs.image (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂))) fun x hx => ?_
  exact ⟨WithLp.toLp 2 (x, y), subset_tsupport g hx, rfl⟩

/-- The slice `g(x, ·)` of a function with compact support has compact support. -/
theorem hasCompactSupport_right (hs : HasCompactSupport g) (x : E₁) :
    HasCompactSupport fun y : E₂ => g (WithLp.toLp 2 (x, y)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hs.image (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂))) fun y hy => ?_
  exact ⟨WithLp.toLp 2 (x, y), subset_tsupport g hy, rfl⟩

end Slices

/-! ### Tensorization -/

section Tensorization

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [MeasurableSpace E₁] [OpensMeasurableSpace E₁] [SecondCountableTopology E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [MeasurableSpace E₂]
  [OpensMeasurableSpace E₂]

/-- **(F2), tensorization, on a Euclidean product.** If `μ₁` satisfies `LSI(α₁)` and `μ₂`
satisfies `LSI(α₂)`, then `μ₁ ⊗ μ₂`, as a measure on `WithLp 2 (E₁ × E₂)`, satisfies
`LSI(min α₁ α₂)`. -/
@[blueprint "lem:lsi-tensorization-euclidean"
  (statement := /-- \emph{(F2, tensorization.)} If $\mu_1$ satisfies $\mathrm{LSI}(\alpha_1)$
    on $E_1$ and $\mu_2$ satisfies $\mathrm{LSI}(\alpha_2)$ on $E_2$, then $\mu_1\otimes\mu_2$
    satisfies $\mathrm{LSI}(\min\{\alpha_1,\alpha_2\})$ on the Euclidean product
    $E_1\times E_2$. -/)
  (proof := /-- For $g\in C^1_c(E_1\times E_2)$, Lemma~\ref{lem:lsi-ent-subadditive} with
    $f=g^2$, the LSI of $\mu_1$ and $\mu_2$ applied to the slices $g(\cdot,y)$, $g(x,\cdot)$,
    Fubini and Lemma~\ref{lem:lsi-gradient-split} give
    $\Ent_{\mu_1\otimes\mu_2}(g^2)\le\frac2{\alpha_1}\int|\nabla_xg|^2+\frac2{\alpha_2}\int
    |\nabla_yg|^2\le\frac2{\min\{\alpha_1,\alpha_2\}}\int|\nabla g|^2\dd\mu_1\otimes\mu_2$. -/)]
theorem satisfiesLSI_map_toLp_prod {μ₁ : Measure E₁} {μ₂ : Measure E₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (h₁ : SatisfiesLSI μ₁ α₁) (h₂ : SatisfiesLSI μ₂ α₂) :
    SatisfiesLSI ((μ₁.prod μ₂).map (WithLp.toLp 2)) (min α₁ α₂) := by
  intro g hg hs
  have hgc := hg.continuous
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hmin : 0 < min α₁ α₂ := lt_min hα₁ hα₂
  /-- Step 1: the test function `f = g² ∘ toLp` on the product `E₁ × E₂` is bounded measurable. -/
  have hmap : ∀ φ : WithLp 2 (E₁ × E₂) → ℝ, ∫ θ, φ θ ∂(μ₁.prod μ₂).map (WithLp.toLp 2) =
      ∫ p, φ (WithLp.toLp 2 p) ∂μ₁.prod μ₂ := fun φ =>
    integral_map_equiv (MeasurableEquiv.toLp 2 (E₁ × E₂)) φ
  set f : E₁ × E₂ → ℝ := fun p => g (WithLp.toLp 2 p) ^ 2 with hf_def
  clear_value f
  have hcont : Continuous fun p : E₁ × E₂ => g (WithLp.toLp 2 p) :=
    hgc.comp (WithLp.prod_continuous_toLp 2 E₁ E₂)
  have hfm : Measurable f := by
    rw [hf_def]
    exact (hcont.pow 2).measurable
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    rw [hf_def]
    exact sq_nonneg _
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support hs
  have hfC : ∀ p, f p ≤ C ^ 2 := fun p => by
    have := hC (WithLp.toLp 2 p)
    rw [Real.norm_eq_abs] at this
    calc f p = |g (WithLp.toLp 2 p)| ^ 2 := by rw [hf_def, sq_abs]
      _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  /-- Step 2: the entropy on the Euclidean product is the entropy of `f` on `E₁ × E₂`. -/
  have hent : ent ((μ₁.prod μ₂).map (WithLp.toLp 2)) (fun θ => g θ ^ 2) = ent (μ₁.prod μ₂) f := by
    rw [hf_def]
    unfold ent
    rw [hmap, hmap]
  /-- Step 3: the squared partial gradients `G₁`, `G₂` are bounded measurable on `E₁ × E₂`, with
  `G₁ + G₂ = ‖∇g‖² ∘ toLp`. -/
  set G₁ : E₁ × E₂ → ℝ := fun p => ‖(gradient g (WithLp.toLp 2 p)).fst‖ ^ 2 with hG₁_def
  set G₂ : E₁ × E₂ → ℝ := fun p => ‖(gradient g (WithLp.toLp 2 p)).snd‖ ^ 2 with hG₂_def
  clear_value G₁ G₂
  have hgrad_c : Continuous fun p : E₁ × E₂ => gradient g (WithLp.toLp 2 p) :=
    (continuous_gradient hg).comp (WithLp.prod_continuous_toLp 2 E₁ E₂)
  have hofLp_c : Continuous fun p : E₁ × E₂ => WithLp.ofLp (gradient g (WithLp.toLp 2 p)) :=
    (WithLp.prod_continuous_ofLp 2 E₁ E₂).comp hgrad_c
  have hG₁_m : Measurable G₁ := by
    rw [hG₁_def]
    exact ((continuous_fst.comp hofLp_c).norm.pow 2).measurable
  have hG₂_m : Measurable G₂ := by
    rw [hG₂_def]
    exact ((continuous_snd.comp hofLp_c).norm.pow 2).measurable
  have hG₁_nn' : ∀ p, 0 ≤ G₁ p := fun p => by rw [hG₁_def]; positivity
  have hG₂_nn' : ∀ p, 0 ≤ G₂ p := fun p => by rw [hG₂_def]; positivity
  have hK1 : Continuous fun θ : WithLp 2 (E₁ × E₂) => ‖gradient g θ‖ ^ 2 :=
    (continuous_gradient hg).norm.pow 2
  have hK2 : HasCompactSupport fun θ : WithLp 2 (E₁ × E₂) => ‖gradient g θ‖ ^ 2 :=
    (hasCompactSupport_gradient hs).comp_left (g := fun v : WithLp 2 (E₁ × E₂) => ‖v‖ ^ 2)
      (by simp)
  obtain ⟨K, hK⟩ := hK1.bounded_above_of_compact_support hK2
  have hsplit : ∀ p, G₁ p + G₂ p = ‖gradient g (WithLp.toLp 2 p)‖ ^ 2 := fun p => by
    rw [hG₁_def, hG₂_def]
    exact (WithLp.prod_norm_sq_eq_of_L2 _).symm
  have hG₁_bd : ∀ p, |G₁ p| ≤ K := fun p => by
    have h := hK (WithLp.toLp 2 p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    rw [abs_of_nonneg (hG₁_nn' p)]
    linarith [hsplit p, hG₂_nn' p]
  have hG₂_bd : ∀ p, |G₂ p| ≤ K := fun p => by
    have h := hK (WithLp.toLp 2 p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    rw [abs_of_nonneg (hG₂_nn' p)]
    linarith [hsplit p, hG₁_nn' p]
  have hG₁_i : Integrable G₁ (μ₁.prod μ₂) := integrable_of_measurable_of_abs_le hG₁_m hG₁_bd
  have hG₂_i : Integrable G₂ (μ₁.prod μ₂) := integrable_of_measurable_of_abs_le hG₂_m hG₂_bd
  /-- Step 4: the LSI of the factors on the slices. -/
  have hsl₁ : ∀ y, ent μ₁ (fun x => f (x, y)) ≤ 2 / α₁ * ∫ x, G₁ (x, y) ∂μ₁ := fun y => by
    have := h₁ (fun x => g (WithLp.toLp 2 (x, y))) (hg.comp (contDiff_toLp_left y))
      (hasCompactSupport_left hs y)
    rw [hf_def]
    refine this.trans (le_of_eq ?_)
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [hG₁_def, gradient_left_eq_fst (hgd _)])
  have hsl₂ : ∀ x, ent μ₂ (fun y => f (x, y)) ≤ 2 / α₂ * ∫ y, G₂ (x, y) ∂μ₂ := fun x => by
    have := h₂ (fun y => g (WithLp.toLp 2 (x, y))) (hg.comp (contDiff_toLp_right x))
      (hasCompactSupport_right hs x)
    rw [hf_def]
    refine this.trans (le_of_eq ?_)
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [hG₂_def, gradient_right_eq_snd (hgd _)])
  have hent₁_nn : ∀ y, 0 ≤ ent μ₁ (fun x => f (x, y)) := fun y =>
    ent_nonneg (fun x => hf0 (x, y))
      (integrable_of_measurable_of_abs_le (hfm.comp measurable_prodMk_right) fun x => by
        rw [abs_of_nonneg (hf0 (x, y))]; exact hfC (x, y))
      (integrable_of_measurable_of_abs_le ((hfm.comp measurable_prodMk_right).mul
        (hfm.comp measurable_prodMk_right).log) fun x =>
          abs_mul_log_le_of_le (hf0 (x, y)) (hfC (x, y)))
  have hent₂_nn : ∀ x, 0 ≤ ent μ₂ (fun y => f (x, y)) := fun x =>
    ent_nonneg (fun y => hf0 (x, y))
      (integrable_of_measurable_of_abs_le (hfm.comp measurable_prodMk_left) fun y => by
        rw [abs_of_nonneg (hf0 (x, y))]; exact hfC (x, y))
      (integrable_of_measurable_of_abs_le ((hfm.comp measurable_prodMk_left).mul
        (hfm.comp measurable_prodMk_left).log) fun y =>
          abs_mul_log_le_of_le (hf0 (x, y)) (hfC (x, y)))
  /-- Step 5: integrate the slice inequalities (Fubini). -/
  have hI₁ : ∫ y, ent μ₁ (fun x => f (x, y)) ∂μ₂ ≤ 2 / α₁ * ∫ p, G₁ p ∂μ₁.prod μ₂ := by
    rw [integral_prod_symm _ hG₁_i, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hent₁_nn) (hG₁_i.integral_prod_right.const_mul _)
      (ae_of_all _ hsl₁)
  have hI₂ : ∫ x, ent μ₂ (fun y => f (x, y)) ∂μ₁ ≤ 2 / α₂ * ∫ p, G₂ p ∂μ₁.prod μ₂ := by
    rw [integral_prod _ hG₂_i, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hent₂_nn) (hG₂_i.integral_prod_left.const_mul _)
      (ae_of_all _ hsl₂)
  /-- Step 6: conclude with `2/α₁, 2/α₂ ≤ 2/min α₁ α₂` and the splitting of the gradient. -/
  have hG₁_nn : 0 ≤ ∫ p, G₁ p ∂μ₁.prod μ₂ := integral_nonneg hG₁_nn'
  have hG₂_nn : 0 ≤ ∫ p, G₂ p ∂μ₁.prod μ₂ := integral_nonneg hG₂_nn'
  have hc₁ : 2 / α₁ ≤ 2 / min α₁ α₂ :=
    div_le_div_of_nonneg_left (by norm_num) hmin (min_le_left _ _)
  have hc₂ : 2 / α₂ ≤ 2 / min α₁ α₂ :=
    div_le_div_of_nonneg_left (by norm_num) hmin (min_le_right _ _)
  have hgrad : ∫ θ, ‖gradient g θ‖ ^ 2 ∂(μ₁.prod μ₂).map (WithLp.toLp 2) =
      ∫ p, G₁ p ∂μ₁.prod μ₂ + ∫ p, G₂ p ∂μ₁.prod μ₂ := by
    rw [hmap, ← integral_add hG₁_i hG₂_i]
    exact integral_congr_ae (ae_of_all _ fun p => (hsplit p).symm)
  change ent ((μ₁.prod μ₂).map (WithLp.toLp 2)) (fun θ => g θ ^ 2) ≤ _
  rw [hent, hgrad]
  calc ent (μ₁.prod μ₂) f
      ≤ ∫ y, ent μ₁ (fun x => f (x, y)) ∂μ₂ + ∫ x, ent μ₂ (fun y => f (x, y)) ∂μ₁ :=
        ent_prod_le hfm hf0 hfC
    _ ≤ 2 / α₁ * ∫ p, G₁ p ∂μ₁.prod μ₂ + 2 / α₂ * ∫ p, G₂ p ∂μ₁.prod μ₂ := add_le_add hI₁ hI₂
    _ ≤ 2 / min α₁ α₂ * ∫ p, G₁ p ∂μ₁.prod μ₂ + 2 / min α₁ α₂ * ∫ p, G₂ p ∂μ₁.prod μ₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hc₁ hG₁_nn) (mul_le_mul_of_nonneg_right hc₂ hG₂_nn)
    _ = 2 / min α₁ α₂ * (∫ p, G₁ p ∂μ₁.prod μ₂ + ∫ p, G₂ p ∂μ₁.prod μ₂) := by ring

end Tensorization

/-! ### The parameter space `Θ = ℝ × Z` -/

section Param

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- **(F2), tensorization.** If `μ₁` (on `ℝ`) satisfies `LSI(α₁)` and `μ₂` (on `Z`) satisfies
`LSI(α₂)`, then `μ₁ ⊗ μ₂`, as a measure on the Euclidean space `Θ = ℝ × Z`, satisfies
`LSI(min α₁ α₂)`.  (The statement of `Dynamics/LSI.lean`, with the additional hypothesis
`OpensMeasurableSpace Z`.) -/
@[blueprint "lem:lsi-tensorization-param"
  (statement := /-- \emph{(F2, tensorization.)} If $\mu_1$ satisfies $\mathrm{LSI}(\alpha_1)$ and
    $\mu_2$ satisfies $\mathrm{LSI}(\alpha_2)$, then $\mu_1\otimes\mu_2$ satisfies
    $\mathrm{LSI}(\min\{\alpha_1,\alpha_2\})$ on $\Theta=\R\times Z$. -/)]
theorem satisfiesLSI_prod {μ₁ : Measure ℝ} {μ₂ : Measure Z} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (h₁ : SatisfiesLSI μ₁ α₁) (h₂ : SatisfiesLSI μ₂ α₂) :
    SatisfiesLSI (toEuclidean (μ₁.prod μ₂)) (min α₁ α₂) :=
  satisfiesLSI_map_toLp_prod hα₁ hα₂ h₁ h₂

end Param

end LeanTends2Ridgelet.LogSobolev
