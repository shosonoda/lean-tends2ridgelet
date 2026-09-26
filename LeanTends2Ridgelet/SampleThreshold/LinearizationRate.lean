import Mathlib
import Architect
import LeanTends2Ridgelet.SampleThreshold.Linearization

/-!
# The improved rate on the good event (Section 5, `subsec:improved-rate`, the probabilistic part)

The deterministic theorem `thm:m3-double-prime` of `SampleThreshold/Linearization.lean` bounds
`𝒦_N`, `‖h‖_N`, `‖h‖`, `‖ρ_N^* − ρ^*‖_TV`, `sup_z |m_N − m^*|` and `sup_x |h|` on the event
`Ω_δ = {G_N ≤ η'} ∩ {H_N ≤ η''}`.  This module supplies the probabilistic and the rate part:

* `lem:good-event-probability` (and the general form with `E_* = M₁ + Ymax`): `G_N` and `H_N`
  are measurable functions of the sample and `P(Ω_δ) ≥ 1 − δ`, by `lem:GN`, `lem:HN` at level
  `δ/2` and a union bound;
* `lem:eta-prime-rate`, `lem:eta-double-prime-rate`, `lem:N-B-threshold`: the `√N` forms
  `η'_N ≤ E_* D'(δ)/√N`, `η''_N ≤ D''(δ)/√N` under the complexity bounds
  `Rad_N(Φ) ≤ C_P √((m+1)/N)`, `Rad_N(Ψ) ≤ C'_P √((m+1)/N)`, and the sample threshold
  `N ≥ 64 c_1⁴ D''(δ)²` that gives `c_1² η''_N ≤ 1/8`;
* `thm:m3-double-prime-rate` (and the general form `thm:m3-double-prime-rate-general`): on
  `Ω_δ` and for `N ≥ N_B(δ)`, `𝒦_N ≤ 121 c_1² E_*² D'(δ)²/(βN)`,
  `‖h‖_N, ‖h‖ ≤ 11 c_1 E_* D'(δ)/√N`, `‖ρ_N^* − ρ^*‖_TV ≤ 11 c_1 E_* D'(δ)/(2√(βN))`,
  `sup_z |m_N − m^*| ≤ 12 c_1 E_* D'(δ)/(λ√N)` and `sup_x |h| ≤ 12 c_1² E_* D'(δ)/√N`.

The joint schedules of `N` and `(λ, β)` (`Rates/JointSchedule.lean`) are built on
`linGoodEvent_prob'` and `m3_double_prime_rate'`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-! ### Measurability of the uniform deviations and the probability of `Ω_δ` -/

section Probability

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (Φ : Feature X Z)
  [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z] [Nonempty Z]
  (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]

/-- `G_N` is a measurable function of the sample, for a bounded measurable `e` (the supremum
over `z` equals the supremum over a countable dense sequence). -/
theorem measurable_residualDev (hcont : ∀ x, Continuous fun z => Φ z x) {e : X × ℝ → ℝ}
    (hem : Measurable e) {E : ℝ} (he : ∀ p, |e p| ≤ E) (N : ℕ) :
    Measurable fun ω : Fin N → X × ℝ => residualDev Φ Q e ω := by
  have hmeas : ∀ z, Measurable (residualClass Φ e z) := fun z =>
    ((Φ.measurable_curry z).comp measurable_fst).mul hem
  have hbound : ∀ (z : Z) (p : X × ℝ), |residualClass Φ e z p| ≤ E := fun z p => by
    simp only [residualClass]
    rw [abs_mul]
    exact (mul_le_mul (Φ.abs_apply_le_one _ _) (he _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul E)
  have hcont' : ∀ p, Continuous fun z => residualClass Φ e z p := fun p =>
    (hcont p.1).mul continuous_const
  have hdr := uniformDeviation_denseRestriction N (residualClass Φ e) hmeas id measurable_id
    hbound hcont' Q
  have heq : (fun ω : Fin N → X × ℝ => residualDev Φ Q e ω) =
      fun ω => uniformDeviation N (denseRestriction (residualClass Φ e)) Q id (id ∘ ω) := by
    funext ω
    rw [residualDev_eq, hdr]
  rw [heq]
  unfold uniformDeviation
  refine Measurable.iSup fun n => (Measurable.sub ?_ measurable_const).abs
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
  simp only [Function.comp_apply, id_eq]
  exact (hmeas _).comp (measurable_pi_apply k)

/-- `H_N` is a measurable function of the sample. -/
theorem measurable_productDev (hcont : ∀ x, Continuous fun z => Φ z x) (N : ℕ) :
    Measurable fun ω : Fin N → X × ℝ => productDev Φ Q ω := by
  have hmeas : ∀ p : Z × Z, Measurable (productClass Φ p) := fun p =>
    (Φ.measurable_curry p.1).mul (Φ.measurable_curry p.2)
  have hbound : ∀ (p : Z × Z) (x : X), |productClass Φ p x| ≤ 1 := fun p x => by
    rw [productClass_apply, abs_mul]
    exact mul_le_one₀ (Φ.abs_apply_le_one _ _) (abs_nonneg _) (Φ.abs_apply_le_one _ _)
  have hcont' : ∀ x, Continuous fun p : Z × Z => productClass Φ p x := fun x =>
    ((hcont x).comp continuous_fst).mul ((hcont x).comp continuous_snd)
  have hdr := uniformDeviation_denseRestriction N (productClass Φ) hmeas Prod.fst measurable_fst
    hbound hcont' Q
  have heq : (fun ω : Fin N → X × ℝ => productDev Φ Q ω) =
      fun ω => uniformDeviation N (denseRestriction (productClass Φ)) Q Prod.fst
        (fun k => (ω k).1) := by
    funext ω
    rw [productDev_eq, hdr]
  rw [heq]
  unfold uniformDeviation
  refine Measurable.iSup fun n => (Measurable.sub ?_ measurable_const).abs
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
  simp only [Function.comp_apply]
  exact (hmeas _).comp (measurable_fst.comp (measurable_pi_apply k))

omit [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty Z] [IsProbabilityMeasure Q] in
/-- `G_N` does not see the sign of `e`. -/
theorem residualDev_neg (e : X × ℝ → ℝ) {N : ℕ} (ω : Fin N → X × ℝ) :
    residualDev Φ Q (fun p => -e p) ω = residualDev Φ Q e ω := by
  unfold residualDev
  refine iSup_congr fun z => ?_
  rw [← abs_neg]
  congr 1
  simp only [mul_neg, Finset.sum_neg_distrib, integral_neg]
  ring

omit [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty Z] in
/-- For an a.e. bounded `e`, `G_N` agrees almost surely with the deviation of the clipped
residual `clip E ∘ e`. -/
theorem residualDev_ae_eq_clip {e : X × ℝ → ℝ} {E : ℝ} (hae : ∀ᵐ p ∂Q, |e p| ≤ E) (N : ℕ) :
    ∀ᵐ ω ∂sampleLaw N Q,
      residualDev Φ Q e ω = residualDev Φ Q (fun p => clip E (e p)) ω := by
  have hgood : ∀ᵐ ω ∂sampleLaw N Q, ∀ k, |e (ω k)| ≤ E :=
    ae_all_iff.mpr fun k => by
      have hm : (sampleLaw N Q).map (fun ω : Fin N → X × ℝ => ω k) = Q :=
        pi_map_eval (Ω := fun _ : Fin N => X × ℝ) (μ := fun _ : Fin N => Q) k
      refine ae_of_ae_map (p := fun q : X × ℝ => |e q| ≤ E)
        (show Measurable fun ω : Fin N → X × ℝ => ω k from measurable_pi_apply k).aemeasurable ?_
      rw [hm]
      exact hae
  have hint : ∀ z, ∫ p, Φ z p.1 * e p ∂Q = ∫ p, Φ z p.1 * clip E (e p) ∂Q := fun z =>
    integral_congr_ae (hae.mono fun p hp => by
      change Φ z p.1 * e p = Φ z p.1 * clip E (e p)
      rw [clip_eq_self hp])
  filter_upwards [hgood] with ω hω
  unfold residualDev
  refine iSup_congr fun z => ?_
  have hsum : ∑ k, Φ z (ω k).1 * e (ω k) = ∑ k, Φ z (ω k).1 * clip E (e (ω k)) :=
    Finset.sum_congr rfl fun k _ => by rw [clip_eq_self (hω k)]
  rw [hint z, hsum]

variable [Nonempty X] {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam)
  (hβ : 0 < β) {Ymax : ℝ} (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst) (hf' : ‖f'‖ ≤ Ymax)
  (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)

include hlam hβ hY hf' hρs hmins

/-- **The event `Ω_δ` has probability at least `1 − δ`** (`lem:GN` and `lem:HN` at level `δ/2`
each, and a union bound). -/
@[blueprint "lem:good-event-probability"
  (statement := /-- Fix $\delta\in(0,1)$ and apply Lemma~\ref{lem:GN} with $\delta_1=\delta/2$ and
    Lemma~\ref{lem:HN} with $\delta_2=\delta/2$: with
    $\eta_N'=2E_*\Rad_N(\Phi)+E_*\sqrt{2\log(4/\delta)/N}$ and
    $\eta_N''=2\Rad_N(\Psi)+\sqrt{2\log(4/\delta)/N}$,
    $\Prob(\Omega_\delta)=\Prob(\{G_N\le\eta_N'\}\cap\{H_N\le\eta_N''\})\ge1-\delta$. -/)]
theorem linGoodEvent_prob (hcont : ∀ x, Continuous fun z => Φ z x) (hYpos : 0 < Ymax) {N : ℕ}
    (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real (linGoodEvent Φ Q (linResidual Φ ρs)
      (etaPrime (Ymax / lam + Ymax) (expectedFeatureRademacher Φ N Q) N δ)
      (etaDoublePrime (expectedProductRademacher Φ N Q) N δ)) := by
  set E := Ymax / lam + Ymax with hE_def
  have hE : 0 < E := by positivity
  set e := linResidual Φ ρs with he_def
  set et : X × ℝ → ℝ := fun p => clip E (e p) with het_def
  have hae : ∀ᵐ p ∂Q, |e p| ≤ E := abs_linResidual_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf' hY
  set η' := etaPrime E (expectedFeatureRademacher Φ N Q) N δ with hη'
  set η'' := etaDoublePrime (expectedProductRademacher Φ N Q) N δ with hη''
  set P := sampleLaw N Q with hP
  set A : Set (Fin N → X × ℝ) := {ω | residualDev Φ Q e ω ≤ η'} with hA
  set A' : Set (Fin N → X × ℝ) := {ω | residualDev Φ Q et ω ≤ η'} with hA'
  set B : Set (Fin N → X × ℝ) := {ω | productDev Φ Q ω ≤ η''} with hB
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ2' : δ / 2 < 1 := by linarith
  have h4 : Real.log (2 / (δ / 2)) = Real.log (4 / δ) := by
    congr 1
    field_simp
    norm_num
  /-- Step 1: `lem:GN` at level `δ/2` for `e = F_{ρ*} − y`. -/
  have hA1 : 1 - δ / 2 ≤ P.real A := by
    have hae' : ∀ᵐ p ∂Q, |p.2 - realization Φ ρs p.1| ≤ E := by
      filter_upwards [hae] with p hp
      rwa [abs_sub_comm]
    have h := residualDev_tail_bound_ae Φ Q hcont (measurable_realization Φ ρs) hE hae' hN hδ2 hδ2'
    have hneg : (fun p : X × ℝ => p.2 - realization Φ ρs p.1) = fun p => -e p := by
      funext p
      simp only [he_def, linResidual]
      ring
    rw [hneg, h4] at h
    refine h.trans (measureReal_mono fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [residualDev_neg] at hω
    exact hω
  /-- Step 2: `lem:HN` at level `δ/2`. -/
  have hB1 : 1 - δ / 2 ≤ P.real B := by
    have h := productDev_tail_bound Φ Q hcont hN hδ2 hδ2'
    rw [h4] at h
    exact h
  /-- Step 3: `A` is null-measurable (a.e. equal to the measurable event of the clipped
  residual) and `B` is measurable. -/
  have hetm : Measurable et := (measurable_clip E).comp (measurable_linResidual Φ ρs)
  have hA'm : MeasurableSet A' :=
    measurableSet_le (measurable_residualDev Φ Q hcont hetm (fun p => abs_clip_le hE.le _) N)
      measurable_const
  have hAA' : A' =ᵐ[P] A := by
    filter_upwards [residualDev_ae_eq_clip Φ Q hae N] with ω hω
    change (residualDev Φ Q et ω ≤ η') = (residualDev Φ Q e ω ≤ η')
    rw [hω]
  have hAnm : NullMeasurableSet A P := hA'm.nullMeasurableSet.congr hAA'
  have hBm : MeasurableSet B :=
    measurableSet_le (measurable_productDev Φ Q hcont N) measurable_const
  have hAc : P.real Aᶜ ≤ δ / 2 := by
    rw [measureReal_compl₀ hAnm, probReal_univ]
    linarith
  have hBc : P.real Bᶜ ≤ δ / 2 := by
    rw [measureReal_compl hBm, probReal_univ]
    linarith
  /-- Step 4: the union bound. -/
  have hunion := measureReal_union_le (μ := P) Aᶜ Bᶜ
  have h1 : 1 ≤ P.real (A ∩ B) + P.real (A ∩ B)ᶜ := by
    have := measureReal_union_le (μ := P) (A ∩ B) (A ∩ B)ᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  rw [Set.compl_inter] at h1
  change 1 - δ ≤ P.real (A ∩ B)
  linarith

omit hlam hβ hY hf' hρs hmins in
/-- **The event `Ω_δ` has probability at least `1 − δ`, for any a.e. bound `E` on the
residual** (the proof of `lem:good-event-probability`, with `sup|e| ≤ E` as a hypothesis). -/
@[blueprint "lem:good-event-probability-of-bound"
  (statement := /-- If $|e|\le E$ $Q$-a.s.\ for some $E>0$, then with
    $\eta_N'=2E\Rad_N(\Phi)+E\sqrt{2\log(4/\delta)/N}$ and
    $\eta_N''=2\Rad_N(\Psi)+\sqrt{2\log(4/\delta)/N}$,
    $\Prob(\{G_N\le\eta_N'\}\cap\{H_N\le\eta_N''\})\ge1-\delta$ (Lemmas~\ref{lem:GN}
    and~\ref{lem:HN} at level $\delta/2$ each, and a union bound). -/)]
theorem linGoodEvent_prob_of_ae_le (hcont : ∀ x, Continuous fun z => Φ z x) {E : ℝ} (hE : 0 < E)
    (hae : ∀ᵐ p ∂Q, |linResidual Φ ρs p| ≤ E) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real (linGoodEvent Φ Q (linResidual Φ ρs)
      (etaPrime E (expectedFeatureRademacher Φ N Q) N δ)
      (etaDoublePrime (expectedProductRademacher Φ N Q) N δ)) := by
  set e := linResidual Φ ρs with he_def
  set et : X × ℝ → ℝ := fun p => clip E (e p) with het_def
  set η' := etaPrime E (expectedFeatureRademacher Φ N Q) N δ with hη'
  set η'' := etaDoublePrime (expectedProductRademacher Φ N Q) N δ with hη''
  set P := sampleLaw N Q with hP
  set A : Set (Fin N → X × ℝ) := {ω | residualDev Φ Q e ω ≤ η'} with hA
  set A' : Set (Fin N → X × ℝ) := {ω | residualDev Φ Q et ω ≤ η'} with hA'
  set B : Set (Fin N → X × ℝ) := {ω | productDev Φ Q ω ≤ η''} with hB
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ2' : δ / 2 < 1 := by linarith
  have h4 : Real.log (2 / (δ / 2)) = Real.log (4 / δ) := by
    congr 1
    field_simp
    norm_num
  /-- Step 1: `lem:GN` at level `δ/2` for `e = F_{ρ*} − y`. -/
  have hA1 : 1 - δ / 2 ≤ P.real A := by
    have hae' : ∀ᵐ p ∂Q, |p.2 - realization Φ ρs p.1| ≤ E := by
      filter_upwards [hae] with p hp
      rwa [abs_sub_comm]
    have h := residualDev_tail_bound_ae Φ Q hcont (measurable_realization Φ ρs) hE hae' hN hδ2 hδ2'
    have hneg : (fun p : X × ℝ => p.2 - realization Φ ρs p.1) = fun p => -e p := by
      funext p
      simp only [he_def, linResidual]
      ring
    rw [hneg, h4] at h
    refine h.trans (measureReal_mono fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [residualDev_neg] at hω
    exact hω
  /-- Step 2: `lem:HN` at level `δ/2`. -/
  have hB1 : 1 - δ / 2 ≤ P.real B := by
    have h := productDev_tail_bound Φ Q hcont hN hδ2 hδ2'
    rw [h4] at h
    exact h
  /-- Step 3: `A` is null-measurable (a.e. equal to the measurable event of the clipped
  residual) and `B` is measurable. -/
  have hetm : Measurable et := (measurable_clip E).comp (measurable_linResidual Φ ρs)
  have hA'm : MeasurableSet A' :=
    measurableSet_le (measurable_residualDev Φ Q hcont hetm (fun p => abs_clip_le hE.le _) N)
      measurable_const
  have hAA' : A' =ᵐ[P] A := by
    filter_upwards [residualDev_ae_eq_clip Φ Q hae N] with ω hω
    change (residualDev Φ Q et ω ≤ η') = (residualDev Φ Q e ω ≤ η')
    rw [hω]
  have hAnm : NullMeasurableSet A P := hA'm.nullMeasurableSet.congr hAA'
  have hBm : MeasurableSet B :=
    measurableSet_le (measurable_productDev Φ Q hcont N) measurable_const
  have hAc : P.real Aᶜ ≤ δ / 2 := by
    rw [measureReal_compl₀ hAnm, probReal_univ]
    linarith
  have hBc : P.real Bᶜ ≤ δ / 2 := by
    rw [measureReal_compl hBm, probReal_univ]
    linarith
  /-- Step 4: the union bound. -/
  have hunion := measureReal_union_le (μ := P) Aᶜ Bᶜ
  have h1 : 1 ≤ P.real (A ∩ B) + P.real (A ∩ B)ᶜ := by
    have := measureReal_union_le (μ := P) (A ∩ B) (A ∩ B)ᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  rw [Set.compl_inter] at h1
  change 1 - δ ≤ P.real (A ∩ B)
  linarith

omit [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty Z] [Nonempty X] hf' in
/-- `|e| ≤ M₁ + Ymax` a.e., for any pointwise bound `|m*| ≤ M₁` on the population coefficient
(`lem:lin-residual-bound` is the instance `M₁ = Ymax/λ`). -/
@[blueprint "lem:lin-residual-bound-general"
  (statement := /-- If $|Y|\le\Ymax$ a.s.\ and $\sup_z|m^*(z)|\le M_1$, then
    $|e|\le M_1+\Ymax$ a.s. ($|F_{\rho^*}|=|S_{\nu^*}m^*|\le M_1$). -/)]
theorem abs_linResidual_le' {M₁ : ℝ} (hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ M₁) :
    ∀ᵐ p ∂Q, |linResidual Φ ρs p| ≤ M₁ + Ymax := by
  filter_upwards [hY] with p hp
  refine (abs_sub _ _).trans (add_le_add ?_ hp)
  rw [realization_eq_synthesisFun_popCoeff Φ Q ν₀ hlam hβ f' ρs hρs hmins]
  exact abs_synthesisFun_le_of_bound Φ _ (measurable_popCoeff Φ Q f' ρs) hM p.1

omit hf' in
/-- **The event `Ω_δ` has probability at least `1 − δ`, with `E_* = M₁ + Ymax`** for any
pointwise bound `|m*| ≤ M₁` on the population coefficient (`lem:good-event-probability` is the
instance `M₁ = Ymax/λ`; `M₁ = B_∞` under (S$_\infty$), `M₁ = c_u/√λ` under (R) give the
improved joint schedules). -/
@[blueprint "lem:good-event-probability-general"
  (statement := /-- If $\sup_z|m^*(z)|\le M_1$, then with $E_*:=M_1+\Ymax$ in $\eta_N'$,
    $\Prob(\Omega_\delta)\ge1-\delta$ (Lemma~\ref{lem:good-event-probability-of-bound} with
    Lemma~\ref{lem:lin-residual-bound-general}). -/)]
theorem linGoodEvent_prob' (hcont : ∀ x, Continuous fun z => Φ z x) (hYpos : 0 < Ymax) {M₁ : ℝ}
    (hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ M₁) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real (linGoodEvent Φ Q (linResidual Φ ρs)
      (etaPrime (M₁ + Ymax) (expectedFeatureRademacher Φ N Q) N δ)
      (etaDoublePrime (expectedProductRademacher Φ N Q) N δ)) := by
  have hM0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM (Classical.arbitrary Z))
  exact linGoodEvent_prob_of_ae_le Φ Q ρs hcont (by positivity)
    (abs_linResidual_le' Φ Q ν₀ hlam hβ hY f' ρs hρs hmins hM) hN hδ0 hδ1

end Probability

/-! ### The `√N` forms: `η'_N ≤ E_* D'(δ)/√N`, `η''_N ≤ D''(δ)/√N`, `N_B(δ)` -/

section Rates

/-- Under `\Rad_N(Φ) ≤ C_P √((m+1)/N)`, `η'_N ≤ E_* D'(δ)/√N` with
`D'(δ) = 2 C_P √(m+1) + √(2 log(4/δ))`. -/
@[blueprint "lem:eta-prime-rate"
  (statement := /-- If $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$ then
    $\eta_N'\le E_*D'(\delta)/\sqrt N$,
    $D'(\delta)=2C_{\mathrm P}\sqrt{m+1}+\sqrt{2\log(4/\delta)}$. -/)]
theorem etaPrime_le {E R C : ℝ} (hE : 0 ≤ E) (m : ℕ) {N : ℕ}
    (hR : R ≤ C * √(((m : ℝ) + 1) / N)) (δ : ℝ) :
    etaPrime E R N δ ≤ E * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) / √N := by
  unfold etaPrime
  rw [Real.sqrt_div' _ (Nat.cast_nonneg N)] at hR
  rw [Real.sqrt_div' _ (Nat.cast_nonneg N)]
  have h : E * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) / √N =
      2 * E * (C * (√((m : ℝ) + 1) / √N)) + E * (√(2 * Real.log (4 / δ)) / √N) := by ring
  rw [h]
  gcongr

/-- Under `\Rad_N(Ψ) ≤ C'_P √((m+1)/N)`, `η''_N ≤ D''(δ)/√N` with
`D''(δ) = 2 C'_P √(m+1) + √(2 log(4/δ))`. -/
@[blueprint "lem:eta-double-prime-rate"
  (statement := /-- If $\Rad_N(\Psi)\le C'_{\mathrm P}\sqrt{(m+1)/N}$ then
    $\eta_N''\le D''(\delta)/\sqrt N$,
    $D''(\delta)=2C'_{\mathrm P}\sqrt{m+1}+\sqrt{2\log(4/\delta)}$. -/)]
theorem etaDoublePrime_le {R' C' : ℝ} (m : ℕ) {N : ℕ} (hR' : R' ≤ C' * √(((m : ℝ) + 1) / N))
    (δ : ℝ) :
    etaDoublePrime R' N δ ≤ (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) / √N := by
  unfold etaDoublePrime
  rw [Real.sqrt_div' _ (Nat.cast_nonneg N)] at hR'
  rw [Real.sqrt_div' _ (Nat.cast_nonneg N)]
  have h : (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) / √N =
      2 * (C' * (√((m : ℝ) + 1) / √N)) + √(2 * Real.log (4 / δ)) / √N := by ring
  rw [h]
  gcongr

/-- **The threshold `N_B(δ)`.** `N ≥ 64 c_1⁴ D''(δ)²` gives `c_1² D''(δ)/√N ≤ 1/8`. -/
@[blueprint "lem:N-B-threshold"
  (statement := /-- For $c\ge0$ and $D''\ge0$, $N\ge64c^4D''{}^2$ implies $c^2D''/\sqrt N\le\frac18$;
    this is the condition $N\ge N_B(\delta)=\lceil64c_1^4D''(\delta)^2\rceil$ of
    Theorem~\ref{thm:m3-double-prime}. -/)]
theorem cOne_sq_mul_div_sqrt_le {c D'' : ℝ} (_hc : 0 ≤ c) (hD : 0 ≤ D'') {N : ℕ}
    (hNB : 64 * c ^ 4 * D'' ^ 2 ≤ N) : c ^ 2 * (D'' / √N) ≤ 1 / 8 := by
  have h8 : 8 * c ^ 2 * D'' ≤ √N := by
    have h : √(64 * c ^ 4 * D'' ^ 2) = 8 * c ^ 2 * D'' := by
      rw [show 64 * c ^ 4 * D'' ^ 2 = (8 * c ^ 2 * D'') ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [← h]
    exact Real.sqrt_le_sqrt hNB
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (N : ℝ)) with h0 | hpos
  · rw [← h0, div_zero, mul_zero]
    norm_num
  · rw [mul_div_assoc', div_le_iff₀ hpos]
    linarith

end Rates

/-! ### `thm:m3-double-prime` on `Ω_δ` in the `√N` form -/

section Corollaries

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {lam β : ℝ}
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hlam : 0 < lam) (hβ : 0 < β)
  {f : X → ℝ} (hf : IsRegressionFunction Q f) {Ymax : ℝ} (hfC : ∀ x, |f x| ≤ Ymax)
  (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (f' : Lp ℝ 2 Q.fst) (hff' : (f' : X → ℝ) =ᵐ[Q.fst] f)
  (hf' : ‖f'‖ ≤ Ymax)
  (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
  (hmins : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ)
  {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ) (ρN : Measure (ℝ × Z)) [IsProbabilityMeasure ρN]
  (hρN : klDiv ρN (gibbsRef lam β ν₀) ≠ ⊤)
  (hminN : ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ ρN ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ)

include hlam hβ hf hfC hY hff' hf' hρs hmins hρN hminN

/-- **`thm:m3-double-prime-rate`, general form.** The orders of `thm:m3-double-prime-rate` with
`c_1 = max{1, 1/λ, M₁/√β}` and `E = M₁ + Ymax` for any pointwise bound `|m*| ≤ M₁` on the
population coefficient (`thm:m3-double-prime-rate` is the instance `M₁ = Ymax/λ`); with
`M₁ = B_∞` or `M₁ = c_u/√λ` this gives the improved joint schedules of `N` and `(λ, β)`. -/
@[blueprint "thm:m3-double-prime-rate-general"
  (statement := /-- Assume the setting of Theorem~\ref{thm:m3-double-prime-general}, the
    complexity bounds $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$,
    $\Rad_N(\Psi)\le C'_{\mathrm P}\sqrt{(m+1)/N}$ and $N\ge64c_1(M_1)^4D''(\delta)^2$. On
    the event $\Omega_\delta$ (with $E:=M_1+\Ymax$ in $\eta'_N$), with
    $D'(\delta)=2C_{\mathrm P}\sqrt{m+1}+\sqrt{2\log(4/\delta)}$:
    $\calK_N\le\frac{121c_1(M_1)^2E^2D'(\delta)^2}{\beta N}$,
    $\|h\|_N,\|h\|\le\frac{11c_1(M_1)ED'(\delta)}{\sqrt N}$,
    $\|\rho_N^*-\rho^*\|_\TV\le\frac{11c_1(M_1)ED'(\delta)}{2\sqrt{\beta N}}$,
    $\sup_z|m_N-m^*|\le\frac{12c_1(M_1)ED'(\delta)}{\lambda\sqrt N}$ and
    $\sup_x|F_{\rho_N^*}-F_{\rho^*}|\le\frac{12c_1(M_1)^2ED'(\delta)}{\sqrt N}$. -/)]
theorem m3_double_prime_rate' {M₁ : ℝ} (hM : ∀ z, |popCoeff Φ Q f' lam ρs z| ≤ M₁)
    {C C' : ℝ} (m : ℕ)
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) {δ : ℝ}
    (hNB : 64 * cOne' lam β M₁ ^ 4 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2 ≤ N)
    (hω : ω ∈ linGoodEvent Φ Q (linResidual Φ ρs)
      (etaPrime (M₁ + Ymax) (expectedFeatureRademacher Φ N Q) N δ)
      (etaDoublePrime (expectedProductRademacher Φ N Q) N δ)) :
    let c₁ := cOne' lam β M₁
    let E := M₁ + Ymax
    let D' := 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))
    jeffreys ρs ρN ≤ 121 * c₁ ^ 2 * E ^ 2 * D' ^ 2 / (β * N) ∧
      empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ≤ 11 * c₁ * E * D' / √N ∧
      √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) ≤ 11 * c₁ * E * D' / √N ∧
      tvDist ρN ρs ≤ 11 * c₁ * E * D' / (2 * √β * √N) ∧
      (∀ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ≤ 12 * c₁ * E * D' / (lam * √N)) ∧
      ∀ x, |linDiff Φ ρN ρs x| ≤ 12 * c₁ ^ 2 * E * D' / √N := by
  intro c₁ E D'
  obtain ⟨hG, hH⟩ := hω
  have hY0 : 0 ≤ Ymax := (norm_nonneg _).trans hf'
  have hM0 : 0 ≤ M₁ := by
    obtain ⟨⟨_, z₀⟩⟩ := Measure.nonempty_of_neZero ρs
    exact (abs_nonneg _).trans (hM z₀)
  have hE0 : 0 ≤ E := add_nonneg hM0 hY0
  have hc1 : 1 ≤ c₁ := one_le_cOne' lam β M₁
  have hc0 : 0 ≤ c₁ := by linarith
  set D'' := 2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)) with hD''
  have hD''0 : 0 ≤ D'' := by
    have := etaDoublePrime_le m hRad' δ
    have h0 : 0 ≤ etaDoublePrime (expectedProductRademacher Φ N Q) N δ :=
      (Real.iSup_nonneg fun q => abs_nonneg _).trans hH
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (N : ℝ)) with h | h
    · exfalso
      rw [← h] at this
      simp only [div_zero] at this
      have hN0 : (N : ℝ) = 0 := by
        have := Real.sqrt_eq_zero'.mp h.symm
        exact_mod_cast le_antisymm this (Nat.cast_nonneg N)
      exact NeZero.ne N (by exact_mod_cast hN0)
    · exact (div_nonneg_iff.mp (h0.trans this)).elim (fun h' => h'.1)
        (fun h' => absurd h'.2 (not_le.mpr h))
  /-- Step 1: the threshold `N ≥ N_B(δ)` gives `c_1² η''_N ≤ 1/8`. -/
  have hN : c₁ ^ 2 * etaDoublePrime (expectedProductRademacher Φ N Q) N δ ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (etaDoublePrime_le m hRad' δ) (sq_nonneg _)).trans
      (cOne_sq_mul_div_sqrt_le hc0 hD''0 hNB)
  obtain ⟨ha, hb, -, hK, htv⟩ := m3_double_prime' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs
    hmins ω ρN hρN hminN hM hG hH hN
  obtain ⟨-, -, hm, hh, -⟩ := m3_convergence_prime' Φ Q ν₀ hlam hβ hf hfC hY f' hff' ρs hρs
    hmins ω ρN hρN hminN hM hG hH hN
  /-- Step 2: `η'_N ≤ E_* D'(δ)/√N`. -/
  set η' := etaPrime E (expectedFeatureRademacher Φ N Q) N δ with hη'
  have hη'le : η' ≤ E * D' / √N := etaPrime_le hE0 m hRad δ
  have hη'0 : 0 ≤ η' := (Real.iSup_nonneg fun z => abs_nonneg _).trans hG
  have hv : 0 ≤ √(β * jeffreys ρs ρN) := Real.sqrt_nonneg _
  have hu0 : 0 ≤ empNorm (fun i => linDiff Φ ρN ρs (ω i).1) := Real.sqrt_nonneg _
  have hsqN : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqN0 : 0 < √(N : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hη'2 : η' ^ 2 ≤ E ^ 2 * D' ^ 2 / N := by
    calc η' ^ 2 ≤ (E * D' / √N) ^ 2 := pow_le_pow_left₀ hη'0 hη'le 2
      _ = E ^ 2 * D' ^ 2 / N := by rw [div_pow, mul_pow, hsqN]
  /-- Step 3: the constants `9, 6, 10, 81` of `thm:m3-double-prime` are rounded to
  `11, 11, 12, 121`. -/
  refine ⟨?_, ?_, ?_, ?_, fun z => ?_, fun x => ?_⟩
  · calc jeffreys ρs ρN ≤ 81 * c₁ ^ 2 * η' ^ 2 / β := hK
      _ ≤ 121 * c₁ ^ 2 * (E ^ 2 * D' ^ 2 / N) / β := by gcongr; norm_num
      _ = 121 * c₁ ^ 2 * E ^ 2 * D' ^ 2 / (β * N) := by
          field_simp
  · calc empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ≤ 9 * c₁ * η' := by linarith
      _ ≤ 11 * c₁ * (E * D' / √N) := by gcongr; norm_num
      _ = 11 * c₁ * E * D' / √N := by ring
  · calc √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) ≤ 6 * c₁ * η' := hb
      _ ≤ 11 * c₁ * (E * D' / √N) := by gcongr; norm_num
      _ = 11 * c₁ * E * D' / √N := by ring
  · have hsqβ : 0 < √β := Real.sqrt_pos.mpr hβ
    calc tvDist ρN ρs ≤ 9 * c₁ / (2 * √β) * η' := htv
      _ ≤ 11 * c₁ / (2 * √β) * (E * D' / √N) := by gcongr; norm_num
      _ = 11 * c₁ * E * D' / (2 * √β * √N) := by
          field_simp
  · calc |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z|
        ≤ 10 * c₁ / lam * η' := (hm z).1.trans (hm z).2
      _ ≤ 12 * c₁ / lam * (E * D' / √N) := by gcongr; norm_num
      _ = 12 * c₁ * E * D' / (lam * √N) := by
          field_simp
  · calc |linDiff Φ ρN ρs x| ≤ 10 * c₁ ^ 2 * η' := (hh x).2
      _ ≤ 12 * c₁ ^ 2 * (E * D' / √N) := by gcongr; norm_num
      _ = 12 * c₁ ^ 2 * E * D' / √N := by ring

/-- **`thm:m3-double-prime` (c) and `cor:m3-convergence-prime` (e), the orders.** On `Ω_δ`,
under `\Rad_N(Φ) ≤ C_P √((m+1)/N)`, `\Rad_N(Ψ) ≤ C'_P √((m+1)/N)` and `N ≥ 64 c_1⁴ D''(δ)²`, with
`D'(δ) = 2C_P√(m+1) + √(2 log(4/δ))`: `𝒦_N ≤ 121 c_1² E_*² D'(δ)²/(β N)`,
`‖h‖_N, ‖h‖ ≤ 11 c_1 E_* D'(δ)/√N`, `‖ρ_N^* − ρ*‖_TV ≤ 11 c_1 E_* D'(δ)/(2√β √N)`,
`sup_z |m_N − m*| ≤ 12 c_1 E_* D'(δ)/(λ√N)` and `sup_x |h| ≤ 12 c_1² E_* D'(δ)/√N`. -/
@[blueprint "thm:m3-double-prime-rate"
  (statement := /-- On $\Omega_\delta$, for $N\ge N_B(\delta)$ and under
    Lemmas~\ref{lem:tanh-complexity} and~\ref{lem:psi-complexity}: with
    $D'(\delta)=2C_{\mathrm P}\sqrt{m+1}+\sqrt{2\log(4/\delta)}$,
    $\calK_N\le\frac{121c_1^2E_*^2D'(\delta)^2}{\beta N}=O(1/N)$,
    $\|h\|_N,\|h\|\le\frac{11c_1E_*D'(\delta)}{\sqrt N}$,
    $\|\rho_N^*-\rho^*\|_\TV\le\frac{11c_1E_*D'(\delta)}{2\sqrt{\beta N}}$,
    $\sup_z|m_N-m^*|\le\frac{12c_1E_*D'(\delta)}{\lambda\sqrt N}$ and
    $\sup_x|F_{\rho_N^*}-F_{\rho^*}|\le\frac{12c_1^2E_*D'(\delta)}{\sqrt N}$, all of order
    $N^{-1/2}$ with no logarithm. -/)]
theorem m3_double_prime_rate {C C' : ℝ} (m : ℕ)
    (hRad : expectedFeatureRademacher Φ N Q ≤ C * √(((m : ℝ) + 1) / N))
    (hRad' : expectedProductRademacher Φ N Q ≤ C' * √(((m : ℝ) + 1) / N)) {δ : ℝ}
    (hNB : 64 * cOne lam β Ymax ^ 4 * (2 * C' * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))) ^ 2 ≤ N)
    (hω : ω ∈ linGoodEvent Φ Q (linResidual Φ ρs)
      (etaPrime (Ymax / lam + Ymax) (expectedFeatureRademacher Φ N Q) N δ)
      (etaDoublePrime (expectedProductRademacher Φ N Q) N δ)) :
    let c₁ := cOne lam β Ymax
    let E := Ymax / lam + Ymax
    let D' := 2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ))
    jeffreys ρs ρN ≤ 121 * c₁ ^ 2 * E ^ 2 * D' ^ 2 / (β * N) ∧
      empNorm (fun i => linDiff Φ ρN ρs (ω i).1) ≤ 11 * c₁ * E * D' / √N ∧
      √(∫ x, linDiff Φ ρN ρs x ^ 2 ∂Q.fst) ≤ 11 * c₁ * E * D' / √N ∧
      tvDist ρN ρs ≤ 11 * c₁ * E * D' / (2 * √β * √N) ∧
      (∀ z, |empCoeff Φ ω lam ρN z - popCoeff Φ Q f' lam ρs z| ≤ 12 * c₁ * E * D' / (lam * √N)) ∧
      ∀ x, |linDiff Φ ρN ρs x| ≤ 12 * c₁ ^ 2 * E * D' / √N :=
  m3_double_prime_rate' Φ Q ν₀ hlam hβ hf hfC hY f' hff' hf' ρs hρs hmins ω ρN hρN hminN
    (abs_popCoeff_le Φ Q ν₀ hlam hβ f' ρs hρs hmins hf') m hRad hRad' hNB hω

end Corollaries

end LeanTends2Ridgelet
