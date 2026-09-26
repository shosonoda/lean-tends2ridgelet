import Mathlib
import Architect

/-!
# Product measures: densities, exponential moments, elementary inequalities

General facts about finite products `Measure.pi` used for the static chaos of the particle
Gibbs measure (`LeanTends2Ridgelet.Dynamics.StaticChaos`); Mathlib material.

* `Measure.pi_withDensity_ofReal`: the product of the measures `(μ i).withDensity (ofReal (f i))`
  is the product measure with the product density `∏ i, f i (x i)`;
* `integral_exp_mul_sum_pi`: `∫ e^{t ∑ᵢ Y(xᵢ)} dρ^{⊗ι} = (∫ e^{tY} dρ)^{|ι|}`;
* `Real.exp_le_one_add_add_sq_mul_exp_abs`: `e^x ≤ 1 + x + x² e^{|x|}`;
* `integral_exp_mul_le_one_add_sq_mul` (a centered exponential-moment bound): if `∫ Y = 0` and
  `K = ∫ Y² e^{|Y|}`, then `∫ e^{uY} ≤ 1 + K u²` for `|u| ≤ 1`.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The product of the measures `(μ i).withDensity (ofReal ∘ f i)`, for nonnegative integrable
`f i`, is the product measure `Measure.pi μ` with the product density `∏ i, f i (x i)`. -/
@[blueprint "lem:pi-withDensity"
  (statement := /-- Let $\mu_i$ be $\sigma$-finite measures and $f_i\ge0$ be
    $\mu_i$-integrable. Then $\bigotimes_i(f_i\mu_i)=\bigl(\prod_if_i(x_i)\bigr)\bigotimes_i\mu_i$.
    (Both sides agree on measurable boxes by Fubini.) -/)]
theorem pi_withDensity_ofReal (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ) (hf : ∀ i, Integrable (f i) (μ i)) (hf0 : ∀ i x, 0 ≤ f i x) :
    (Measure.pi fun i => (μ i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  haveI : ∀ i, IsFiniteMeasure ((μ i).withDensity fun x => ENNReal.ofReal (f i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hint : Integrable (fun x : ∀ i, α i => ∏ i, f i (x i))
      (Measure.pi fun i => (μ i).restrict (s i)) :=
    Integrable.fintype_prod_dep fun i => (hf i).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hf0 i (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hf0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hf i).integrableOn (ae_of_all _ (hf0 i))]

/-- The product `μ^{⊗ι}` of copies of one measure is invariant under permutations of the
coordinates. -/
@[blueprint "lem:pi-map-perm"
  (statement := /-- For a $\sigma$-finite $\mu$ and a permutation $\sigma$ of the finite index
    set, the image of $\mu^{\otimes\iota}$ under $\theta\mapsto\theta\circ\sigma$ is
    $\mu^{\otimes\iota}$. -/)]
theorem pi_map_comp_perm {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (σ : Equiv.Perm ι) :
    (Measure.pi fun _ : ι => μ).map (fun θ => θ ∘ σ) = Measure.pi fun _ : ι => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hT : Measurable fun θ : ι → α => θ ∘ σ :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)
  rw [Measure.map_apply hT (MeasurableSet.univ_pi hs)]
  have hpre : (fun θ : ι → α => θ ∘ σ) ⁻¹' Set.univ.pi s = Set.univ.pi fun j => s (σ.symm j) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    exact ⟨fun h j => by simpa using h (σ.symm j), fun h i => by simpa using h (σ i)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun i => μ (s i)

/-- A measure with density is invariant under a measurable map that preserves the base measure
and the density. -/
@[blueprint "lem:map-withDensity-invariant"
  (statement := /-- If $T$ is measurable with $T_*\nu=\nu$ and $D\circ T=D$ for a measurable
    $D\ge0$, then $T_*(D\nu)=D\nu$. -/)]
theorem map_withDensity_of_map_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : α → α}
    (hT : Measurable T) (hν : ν.map T = ν) {D : α → ℝ≥0∞} (hD : Measurable D)
    (hDT : ∀ x, D (T x) = D x) : (ν.withDensity D).map T = ν.withDensity D := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator (hT hs)]
  conv_rhs => rw [← hν, lintegral_map (hD.indicator hs) hT]
  refine lintegral_congr fun x => ?_
  rw [← Set.indicator_comp_right T, Function.comp_def]
  simp only [hDT]

end MeasureTheory.Measure

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {α : Type*}

/-- `e^{t ∑ᵢ Y(xᵢ)} = ∏ᵢ e^{t Y(xᵢ)}`. -/
theorem exp_mul_sum_eq_prod (t : ℝ) (Y : α → ℝ) (x : ι → α) :
    Real.exp (t * ∑ i, Y (x i)) = ∏ i, Real.exp (t * Y (x i)) := by
  rw [Finset.mul_sum, Real.exp_sum]

/-- The exponential moment of a sum of i.i.d. coordinates under the product measure:
`∫ e^{t ∑ᵢ Y(xᵢ)} dρ^{⊗ι} = (∫ e^{tY} dρ)^{|ι|}`. -/
@[blueprint "lem:integral-exp-sum-pi"
  (statement := /-- For a $\sigma$-finite $\rho$, measurable $Y$ and $t\in\R$,
    $\int e^{t\sum_iY(x_i)}\,\rho^{\otimes\iota}(\dd x)=\bigl(\int e^{tY}\dd\rho\bigr)^{|\iota|}$
    (Fubini; no integrability is needed, both sides being $0$ when the right-hand factor is not
    integrable). -/)]
theorem integral_exp_mul_sum_pi [MeasurableSpace α] (ρ : Measure α) [SigmaFinite ρ] (t : ℝ)
    (Y : α → ℝ) :
    ∫ x : ι → α, Real.exp (t * ∑ i, Y (x i)) ∂Measure.pi (fun _ => ρ) =
      (∫ a, Real.exp (t * Y a) ∂ρ) ^ Fintype.card ι := by
  simp_rw [exp_mul_sum_eq_prod]
  exact integral_fintype_prod_eq_pow (fun a => Real.exp (t * Y a))

end MeasureTheory

namespace Real

/-- `e^x ≤ 1 + x + x² e^{|x|}` for all real `x`. -/
@[blueprint "lem:exp-le-one-add-add-sq"
  (statement := /-- For all $x\in\R$, $e^x\le1+x+x^2e^{|x|}$. (For $|x|\le1$ this is the
    Taylor bound $|e^x-1-x|\le x^2$; for $x\ge1$, $e^x\le x^2e^x$; for $x\le-1$,
    $e^x\le1\le1+x+x^2$.) -/)]
theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have hexp1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  by_cases hx : |x| ≤ 1
  · have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    nlinarith [sq_nonneg x]
  · replace hx := not_le.mp hx
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx hexp1 ⊢
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [Real.exp_pos x]
    · rw [abs_of_neg h0] at hx hexp1 ⊢
      have hx2 : -x ≤ x ^ 2 := by nlinarith
      have hex : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      nlinarith

/-- `x² ≤ 2 e^{x}` for `x ≥ 0`. -/
theorem sq_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at h
  linarith

end Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}

/-- **A centered exponential-moment bound.** For a probability measure `ρ`, a measurable `Y` with
`∫ Y dρ = 0` and `Y² e^{|Y|} ∈ L¹(ρ)`, for every `|u| ≤ 1`, `e^{uY} ∈ L¹(ρ)` and
`∫ e^{uY} dρ ≤ 1 + u² ∫ Y² e^{|Y|} dρ`. -/
@[blueprint "lem:centered-exp-moment"
  (statement := /-- Let $\rho\in\calP(\Omega)$ and $Y$ be measurable with $\E_\rho Y=0$ and
    $K:=\E_\rho[Y^2e^{|Y|}]<\infty$. Then for $|u|\le1$, $\E_\rho e^{uY}\le1+Ku^2$, hence
    $\log\E_\rho e^{uY}\le Ku^2$. (Integrate $e^{uY}\le1+uY+u^2Y^2e^{|Y|}$.) -/)]
theorem integral_exp_mul_le_one_add_sq_mul [IsProbabilityMeasure ρ] {Y : α → ℝ}
    (hY : Measurable Y) (hY0 : ∫ a, Y a ∂ρ = 0)
    (hK : Integrable (fun a => Y a ^ 2 * Real.exp |Y a|) ρ) {u : ℝ} (hu : |u| ≤ 1) :
    Integrable (fun a => Real.exp (u * Y a)) ρ ∧
      ∫ a, Real.exp (u * Y a) ∂ρ ≤ 1 + u ^ 2 * ∫ a, Y a ^ 2 * Real.exp |Y a| ∂ρ := by
  /-- `|Y| ≤ 1 + Y² ≤ 1 + Y² e^{|Y|}`, so `Y ∈ L¹(ρ)`. -/
  have hYint : Integrable Y ρ := by
    refine ((integrable_const (1 : ℝ)).add hK).mono' hY.aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have h1 : 1 ≤ Real.exp |Y a| := Real.one_le_exp (abs_nonneg _)
    nlinarith [sq_abs (Y a), abs_nonneg (Y a), sq_nonneg (|Y a| - 1), sq_nonneg (Y a)]
  /-- The pointwise bound `e^{uY} ≤ 1 + uY + u² Y² e^{|Y|}` for `|u| ≤ 1`. -/
  have hpt : ∀ a, Real.exp (u * Y a) ≤ 1 + u * Y a + u ^ 2 * (Y a ^ 2 * Real.exp |Y a|) := by
    intro a
    refine (Real.exp_le_one_add_add_sq_mul_exp_abs (u * Y a)).trans ?_
    have h1 : Real.exp |u * Y a| ≤ Real.exp |Y a| := by
      rw [abs_mul]
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) hu)
    have h2 : 0 ≤ (u * Y a) ^ 2 := sq_nonneg _
    calc 1 + u * Y a + (u * Y a) ^ 2 * Real.exp |u * Y a|
        ≤ 1 + u * Y a + (u * Y a) ^ 2 * Real.exp |Y a| := by gcongr
      _ = 1 + u * Y a + u ^ 2 * (Y a ^ 2 * Real.exp |Y a|) := by ring
  have h1 : Integrable (fun a => 1 + u * Y a) ρ := (integrable_const 1).add (hYint.const_mul u)
  have hdom : Integrable (fun a => 1 + u * Y a + u ^ 2 * (Y a ^ 2 * Real.exp |Y a|)) ρ :=
    h1.add (hK.const_mul (u ^ 2))
  refine ⟨hdom.mono' ((hY.const_mul u).exp).aestronglyMeasurable (ae_of_all _ fun a => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpt a
  · calc ∫ a, Real.exp (u * Y a) ∂ρ
        ≤ ∫ a, 1 + u * Y a + u ^ 2 * (Y a ^ 2 * Real.exp |Y a|) ∂ρ :=
          integral_mono (hdom.mono' ((hY.const_mul u).exp).aestronglyMeasurable
            (ae_of_all _ fun a => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt a)) hdom hpt
      _ = 1 + u * ∫ a, Y a ∂ρ + u ^ 2 * ∫ a, Y a ^ 2 * Real.exp |Y a| ∂ρ := by
          rw [integral_add h1 (hK.const_mul _), integral_add (integrable_const 1)
            (hYint.const_mul u), integral_const, integral_const_mul, integral_const_mul]
          simp
      _ = 1 + u ^ 2 * ∫ a, Y a ^ 2 * Real.exp |Y a| ∂ρ := by rw [hY0]; ring

end MeasureTheory

/-! ### Superadditivity of the Kullback–Leibler divergence on product spaces -/

namespace InformationTheory

open ProbabilityTheory

section Equiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The Kullback–Leibler divergence is invariant under a measurable equivalence. -/
@[blueprint "lem:klDiv-map-equiv"
  (statement := /-- For $\sigma$-finite $\mu,\nu$ and a measurable isomorphism $e$,
    $\KL(e_*\mu\|e_*\nu)=\KL(\mu\|\nu)$. -/)]
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have hac : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
    constructor
    · intro h
      have := e.symm.measurableEmbedding.absolutelyContinuous_map h
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at this
    · exact fun h => e.measurableEmbedding.absolutelyContinuous_map h
  by_cases h : μ ≪ ν
  · have h' := hac.mpr h
    have hllr : (llr (μ.map e) (ν.map e) ∘ e) =ᵐ[μ] llr μ ν := by
      have hrn := e.measurableEmbedding.rnDeriv_map μ ν
      filter_upwards [h.ae_le hrn] with x hx
      simp only [Function.comp, llr, hx]
    have hint : Integrable (llr (μ.map e) (ν.map e)) (μ.map e) ↔ Integrable (llr μ ν) μ := by
      rw [integrable_map_equiv]
      exact integrable_congr hllr
    by_cases hi : Integrable (llr μ ν) μ
    · have hI : ∫ x, llr (μ.map e) (ν.map e) (e x) ∂μ = ∫ x, llr μ ν x ∂μ :=
        integral_congr_ae hllr
      rw [klDiv_of_ac_of_integrable h' (hint.mpr hi), klDiv_of_ac_of_integrable h hi,
        integral_map_equiv, hI]
      simp [measureReal_def, MeasurableEquiv.map_apply]
    · rw [klDiv_of_not_integrable (hint.not.mpr hi), klDiv_of_not_integrable hi]
  · rw [klDiv_of_not_ac (hac.not.mpr h), klDiv_of_not_ac h]

end Equiv

section Prod

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- **Data processing for the first marginal**, from the chain rule: for a finite measure `ρ` on
`α × Ω` (`Ω` standard Borel) and a product reference measure,
`KL(ρ.fst‖ν₁) ≤ KL(ρ‖ν₁ ⊗ ν₂)`. -/
@[blueprint "lem:klDiv-fst-le"
  (statement := /-- Let $\rho$ be a finite measure on $\alpha\times\Omega$ with $\Omega$ standard
    Borel, $\nu_1$ finite and $\nu_2$ a probability measure. Then
    $\KL(\rho^{(1)}\|\nu_1)\le\KL(\rho\|\nu_1\otimes\nu_2)$, where $\rho^{(1)}$ is the first
    marginal. (Chain rule: $\KL(\rho\|\nu_1\otimes\nu_2)=\KL(\rho^{(1)}\|\nu_1)
    +\KL(\rho\|\rho^{(1)}\otimes\nu_2)$ with $\rho=\rho^{(1)}\otimes_{\mathrm m}\kappa$ its
    disintegration.) -/)]
theorem klDiv_fst_le_klDiv_prod [StandardBorelSpace Ω] [Nonempty Ω] (ρ : Measure (α × Ω))
    [IsFiniteMeasure ρ] (ν₁ : Measure α) [IsFiniteMeasure ν₁] (ν₂ : Measure Ω)
    [IsProbabilityMeasure ν₂] : klDiv ρ.fst ν₁ ≤ klDiv ρ (ν₁.prod ν₂) := by
  have h1 : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  have h2 : ν₁ ⊗ₘ Kernel.const α ν₂ = ν₁.prod ν₂ := Measure.compProd_const
  calc klDiv ρ.fst ν₁
      ≤ klDiv ρ.fst ν₁ + klDiv (ρ.fst ⊗ₘ ρ.condKernel) (ρ.fst ⊗ₘ Kernel.const α ν₂) :=
        le_self_add
    _ = klDiv (ρ.fst ⊗ₘ ρ.condKernel) (ν₁ ⊗ₘ Kernel.const α ν₂) :=
        (klDiv_compProd_eq_add _ _ _ _).symm
    _ = klDiv ρ (ν₁.prod ν₂) := by rw [h1, h2]

/-- **Data processing for the second marginal.** -/
@[blueprint "lem:klDiv-snd-le"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:klDiv-fst-le} with the roles of the
    factors exchanged ($\alpha$ standard Borel, $\nu_1$ a probability measure),
    $\KL(\rho^{(2)}\|\nu_2)\le\KL(\rho\|\nu_1\otimes\nu_2)$. -/)]
theorem klDiv_snd_le_klDiv_prod [StandardBorelSpace α] [Nonempty α] (ρ : Measure (α × Ω))
    [IsFiniteMeasure ρ] (ν₁ : Measure α) [IsProbabilityMeasure ν₁] (ν₂ : Measure Ω)
    [IsFiniteMeasure ν₂] : klDiv ρ.snd ν₂ ≤ klDiv ρ (ν₁.prod ν₂) := by
  have h := klDiv_fst_le_klDiv_prod (ρ.map Prod.swap) ν₂ ν₁
  have hfst : (ρ.map Prod.swap).fst = ρ.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    rfl
  have hswap : ρ.map Prod.swap = ρ.map (MeasurableEquiv.prodComm : α × Ω ≃ᵐ Ω × α) := rfl
  rw [hfst, ← Measure.prod_swap, hswap,
    show (Prod.swap : α × Ω → Ω × α) = (MeasurableEquiv.prodComm : α × Ω ≃ᵐ Ω × α) from rfl,
    klDiv_map_measurableEquiv] at h
  exact h

end Prod

section Pi

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]

/-- **Superadditivity of the relative entropy on a product.** For a probability measure `μ` on
`Ω^n` (`Ω` standard Borel) and a probability measure `ν` on `Ω`,
`∑ᵢ KL(μ^{(i)}‖ν) ≤ KL(μ‖ν^{⊗n})`, where `μ^{(i)}` is the `i`-th marginal. -/
@[blueprint "lem:klDiv-superadditive"
  (statement := /-- Let $\Omega$ be standard Borel, $\nu\in\calP(\Omega)$ and
    $\mu\in\calP(\Omega^n)$ with marginals $\mu^{(i)}$. Then
    $\sum_{i=1}^n\KL(\mu^{(i)}\|\nu)\le\KL(\mu\|\nu^{\otimes n})$. (Induction on $n$ with the
    chain rule and Lemmas~\ref{lem:klDiv-fst-le}, \ref{lem:klDiv-snd-le}.) -/)]
theorem sum_klDiv_map_eval_le_klDiv_pi (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ (μ : Measure (Fin n → Ω)) [IsProbabilityMeasure μ],
      ∑ i, klDiv (μ.map fun θ => θ i) ν ≤ klDiv μ (Measure.pi fun _ : Fin n => ν) := by
  induction n with
  | zero => intro μ _; simp
  | succ n ih =>
    intro μ _
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0 with he_def
    haveI : IsProbabilityMeasure (μ.map e) :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    have hpi : (Measure.pi fun _ : Fin (n + 1) => ν).map e =
        ν.prod (Measure.pi fun _ : Fin n => ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).map_eq
    have hfst : (μ.map e).fst = μ.map fun θ => θ 0 := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
      rfl
    have hsnd : ∀ j : Fin n, (μ.map e).snd.map (fun θ => θ j) = μ.map fun θ => θ j.succ := by
      intro j
      rw [Measure.snd, Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_map ((measurable_pi_apply j).comp measurable_snd) e.measurable]
      rfl
    calc ∑ i, klDiv (μ.map fun θ => θ i) ν
        = klDiv (μ.map fun θ => θ 0) ν + ∑ j : Fin n, klDiv (μ.map fun θ => θ j.succ) ν :=
          Fin.sum_univ_succ _
      _ = klDiv (μ.map e).fst ν + ∑ j : Fin n, klDiv ((μ.map e).snd.map fun θ => θ j) ν := by
          rw [hfst]
          simp_rw [hsnd]
      _ ≤ klDiv (μ.map e).fst ν + klDiv (μ.map e).snd (Measure.pi fun _ : Fin n => ν) := by
          gcongr
          exact ih (μ.map e).snd
      _ ≤ klDiv (μ.map e).fst ν +
          klDiv (μ.map e) ((μ.map e).fst.prod (Measure.pi fun _ : Fin n => ν)) := by
          gcongr
          exact klDiv_snd_le_klDiv_prod _ _ _
      _ = klDiv ((μ.map e).fst ⊗ₘ (μ.map e).condKernel)
          (ν ⊗ₘ Kernel.const Ω (Measure.pi fun _ : Fin n => ν)) := by
          rw [klDiv_compProd_eq_add, Measure.disintegrate, Measure.compProd_const]
      _ = klDiv (μ.map e) (ν.prod (Measure.pi fun _ : Fin n => ν)) := by
          rw [Measure.disintegrate, Measure.compProd_const]
      _ = klDiv μ (Measure.pi fun _ : Fin (n + 1) => ν) := by
          rw [← hpi, klDiv_map_measurableEquiv]

end Pi

end InformationTheory
