import Mathlib
import Architect
import LeanTends2Ridgelet.Basic.Moment
import LeanTends2Ridgelet.Basic.GibbsVariational
import LeanTends2Ridgelet.Basic.Operators
import LeanTends2Ridgelet.Setting.Lp
import LeanTends2Ridgelet.ToMathlib.KLMixture

/-!
# Characterization of the minimizer of the free energy

Lemma `lem:minimizer` of the paper (Section 2), for a feature map `Φ : Feature X Z`, a
probability measure `P` on the inputs, a target `f ∈ L²(P)`, `λ, β > 0` and a reference hidden
law `ν₀`, with `μ_U = 𝒩(0, β/λ) ⊗ ν₀` and the domain `𝒟 = {ρ : KL(ρ‖μ_U) < ∞}`:

* with the realization `F_ρ` of `ρ ∈ 𝒟` as an element of `L²(P)` (`realizationLp`) and the
  residual `r_ρ = F_ρ − f` (`residualLp`, both defined in `LeanTends2Ridgelet.Setting.Lp`),
  `L(ρ) = ½‖r_ρ‖²` (`populationRisk_eq`), and the first-variation identity
  `∫ a (S* g)(z) dρ = ⟪F_ρ, g⟫` (`integral_fst_mul_analysis`);
* (1) the expansion `L(ρ') − L(ρ) = ∫ a s_ρ d(ρ' − ρ) + ½‖F_{ρ'} − F_ρ‖²` with
  `s_ρ = S* r_ρ` (`populationRisk_sub_eq`), hence convexity (`populationRisk_ge`);
* (2) uniqueness of the minimizer (`freeEnergy_minimizer_unique`); its existence
  (`exists_freeEnergy_minimizer`, the direct method with the weak topology on measures) is
  in `LeanTends2Ridgelet.Basic.Existence`;
* (3) the Gibbs form `ρ* = μhat_{W*}` of a minimizer with `W*(θ) = a s*(z)` relative to `μ_U`
  (`eq_gibbs_of_isMinimizer`), and its converse: a solution of the self-consistency equation is
  the minimizer (`isMinimizer_of_eq_gibbs`);
* (4) strong convexity in relative entropy,
  `ℱ(ρ) − ℱ(ρ*) = ½‖F_ρ − F_{ρ*}‖² + β KL(ρ‖ρ*)` (`freeEnergy_sub_eq`).

In the abstract setting the reference measure `μ_U` is a primitive object, so the potential of
the Gibbs measure is the amplitude part `a s(z)` alone: `ρ* = gibbs μ_U β (a s*(z))`, i.e.
`ρ*(dθ) ∝ e^{−a s*(z)/β} μ_U(dθ)`; this is the paper's `Z_{W*}^{-1} e^{−(a s* + U)/β} dθ`.

The convexity of `KL(·‖μ)` along mixtures, used in the proof of (3), is proved in
`LeanTends2Ridgelet.ToMathlib.KLMixture` from the convexity of `klFun x = x log x + 1 − x`
(`toReal_klDiv_mixture_le`).

The empirical version (item (5) of the lemma) is not stated separately: it is the present
statement with `P := (1/N) ∑ᵢ δ_{xᵢ}` and `f := y`.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace LeanTends2Ridgelet

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Measurability of the realization and of the analysis map -/

section Measurability

variable (Φ : Feature X Z)

/-- The analysis map depends only on the `P`-a.e. class of `r`. -/
theorem analysis_congr_ae (P : Measure X) {r r' : X → ℝ} (h : r =ᵐ[P] r') :
    analysis Φ P r = analysis Φ P r' := by
  funext z
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

/-- The analysis map is homogeneous on `L²(P)` elements: `S*(c r) = c S* r` pointwise. -/
theorem analysis_smul (P : Measure X) (c : ℝ) (r : Lp ℝ 2 P) :
    analysis Φ P ((c • r : Lp ℝ 2 P) : X → ℝ) = fun z => c * analysis Φ P r z := by
  rw [analysis_congr_ae Φ P (Lp.coeFn_smul c r)]
  funext z
  simp only [analysis, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext x; ring

end Measurability

/-! ### The population risk as a squared norm and the first variation -/

section Residual

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The squared norm of an element of `L²(P)` is the integral of its square. -/
theorem norm_sq_eq_integral_sq (g : Lp ℝ 2 P) : ‖g‖ ^ 2 = ∫ x, (g : X → ℝ) x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; funext x
  simp [pow_two]

/-- The population risk is `½‖r_ρ‖²` (part of `lem:minimizer`, the definition of `L`). -/
@[blueprint "lem:minimizer-risk-eq"
  (statement := /-- For $\rho$ with $\int|a|\dd\rho<\infty$,
    $L(\rho)=\tfrac12\|r_\rho\|_{L^2(P_X)}^2$ with $r_\rho=F_\rho-f\in L^2(P_X)$. -/)]
theorem populationRisk_eq (f : Lp ℝ 2 P) (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    populationRisk Φ P f ρ = 1 / 2 * ‖residualLp Φ P f ρ‖ ^ 2 := by
  rw [norm_sq_eq_integral_sq, populationRisk]
  congr 1
  exact integral_congr_ae ((coeFn_residualLp Φ P f ρ hfst).mono fun x hx => by simp only [hx])

/-- **The first-variation identity.** For `a ∈ L¹(ρ)` and `g ∈ L²(P)`,
`∫ a (S* g)(z) ρ(dθ) = ⟪F_ρ, g⟫_{L²(P)}` (Fubini). -/
@[blueprint "lem:minimizer-first-variation"
  (statement := /-- For $\rho$ with $\int|a|\dd\rho<\infty$ and $g\in L^2(P_X)$,
    $\int_\Theta a\,(S^*g)(z)\,\rho(\dd\theta)=\langle F_\rho,g\rangle_{L^2(P_X)}$ (Fubini,
    since $\iint|a||\varphi_z(x)||g(x)|\,\rho(\dd\theta)P_X(\dd x)
    \le\int|a|\dd\rho\,\|g\|_{L^1(P_X)}<\infty$). -/)]
theorem integral_fst_mul_analysis (ρ : Measure (ℝ × Z)) [SFinite ρ]
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) (g : Lp ℝ 2 P) :
    ∫ θ, θ.1 * analysis Φ P g θ.2 ∂ρ = ⟪realizationLp Φ P ρ, g⟫ := by
  have hg : Integrable (g : X → ℝ) P := (Lp.memLp g).integrable one_le_two
  /-- Step 1: the integrand `a φ_z(x) g(x)` is integrable on `P ⊗ ρ`, being bounded by
  `|g(x)| |a|`. -/
  have hint : Integrable (fun p : X × (ℝ × Z) => p.2.1 * Φ p.2.2 p.1 * g p.1) (P.prod ρ) := by
    refine (hg.norm.mul_prod hfst.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hΦ : Measurable fun p : X × (ℝ × Z) => Φ p.2.2 p.1 :=
        Φ.measurable.comp (measurable_snd.snd.prodMk measurable_fst)
      exact ((measurable_snd.fst.mul hΦ).aestronglyMeasurable).mul
        (Lp.memLp g).aestronglyMeasurable.comp_fst
    · simp only [norm_mul]
      calc ‖p.2.1‖ * ‖Φ p.2.2 p.1‖ * ‖g p.1‖ ≤ ‖p.2.1‖ * 1 * ‖g p.1‖ := by
            gcongr; exact Φ.norm_apply_le_one _ _
        _ = ‖g p.1‖ * ‖p.2.1‖ := by ring
  /-- Step 2: write the inner product as an integral and swap the order of integration. -/
  rw [L2.inner_def]
  calc ∫ θ, θ.1 * analysis Φ P g θ.2 ∂ρ
      = ∫ θ, ∫ x, θ.1 * Φ θ.2 x * g x ∂P ∂ρ := by
        congr 1; funext θ; unfold analysis; rw [← integral_const_mul]
        congr 1; funext x; ring
    _ = ∫ x, ∫ θ, θ.1 * Φ θ.2 x * g x ∂ρ ∂P := (integral_integral_swap hint).symm
    _ = ∫ x, (∫ θ, θ.1 * Φ θ.2 x ∂ρ) * g x ∂P := by
        congr 1; funext x; rw [← integral_mul_const]
    _ = ∫ x, ⟪(realizationLp Φ P ρ : X → ℝ) x, (g : X → ℝ) x⟫ ∂P := by
        refine integral_congr_ae ((coeFn_realizationLp Φ P ρ hfst).mono fun x hx => ?_)
        simp [hx, realization, mul_comm]

end Residual

/-! ### Convexity and first variation of the population risk (item (1)) -/

section Expansion

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)

/-- **`lem:minimizer` (1), the expansion.** For `ρ, ρ'` with integrable amplitude and
`s_ρ = S* r_ρ`,
`L(ρ') − L(ρ) = (∫ a s_ρ(z) dρ' − ∫ a s_ρ(z) dρ) + ½ ‖F_{ρ'} − F_ρ‖²`. -/
@[blueprint "lem:minimizer-expansion"
  (statement := /-- For $\rho,\rho'\in\calD$ (indeed for any $\rho,\rho'$ with
    $\int|a|\dd\rho,\int|a|\dd\rho'<\infty$), with $s_\rho:=S^*r_\rho$,
    \[
      L(\rho')-L(\rho)=\int_\Theta a\,s_\rho(z)\,\dd(\rho'-\rho)(\theta)
        +\tfrac12\|F_{\rho'}-F_\rho\|_{L^2(P_X)}^2 .
    \]
    (Proof: $r_{\rho'}=r_\rho+(F_{\rho'}-F_\rho)$, expand the square, and use
    Lemma~\ref{lem:minimizer-first-variation}.) -/)]
theorem populationRisk_sub_eq (ρ ρ' : Measure (ℝ × Z)) [SFinite ρ] [SFinite ρ']
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ)
    (hfst' : Integrable (fun θ : ℝ × Z => θ.1) ρ') :
    populationRisk Φ P f ρ' - populationRisk Φ P f ρ =
      (∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ' -
        ∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ) +
      1 / 2 * ‖realizationLp Φ P ρ' - realizationLp Φ P ρ‖ ^ 2 := by
  rw [populationRisk_eq Φ P f ρ hfst, populationRisk_eq Φ P f ρ' hfst',
    integral_fst_mul_analysis Φ P ρ hfst, integral_fst_mul_analysis Φ P ρ' hfst']
  /-- `r_{ρ'} = r_ρ + (F_{ρ'} − F_ρ)` and `‖r + d‖² = ‖r‖² + 2⟪r, d⟫ + ‖d‖²`. -/
  have h : residualLp Φ P f ρ' =
      residualLp Φ P f ρ + (realizationLp Φ P ρ' - realizationLp Φ P ρ) := by
    unfold residualLp; abel
  rw [h, norm_add_sq_real, inner_sub_right, real_inner_comm (realizationLp Φ P ρ'),
    real_inner_comm (realizationLp Φ P ρ)]
  ring

/-- **`lem:minimizer` (1), convexity.** `L(ρ') ≥ L(ρ) + ∫ a s_ρ(z) d(ρ' − ρ)`, with equality if
and only if `F_{ρ'} = F_ρ` in `L²(P)`. -/
@[blueprint "lem:minimizer-convex"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:minimizer-expansion},
    $L(\rho')\ge L(\rho)+\int a\,s_\rho(z)\,\dd(\rho'-\rho)$, with equality if and only if
    $F_{\rho'}=F_\rho$ in $L^2(P_X)$. In particular $L$ is convex on $\calD$. -/)]
theorem populationRisk_ge (ρ ρ' : Measure (ℝ × Z)) [SFinite ρ] [SFinite ρ']
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ)
    (hfst' : Integrable (fun θ : ℝ × Z => θ.1) ρ') :
    populationRisk Φ P f ρ + (∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ' -
        ∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ) ≤ populationRisk Φ P f ρ' ∧
      (populationRisk Φ P f ρ' = populationRisk Φ P f ρ +
        (∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ' -
          ∫ θ, θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2 ∂ρ) ↔
        realizationLp Φ P ρ' = realizationLp Φ P ρ) := by
  have h := populationRisk_sub_eq Φ P f ρ ρ' hfst hfst'
  constructor
  · nlinarith [sq_nonneg ‖realizationLp Φ P ρ' - realizationLp Φ P ρ‖]
  · constructor
    · intro heq
      have h0 : ‖realizationLp Φ P ρ' - realizationLp Φ P ρ‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
    · intro heq
      rw [heq, sub_self, norm_zero] at h
      linarith

end Expansion

/-! ### The Gibbs measure of a bounded linear amplitude potential -/

section LinearPotential

variable {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- Exponential moments of `|a|` under `μ_U`: `e^{t|a|} ∈ L¹(μ_U)` for every `t`. -/
theorem integrable_exp_mul_abs_fst_gibbsRef (lam β : ℝ) (t : ℝ) :
    Integrable (fun θ : ℝ × Z => Real.exp (t * |θ.1|)) (gibbsRef lam β ν₀) := by
  have h1 : Integrable (fun θ : ℝ × Z => Real.exp (t * θ.1)) (gibbsRef lam β ν₀) := by
    unfold gibbsRef; exact (integrable_exp_mul_gaussianReal t).comp_fst ν₀
  have h2 : Integrable (fun θ : ℝ × Z => Real.exp (-t * θ.1)) (gibbsRef lam β ν₀) := by
    unfold gibbsRef; exact (integrable_exp_mul_gaussianReal (-t)).comp_fst ν₀
  refine (h1.add h2).mono' (measurable_fst.abs.const_mul t).exp.aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 θ.1 with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-t * θ.1)]
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * θ.1)]

/-- For a bounded measurable `s`, the normalizing constant of the potential `W(θ) = a s(z)` is
finite: `e^{−W/β} ∈ L¹(μ_U)`, since `e^{−a s(z)/β} ≤ e^{C|a|/β}`. -/
@[blueprint "lem:minimizer-partition-finite"
  (statement := /-- Let $s\colon Z\to\R$ be measurable with $|s|\le C$ and $W(\theta):=a\,s(z)$.
    Then $\int_\Theta e^{-W/\beta}\dd\mu_U<\infty$, since $e^{-as(z)/\beta}\le e^{C|a|/\beta}$
    and the $a$-marginal of $\mu_U$ is Gaussian. -/)]
theorem integrable_exp_neg_linear_gibbsRef (lam : ℝ) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    Integrable (fun θ : ℝ × Z => Real.exp (-(θ.1 * s θ.2) / β)) (gibbsRef lam β ν₀) := by
  refine (integrable_exp_mul_abs_fst_gibbsRef ν₀ lam β (C / β)).mono'
    ((measurable_fst.mul (hs.comp measurable_snd)).neg.div_const β).exp.aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have h : -(θ.1 * s θ.2) ≤ |θ.1| * C :=
    calc -(θ.1 * s θ.2) ≤ |θ.1 * s θ.2| := neg_le_abs _
      _ = |θ.1| * |s θ.2| := abs_mul _ _
      _ ≤ |θ.1| * C := by gcongr; exact hC θ.2
  calc -(θ.1 * s θ.2) / β ≤ |θ.1| * C / β := by gcongr
    _ = C / β * |θ.1| := by ring

/-- `a s(z) ∈ L¹(ρ)` whenever `a ∈ L¹(ρ)` and `s` is bounded measurable. -/
theorem integrable_fst_mul_of_bounded (ρ : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) {s : Z → ℝ} (hs : Measurable s) {C : ℝ}
    (hC : ∀ z, |s z| ≤ C) : Integrable (fun θ : ℝ × Z => θ.1 * s θ.2) ρ :=
  hfst.mul_bdd (c := C) (hs.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC θ.2)

/-- The potential `W(θ) = a s(z)` is integrable with respect to its own Gibbs measure
`μhat_W = gibbs μ_U β W`, since `|a s| e^{−a s/β} ≤ C |a| e^{C|a|/β} ≤ C e^{(C/β + 1)|a|}`. -/
theorem integrable_linear_gibbs (lam : ℝ) (hβ : 0 < β) {s : Z → ℝ} (hs : Measurable s)
    {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    Integrable (fun θ : ℝ × Z => θ.1 * s θ.2)
      (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) := by
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z₀)
  rw [gibbs_eq_tilted hexp, integrable_tilted_iff hexp]
  simp only [smul_eq_mul]
  have hmeas : Measurable fun θ : ℝ × Z => θ.1 * s θ.2 :=
    measurable_fst.mul (hs.comp measurable_snd)
  refine ((integrable_exp_mul_abs_fst_gibbsRef ν₀ lam β (C / β + 1)).const_mul C).mono'
    ((hmeas.neg.div_const β).exp.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  have h1 : -(θ.1 * s θ.2) / β ≤ C / β * |θ.1| := by
    have h : -(θ.1 * s θ.2) ≤ |θ.1| * C :=
      calc -(θ.1 * s θ.2) ≤ |θ.1 * s θ.2| := neg_le_abs _
        _ = |θ.1| * |s θ.2| := abs_mul _ _
        _ ≤ |θ.1| * C := by gcongr; exact hC θ.2
    calc -(θ.1 * s θ.2) / β ≤ |θ.1| * C / β := by gcongr
      _ = C / β * |θ.1| := by ring
  have h2 : |θ.1| ≤ Real.exp |θ.1| := by linarith [Real.add_one_le_exp |θ.1|]
  calc Real.exp (-(θ.1 * s θ.2) / β) * (|θ.1| * |s θ.2|)
      ≤ Real.exp (C / β * |θ.1|) * (Real.exp |θ.1| * C) := by
        gcongr
        exacts [hC θ.2]
    _ = C * Real.exp ((C / β + 1) * |θ.1|) := by
        rw [add_mul, one_mul, Real.exp_add]; ring

/-- The Gibbs measure of a bounded linear amplitude potential is a probability measure. -/
theorem isProbabilityMeasure_gibbs_linear (lam : ℝ) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    IsProbabilityMeasure (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) :=
  isProbabilityMeasure_gibbs (integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC)

/-- The Gibbs measure of a bounded linear amplitude potential lies in the domain:
`KL(μhat_W‖μ_U) < ∞`. -/
@[blueprint "lem:minimizer-gibbs-domain"
  (statement := /-- Let $s$ be measurable with $|s|\le C$ and $W(\theta)=a\,s(z)$. Then
    $\hat\mu_W=Z_W^{-1}e^{-W/\beta}\mu_U$ is a probability measure with
    $\KL(\hat\mu_W\|\mu_U)<\infty$, since
    $\log\frac{\dd\hat\mu_W}{\dd\mu_U}=-\frac{as(z)}\beta-\log Z_W$ is $\hat\mu_W$-integrable. -/)]
theorem klDiv_gibbs_linear_ne_top (lam : ℝ) (hβ : 0 < β) {s : Z → ℝ} (hs : Measurable s)
    {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    klDiv (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) (gibbsRef lam β ν₀) ≠ ⊤ := by
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  haveI := isProbabilityMeasure_gibbs_linear ν₀ lam hβ hs hC
  refine (klDiv_gibbs_ne_top_iff_klDiv_ne_top (gibbs_absolutelyContinuous hexp)
    (integrable_linear_gibbs ν₀ lam hβ hs hC) hexp).mp ?_
  rw [klDiv_self]
  exact ENNReal.zero_ne_top

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)

omit [IsProbabilityMeasure P] in
/-- **The decomposition of the free energy relative to a Gibbs measure.** For a bounded
measurable `s`, `W(θ) = a s(z)` and `μhat = gibbs μ_U β W`, every `ρ ∈ 𝒟` satisfies
`KL(ρ‖μhat) < ∞` and `ℱ(ρ) = L(ρ) − ∫ W dρ + β KL(ρ‖μhat) − β log Z_W`. -/
@[blueprint "lem:minimizer-decomposition"
  (statement := /-- Let $s$ be measurable with $|s|\le C$, $W(\theta)=a\,s(z)$ and
    $\hat\mu:=\hat\mu_W$ (relative to $\mu_U$). For every $\rho\in\calD$,
    $\KL(\rho\|\hat\mu)<\infty$ and
    \[
      \calF(\rho)=L(\rho)-\int_\Theta a\,s(z)\dd\rho+\beta\,\KL(\rho\|\hat\mu)-\beta\log Z_W .
    \]
    (Chain rule $\KL(\rho\|\mu_U)=\KL(\rho\|\hat\mu)+\int\log\frac{\dd\hat\mu}{\dd\mu_U}\dd\rho$,
    legitimate since $\int|a||s|\dd\rho\le C\int|a|\dd\rho<\infty$ by
    Lemma~\ref{lem:moment}.) -/)]
theorem freeEnergy_eq_sub_add_klDiv_gibbs (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) (ρ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) ≠ ⊤ ∧
      freeEnergy Φ P f lam β ν₀ ρ = populationRisk Φ P f ρ - ∫ θ, θ.1 * s θ.2 ∂ρ +
        β * (klDiv ρ (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2)).toReal -
        β * Real.log (∫ θ, Real.exp (-(θ.1 * s θ.2) / β) ∂gibbsRef lam β ν₀) := by
  have hexp := integrable_exp_neg_linear_gibbsRef ν₀ lam hβ hs hC
  have hac : ρ ≪ gibbsRef lam β ν₀ := (klDiv_ne_top_iff.mp hρ).1
  have hW : Integrable (fun θ : ℝ × Z => θ.1 * s θ.2) ρ :=
    integrable_fst_mul_of_bounded ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1 hs hC
  refine ⟨(klDiv_gibbs_ne_top_iff_klDiv_ne_top hac hW hexp).mpr hρ, ?_⟩
  have h := toReal_klDiv_gibbs_of_isProbabilityMeasure (W := fun θ : ℝ × Z => θ.1 * s θ.2)
    hac hW hexp hρ
  unfold freeEnergy
  rw [h]
  field_simp
  ring

end LinearPotential

/-! ### The realization of a mixture -/

section Mixture

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]

/-- The realization is affine: `F_{(1−ε)ρ + ερ'} = (1−ε) F_ρ + ε F_{ρ'}` pointwise. -/
theorem realization_mixture (ρ ρ' : Measure (ℝ × Z))
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ)
    (hfst' : Integrable (fun θ : ℝ × Z => θ.1) ρ') {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : X) :
    realization Φ ((1 - ε).toNNReal • ρ + ε.toNNReal • ρ') x =
      (1 - ε) * realization Φ ρ x + ε * realization Φ ρ' x := by
  unfold realization
  rw [integral_add_measure (integrable_fst_mul_feature Φ ρ hfst x).smul_measure_nnreal
    (integrable_fst_mul_feature Φ ρ' hfst' x).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hε0, smul_eq_mul, smul_eq_mul]

/-- The `L²(P)` realization is affine along mixtures. -/
theorem realizationLp_mixture (ρ ρ' : Measure (ℝ × Z)) [SFinite ρ] [SFinite ρ']
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ)
    (hfst' : Integrable (fun θ : ℝ × Z => θ.1) ρ') {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    realizationLp Φ P ((1 - ε).toNNReal • ρ + ε.toNNReal • ρ') =
      (1 - ε) • realizationLp Φ P ρ + ε • realizationLp Φ P ρ' := by
  have hfstε : Integrable (fun θ : ℝ × Z => θ.1) ((1 - ε).toNNReal • ρ + ε.toNNReal • ρ') :=
    hfst.smul_measure_nnreal.add_measure hfst'.smul_measure_nnreal
  refine Lp.ext ?_
  filter_upwards [coeFn_realizationLp Φ P _ hfstε, coeFn_realizationLp Φ P ρ hfst,
    coeFn_realizationLp Φ P ρ' hfst', Lp.coeFn_add ((1 - ε) • realizationLp Φ P ρ)
      (ε • realizationLp Φ P ρ'), Lp.coeFn_smul (1 - ε) (realizationLp Φ P ρ),
    Lp.coeFn_smul ε (realizationLp Φ P ρ')] with x h0 h1 h2 h3 h4 h5
  rw [h0, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h1, h2, smul_eq_mul, smul_eq_mul,
    realization_mixture Φ ρ ρ' hfst hfst' hε0 hε1 x]

end Mixture

/-! ### The Gibbs form of the minimizer (items (2)–(4)) -/

section Minimizer

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **The strong-convexity identity around a self-consistent point.** If `ρ₀ ∈ 𝒟` satisfies
`ρ₀ = gibbs μ_U β (a s_{ρ₀}(z))` with `s_{ρ₀} = S* r_{ρ₀}`, then for every `ρ ∈ 𝒟`,
`KL(ρ‖ρ₀) < ∞` and `ℱ(ρ) − ℱ(ρ₀) = ½‖F_ρ − F_{ρ₀}‖² + β KL(ρ‖ρ₀)`. -/
@[blueprint "lem:minimizer-selfconsistent-identity"
  (statement := /-- Let $\rho_0\in\calD$ satisfy the self-consistency equation
    $\rho_0=\hat\mu_{W_{\rho_0}}$, $W_{\rho_0}(\theta)=a\,(S^*r_{\rho_0})(z)$. Then for every
    $\rho\in\calD$, $\KL(\rho\|\rho_0)<\infty$ and
    $\calF(\rho)-\calF(\rho_0)=\tfrac12\|F_\rho-F_{\rho_0}\|_{L^2(P_X)}^2+\beta\KL(\rho\|\rho_0)$.
    (Lemmas~\ref{lem:minimizer-decomposition} and~\ref{lem:minimizer-expansion} with
    $\hat\mu=\rho_0$.) -/)]
theorem freeEnergy_sub_eq_of_eq_gibbs (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hgibbs : ρ₀ = gibbs (gibbsRef lam β ν₀) β
      fun θ => θ.1 * analysis Φ P (residualLp Φ P f ρ₀) θ.2)
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ ρ₀ ≠ ⊤ ∧
      freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρ₀ =
        1 / 2 * ‖realizationLp Φ P ρ - realizationLp Φ P ρ₀‖ ^ 2 + β * (klDiv ρ ρ₀).toReal := by
  have hs : Measurable (analysis Φ P (residualLp Φ P f ρ₀)) :=
    measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |analysis Φ P (residualLp Φ P f ρ₀) z| ≤ ‖residualLp Φ P f ρ₀‖ :=
    abs_analysis_le Φ P _
  /-- Step 1: the decomposition of `ℱ` relative to `μhat = ρ₀` at `ρ` and at `ρ₀`. -/
  obtain ⟨hK, hF⟩ := freeEnergy_eq_sub_add_klDiv_gibbs ν₀ Φ P f hlam hβ hs hC ρ hρ
  obtain ⟨-, hF₀⟩ := freeEnergy_eq_sub_add_klDiv_gibbs ν₀ Φ P f hlam hβ hs hC ρ₀ hρ₀
  rw [← hgibbs] at hK hF hF₀
  rw [klDiv_self, ENNReal.toReal_zero] at hF₀
  /-- Step 2: the expansion of `L` around `ρ₀`. -/
  have hexp := populationRisk_sub_eq Φ P f ρ₀ ρ
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ₀ hρ₀).1
    (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  exact ⟨hK, by linarith⟩

/-- **`lem:minimizer` (3), converse.** A solution `ρ₀ ∈ 𝒟` of the self-consistency equation
`ρ₀ = gibbs μ_U β (a s_{ρ₀}(z))` minimizes the free energy on `𝒟`. -/
@[blueprint "lem:minimizer-selfconsistent"
  (statement := /-- If $\rho_0\in\calD$ solves the self-consistency equation
    $\rho_0=\hat\mu_{W_{\rho_0}}$ with $W_{\rho_0}(\theta)=a\,(S^*r_{\rho_0})(z)$, then
    $\calF(\rho)\ge\calF(\rho_0)+\beta\KL(\rho\|\rho_0)\ge\calF(\rho_0)$ for every $\rho\in\calD$,
    so $\rho_0$ is a minimizer of $\calF$ on $\calD$. -/)]
theorem isMinimizer_of_eq_gibbs (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hgibbs : ρ₀ = gibbs (gibbsRef lam β ν₀) β
      fun θ => θ.1 * analysis Φ P (residualLp Φ P f ρ₀) θ.2) :
    ∀ ρ ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ₀ ≤ freeEnergy Φ P f lam β ν₀ ρ := by
  rintro ρ ⟨hprob, hρ⟩
  obtain ⟨-, h⟩ := freeEnergy_sub_eq_of_eq_gibbs Φ P f ν₀ hlam hβ ρ₀ hρ₀ hgibbs ρ hρ
  have h1 : 0 ≤ 1 / 2 * ‖realizationLp Φ P ρ - realizationLp Φ P ρ₀‖ ^ 2 := by positivity
  have h2 : 0 ≤ β * (klDiv ρ ρ₀).toReal := mul_nonneg hβ.le ENNReal.toReal_nonneg
  linarith

/-- **`lem:minimizer` (3), the Gibbs form.** A minimizer `ρ* ∈ 𝒟` of the free energy is the
Gibbs measure of the potential `W*(θ) = a s*(z)`, `s* = S* r_{ρ*}`, relative to `μ_U`:
`ρ* = gibbs μ_U β W*`, i.e. `ρ*(dθ) = Z_{W*}⁻¹ e^{−a s*(z)/β} μ_U(dθ)`. -/
@[blueprint "lem:minimizer-gibbs"
  (statement := /-- Let $\rho^*\in\calD$ be a minimizer of $\calF$ on $\calD$, $s^*:=S^*r_{\rho^*}$
    and $W^*(\theta):=a\,s^*(z)$. Then $Z_{W^*}<\infty$ and $\rho^*=\hat\mu_{W^*}$, i.e.
    $\rho^*(\dd\theta)=Z_{W^*}^{-1}e^{-a s^*(z)/\beta}\,\mu_U(\dd\theta)$; with
    $\mu_U\propto e^{-U/\beta}\dd\theta$ this is
    $\rho^*(\dd a\dd z)\propto
    \exp\bigl(-\frac{a s^*(z)+\frac\lambda2a^2+V(z)}\beta\bigr)\dd a\dd z$.
    (Proof: with $\hat\mu:=\hat\mu_{W^*}\in\calD$ and $\rho_\eps:=(1-\eps)\rho^*+\eps\hat\mu$,
    Lemmas~\ref{lem:minimizer-decomposition}, \ref{lem:minimizer-expansion} and
    \ref{lem:klDiv-mixture} give
    $0\le\calF(\rho_\eps)-\calF(\rho^*)\le\frac{\eps^2}2\|F_{\hat\mu}-F_{\rho^*}\|^2
    -\eps\beta\KL(\rho^*\|\hat\mu)$; let $\eps\downarrow0$.) -/)]
theorem eq_gibbs_of_isMinimizer (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₀ ≤ freeEnergy Φ P f lam β ν₀ ρ) :
    ρ₀ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * analysis Φ P (residualLp Φ P f ρ₀) θ.2 := by
  set s := analysis Φ P (residualLp Φ P f ρ₀) with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |s z| ≤ ‖residualLp Φ P f ρ₀‖ := abs_analysis_le Φ P _
  /-- Step 1: `μhat = gibbs μ_U β (a s(z))` is a probability measure in the domain. -/
  set μhat := gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2 with hμhat
  haveI : IsProbabilityMeasure μhat := isProbabilityMeasure_gibbs_linear ν₀ lam hβ hs hC
  have hμhatkl : klDiv μhat (gibbsRef lam β ν₀) ≠ ⊤ := klDiv_gibbs_linear_ne_top ν₀ lam hβ hs hC
  have hfst₀ := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ₀ hρ₀).1
  have hfst₁ := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ μhat hμhatkl).1
  /-- Step 2: the decomposition at `ρ₀`, with `K = KL(ρ₀‖μhat)` and
  `D = ‖F_{μhat} − F_{ρ₀}‖²`. -/
  obtain ⟨hK₀, hF₀⟩ := freeEnergy_eq_sub_add_klDiv_gibbs ν₀ Φ P f hlam hβ hs hC ρ₀ hρ₀
  set K := (klDiv ρ₀ μhat).toReal with hK_def
  set D := ‖realizationLp Φ P μhat - realizationLp Φ P ρ₀‖ ^ 2 with hD_def
  have hD : 0 ≤ D := sq_nonneg _
  /-- Step 3: for `ε ∈ (0,1)` and the mixture `ρ_ε = (1−ε) ρ₀ + ε μhat ∈ 𝒟`, minimality, the
  decomposition, the expansion and the convexity of `KL` give `β K ≤ ε D / 2`. -/
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → β * K ≤ ε * D / 2 := by
    intro ε hε0 hε1
    set ρε : Measure (ℝ × Z) := (1 - ε).toNNReal • ρ₀ + ε.toNNReal • μhat with hρε
    haveI : IsProbabilityMeasure ρε := isProbabilityMeasure_mixture ρ₀ μhat hε0.le hε1.le
    obtain ⟨hρεU, -⟩ := toReal_klDiv_mixture_le hρ₀ hμhatkl hε0.le hε1.le
    obtain ⟨-, hρεμhat⟩ := toReal_klDiv_mixture_le hK₀
      (by rw [klDiv_self]; exact ENNReal.zero_ne_top) hε0.le hε1.le
    rw [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hρεμhat
    have hfstε := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρε hρεU).1
    have hle := hmin ρε ⟨inferInstance, hρεU⟩
    obtain ⟨-, hFε⟩ := freeEnergy_eq_sub_add_klDiv_gibbs ν₀ Φ P f hlam hβ hs hC ρε hρεU
    have hexp := populationRisk_sub_eq Φ P f ρ₀ ρε hfst₀ hfstε
    have hmix : realizationLp Φ P ρε - realizationLp Φ P ρ₀ =
        ε • (realizationLp Φ P μhat - realizationLp Φ P ρ₀) := by
      rw [hρε, realizationLp_mixture Φ P ρ₀ μhat hfst₀ hfst₁ hε0.le hε1.le, smul_sub, sub_smul,
        one_smul]
      abel
    rw [hmix, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hexp
    have h1 : ε * (β * K) ≤ ε * (ε * D / 2) := by nlinarith
    exact le_of_mul_le_mul_left h1 hε0
  /-- Step 4: letting `ε ↓ 0` gives `K = 0`, hence `ρ₀ = μhat`. -/
  have hK0 : K ≤ 0 := by
    by_contra h
    have hβK : 0 < β * K := mul_pos hβ (not_le.mp h)
    set ε := min (1 / 2) (β * K / (D + 1)) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hβK (by linarith))
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1 := key ε hε0 hε1
    have h2 : ε * D / 2 ≤ β * K / (D + 1) * D / 2 := by
      gcongr
      exact min_le_right _ _
    have h3 : β * K / (D + 1) * D / 2 < β * K := by
      rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hKeq : K = 0 := le_antisymm hK0 ENNReal.toReal_nonneg
  have hzero : klDiv ρ₀ μhat = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hKeq).resolve_right hK₀
  exact klDiv_eq_zero_iff.mp hzero

/-- **`lem:minimizer` (4), strong convexity in relative entropy.** For a minimizer `ρ*` and every
`ρ ∈ 𝒟`, `KL(ρ‖ρ*) < ∞` and
`ℱ(ρ) − ℱ(ρ*) = ½‖F_ρ − F_{ρ*}‖² + β KL(ρ‖ρ*) ≥ β KL(ρ‖ρ*)`. -/
@[blueprint "lem:minimizer-strong-convexity"
  (statement := /-- Let $\rho^*\in\calD$ be a minimizer of $\calF$ on $\calD$. For every
    $\rho\in\calD$, $\KL(\rho\|\rho^*)<\infty$ and
    \[
      \calF(\rho)-\calF(\rho^*)=\tfrac12\|F_\rho-F_{\rho^*}\|_{L^2(P_X)}^2+\beta\,\KL(\rho\|\rho^*)
      \ \ge\ \beta\,\KL(\rho\|\rho^*).
    \]
    (Lemma~\ref{lem:minimizer-selfconsistent-identity} with $\rho_0=\rho^*$, which is
    self-consistent by Lemma~\ref{lem:minimizer-gibbs}.) -/)]
theorem freeEnergy_sub_eq (hlam : 0 < lam) (hβ : 0 < β) (ρ₀ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₀] (hρ₀ : klDiv ρ₀ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₀ ≤ freeEnergy Φ P f lam β ν₀ ρ)
    (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    klDiv ρ ρ₀ ≠ ⊤ ∧
      freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρ₀ =
        1 / 2 * ‖realizationLp Φ P ρ - realizationLp Φ P ρ₀‖ ^ 2 + β * (klDiv ρ ρ₀).toReal ∧
      β * (klDiv ρ ρ₀).toReal ≤ freeEnergy Φ P f lam β ν₀ ρ - freeEnergy Φ P f lam β ν₀ ρ₀ := by
  obtain ⟨hK, h⟩ := freeEnergy_sub_eq_of_eq_gibbs Φ P f ν₀ hlam hβ ρ₀ hρ₀
    (eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ₀ hρ₀ hmin) ρ hρ
  refine ⟨hK, h, ?_⟩
  have h1 : 0 ≤ 1 / 2 * ‖realizationLp Φ P ρ - realizationLp Φ P ρ₀‖ ^ 2 := by positivity
  linarith

/-- **`lem:minimizer` (2), uniqueness.** Two minimizers of the free energy on `𝒟` coincide. -/
@[blueprint "lem:minimizer-unique"
  (statement := /-- The minimizer of $\calF$ on $\calD$ is unique: if $\rho_1,\rho_2\in\calD$ both
    minimize $\calF$ then $\rho_1=\rho_2$. (By Lemma~\ref{lem:minimizer-strong-convexity},
    $0\ge\calF(\rho_2)-\calF(\rho_1)\ge\beta\KL(\rho_2\|\rho_1)$, so $\KL(\rho_2\|\rho_1)=0$.) -/)]
theorem freeEnergy_minimizer_unique (hlam : 0 < lam) (hβ : 0 < β) (ρ₁ ρ₂ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (hρ₁ : klDiv ρ₁ (gibbsRef lam β ν₀) ≠ ⊤) (hρ₂ : klDiv ρ₂ (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin₁ : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₁ ≤ freeEnergy Φ P f lam β ν₀ ρ)
    (hmin₂ : ∀ ρ ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρ₂ ≤ freeEnergy Φ P f lam β ν₀ ρ) : ρ₁ = ρ₂ := by
  obtain ⟨hK, -, h⟩ := freeEnergy_sub_eq Φ P f ν₀ hlam hβ ρ₁ hρ₁ hmin₁ ρ₂ hρ₂
  have hle := hmin₂ ρ₁ ⟨inferInstance, hρ₁⟩
  have h0 : (klDiv ρ₂ ρ₁).toReal ≤ 0 := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have hKeq : (klDiv ρ₂ ρ₁).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
  exact (klDiv_eq_zero_iff.mp (((ENNReal.toReal_eq_zero_iff _).mp hKeq).resolve_right hK)).symm

end Minimizer

end LeanTends2Ridgelet
