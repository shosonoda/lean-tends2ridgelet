import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Defs

/-!
# The Holley–Stroock perturbation lemma

The standard fact (F3) of the paper: if `μ` satisfies `LSI(α)` and `ψ` is a bounded measurable
potential with `m ≤ ψ ≤ M`, then the Gibbs measure `ν = Z⁻¹ e^{−ψ} μ` (`gibbs μ 1 ψ`) satisfies
`LSI(α e^{−(M − m)})` (Bakry–Gentil–Ledoux, Prop. 5.1.6; Holley–Stroock).

The proof compares the two sides of the inequality separately through the density
`h = e^{−ψ}/Z ∈ [e^{−M}/Z, e^{−m}/Z]` of `ν` with respect to `μ`:

* `ent_le_mul_ent`: `Ent_ν(f) ≤ (sup h) Ent_μ(f)`, by the "inf" formula
  `Ent_ν(f) ≤ ∫ (f log (f/t) − f + t) dν` with `t = ∫ f dμ`, the nonnegativity of the integrand
  and `Ent_μ(f) = ∫ (f log (f/t) − f + t) dμ`;
* `integral_le_mul_integral`: `∫ ‖∇g‖² dμ ≤ (inf h)⁻¹ ∫ ‖∇g‖² dν`.

The two constants multiply to `sup h / inf h = e^{M − m}`, the normalization `Z` cancelling.
The comparison lemmas are stated for a general density `h`, through the identity
`∫ φ dν = ∫ h φ dμ` (valid for every `φ`, `Measure.tilted`'s `integral_tilted`).

This material belongs upstream (Mathlib).
-/

namespace LeanTends2Ridgelet.LogSobolev

open MeasureTheory Real
open scoped ENNReal

/-! ### Comparison of entropies and of Dirichlet forms under a bounded change of density -/

section Perturbation

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {h : α → ℝ}

/-- **Entropy comparison.** If `ν = h μ` with `0 ≤ h ≤ K` then `Ent_ν(f) ≤ K Ent_μ(f)` for
`f ≥ 0`. -/
@[blueprint "lem:lsi-ent-comparison"
  (statement := /-- Let $\mu,\nu$ be probability measures with $\dd\nu=h\dd\mu$, $0\le h\le K$.
    Then $\Ent_\nu(f)\le K\,\Ent_\mu(f)$ for every $f\ge0$ with $f,\ f\log f\in L^1(\mu)\cap
    L^1(\nu)$. -/)
  (proof := /-- With $t=\int f\dd\mu>0$ and $\varphi_t(u)=u\log u-u\log t-u+t\ge0$,
    $\Ent_\nu(f)\le\int\varphi_t(f)\dd\nu=\int h\,\varphi_t(f)\dd\mu\le K\int\varphi_t(f)\dd\mu
    =K\,\Ent_\mu(f)$. If $\int f\dd\mu=0$ both entropies vanish. -/)]
theorem ent_le_mul_ent (hh : Measurable h) (hh0 : ∀ x, 0 ≤ h x) {K : ℝ} (hK : ∀ x, h x ≤ K)
    (hν : ∀ φ : α → ℝ, ∫ x, φ x ∂ν = ∫ x, h x * φ x ∂μ) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f μ) (hfl : Integrable (fun x => f x * log (f x)) μ)
    (hfiν : Integrable f ν) (hflν : Integrable (fun x => f x * log (f x)) ν) :
    ent ν f ≤ K * ent μ f := by
  have hhb : ∀ᵐ x ∂μ, ‖h x‖ ≤ K := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]; exact hK x
  have hhi : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable K hhb
  set a := ∫ x, f x ∂μ with ha_def
  have ha : 0 ≤ a := integral_nonneg hf
  rcases ha.eq_or_lt with ha0 | hapos
  · /-- Step 1: if `∫ f dμ = 0` then `f = 0` `μ`-a.e., hence `ν`-a.e., and both entropies
    vanish. -/
    have hf0 : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf hfi).mp ha0.symm
    have hfν : f =ᵐ[ν] 0 := by
      have h1 : ∫ x, f x ∂ν = 0 := by
        rw [hν, integral_congr_ae (g := fun _ => (0 : ℝ)) (hf0.mono fun x hx => by simp [hx])]
        simp
      exact (integral_eq_zero_iff_of_nonneg hf hfiν).mp h1
    rw [ent_of_ae_eq_zero hfν, ent_of_ae_eq_zero hf0, mul_zero]
  · /-- Step 2: the "inf" formula with `t = ∫ f dμ`: `Ent_ν(f) ≤ ∫ φ_t(f) dν`. -/
    set φ : α → ℝ := fun x => f x * log (f x) - f x * log a - f x + a with hφ_def
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => phi_nonneg (hf x) hapos
    have hφi : Integrable φ μ := ((hfl.sub (hfi.mul_const _)).sub hfi).add (integrable_const _)
    have h1 : ent ν f ≤ ∫ x, φ x ∂ν := by
      have := ent_le_of_pos (μ := ν) hf hapos
      rwa [hφ_def, integral_add _ (integrable_const _), integral_sub _ hfiν,
        integral_sub hflν (hfiν.mul_const _), integral_mul_const, integral_const,
        probReal_univ, one_smul]
      · exact hflν.sub (hfiν.mul_const _)
      · exact (hflν.sub (hfiν.mul_const _)).sub hfiν
    /-- Step 3: `∫ φ_t(f) dν = ∫ h φ_t(f) dμ ≤ K ∫ φ_t(f) dμ = K Ent_μ(f)`. -/
    have h2 : ∫ x, φ x ∂ν ≤ K * ∫ x, φ x ∂μ := by
      rw [hν, ← integral_const_mul]
      refine integral_mono (hφi.bdd_mul hh.aestronglyMeasurable hhb) (hφi.const_mul K)
        fun x => mul_le_mul_of_nonneg_right (hK x) (hφ0 x)
    have h3 : ∫ x, φ x ∂μ = ent μ f := by
      rw [hφ_def, integral_add _ (integrable_const _), integral_sub _ hfi,
        integral_sub hfl (hfi.mul_const _), integral_mul_const, integral_const,
        probReal_univ, one_smul, ← ha_def]
      · unfold ent; rw [← ha_def]; ring
      · exact hfl.sub (hfi.mul_const _)
      · exact (hfl.sub (hfi.mul_const _)).sub hfi
    rw [h3] at h2
    exact h1.trans h2

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- **Comparison of integrals of nonnegative functions.** If `ν = h μ` with `c ≤ h ≤ K`, `c > 0`,
then `∫ ψ dμ ≤ c⁻¹ ∫ ψ dν` for `ψ ≥ 0`. -/
@[blueprint "lem:lsi-dirichlet-comparison"
  (statement := /-- Let $\dd\nu=h\dd\mu$ with $0<c\le h\le K$. Then
    $\int\psi\dd\mu\le c^{-1}\int\psi\dd\nu$ for every integrable $\psi\ge0$. -/)]
theorem integral_le_mul_integral (hh : Measurable h) {c : ℝ} (hc : 0 < c) (hch : ∀ x, c ≤ h x)
    {K : ℝ} (hK : ∀ x, h x ≤ K) (hν : ∀ φ : α → ℝ, ∫ x, φ x ∂ν = ∫ x, h x * φ x ∂μ)
    {ψ : α → ℝ} (hψ : ∀ x, 0 ≤ ψ x) (hψi : Integrable ψ μ) :
    ∫ x, ψ x ∂μ ≤ c⁻¹ * ∫ x, ψ x ∂ν := by
  have hhb : ∀ᵐ x ∂μ, ‖h x‖ ≤ K := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans (hch x))]; exact hK x
  rw [hν, le_inv_mul_iff₀ hc, ← integral_const_mul]
  exact integral_mono (hψi.const_mul c) (hψi.bdd_mul hh.aestronglyMeasurable hhb)
    fun x => mul_le_mul_of_nonneg_right (hch x) (hψ x)

end Perturbation

/-! ### The Holley–Stroock lemma -/

section HolleyStroock

/-- The Gibbs measure `gibbs μ β W` is the exponential tilt of `μ` by `−W/β` when
`e^{−W/β} ∈ L¹(μ)` (a copy of `gibbs_eq_tilted` of `Basic/GibbsVariational`, which is not
imported here). -/
theorem gibbs_eq_tilted_of_integrable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {β : ℝ}
    {W : Θ → ℝ} (hexp : Integrable (fun θ => exp (-W θ / β)) μ) :
    gibbs μ β W = μ.tilted fun θ => -W θ / β := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [gibbs]
  have hZ : 0 < ∫ θ, exp (-W θ / β) ∂μ := integral_exp_pos hexp
  have hZ' : ENNReal.ofReal (∫ θ, exp (-W θ / β) ∂μ) =
      ∫⁻ θ, ENNReal.ofReal (exp (-W θ / β)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun _ => (exp_pos _).le)
  unfold gibbs Measure.tilted
  rw [← hZ', ← ENNReal.ofReal_inv_of_pos hZ, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext θ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_eq_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **(F3), Holley–Stroock.** If `μ` satisfies `LSI(α)` and `m ≤ ψ ≤ M` is measurable, then
`ν = Z⁻¹ e^{−ψ} μ` (`gibbs μ 1 ψ`) satisfies `LSI(α e^{−(M − m)})`.  (The statement of
`Dynamics/LSI.lean`, with the additional hypotheses `0 < α` and `OpensMeasurableSpace E`.) -/
@[blueprint "lem:lsi-holley-stroock"
  (statement := /-- \emph{(F3, Holley--Stroock.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$,
    $\psi$ is measurable with $m\le\psi\le M$ and $\nu:=Z^{-1}e^{-\psi}\mu$, then $\nu$ satisfies
    $\mathrm{LSI}(\alpha e^{-(M-m)})$. -/)
  (proof := /-- The density $h=e^{-\psi}/Z$ of $\nu$ satisfies $e^{-M}/Z\le h\le e^{-m}/Z$. By
    Lemma~\ref{lem:lsi-ent-comparison}, $\Ent_\nu(g^2)\le\frac{e^{-m}}Z\Ent_\mu(g^2)
    \le\frac{e^{-m}}Z\frac2\alpha\int|\nabla g|^2\dd\mu$, and by
    Lemma~\ref{lem:lsi-dirichlet-comparison}, $\int|\nabla g|^2\dd\mu\le Ze^{M}\int|\nabla g|^2
    \dd\nu$; the normalization cancels and the constants multiply to $e^{M-m}$. -/)]
theorem satisfiesLSI_gibbs_of_bounded {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (hμ : SatisfiesLSI μ α) {ψ : E → ℝ} (hψ : Measurable ψ) {m M : ℝ}
    (hm : ∀ x, m ≤ ψ x) (hM : ∀ x, ψ x ≤ M) :
    SatisfiesLSI (gibbs μ 1 ψ) (α * Real.exp (-(M - m))) := by
  /-- Step 1: the normalization `Z = ∫ e^{−ψ} dμ ∈ [e^{−M}, e^{−m}]`. -/
  have hexp : Integrable (fun x => exp (-ψ x / 1)) μ := by
    refine Integrable.of_bound ((hψ.neg.div_const 1).exp.aestronglyMeasurable) (exp (-m))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), div_one]
    exact exp_le_exp.mpr (by linarith [hm x])
  set Z := ∫ x, exp (-ψ x / 1) ∂μ with hZ_def
  have hZpos : 0 < Z := integral_exp_pos hexp
  set ν := gibbs μ 1 ψ with hν_def
  haveI : IsProbabilityMeasure ν := by
    rw [hν_def, gibbs_eq_tilted_of_integrable hexp]
    exact isProbabilityMeasure_tilted hexp
  /-- Step 2: `∫ φ dν = ∫ h φ dμ` for every `φ`, with `h = e^{−ψ}/Z ∈ [e^{−M}/Z, e^{−m}/Z]`. -/
  set h : E → ℝ := fun x => exp (-ψ x / 1) / Z with hh_def
  have hhm : Measurable h := ((hψ.neg.div_const 1).exp.div_const Z)
  have hν : ∀ φ : E → ℝ, ∫ x, φ x ∂ν = ∫ x, h x * φ x ∂μ := fun φ => by
    rw [hν_def, gibbs_eq_tilted_of_integrable hexp, integral_tilted]
    rfl
  have hh0 : ∀ x, exp (-M) / Z ≤ h x := fun x => by
    simp only [hh_def, div_one]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith [hM x])) hZpos.le
  have hhK : ∀ x, h x ≤ exp (-m) / Z := fun x => by
    simp only [hh_def, div_one]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith [hm x])) hZpos.le
  have hc : 0 < exp (-M) / Z := by positivity
  /-- Step 3: the two comparisons, for a test function `g`. -/
  intro g hg hs
  have hgc := hg.continuous
  have h1 : ent ν (fun x => g x ^ 2) ≤ exp (-m) / Z * ent μ (fun x => g x ^ 2) :=
    ent_le_mul_ent hhm (fun x => hc.le.trans (hh0 x)) hhK hν (fun x => sq_nonneg _)
      (integrable_sq hgc hs) (integrable_sq_mul_log hgc hs) (integrable_sq hgc hs)
      (integrable_sq_mul_log hgc hs)
  have h2 : ent μ (fun x => g x ^ 2) ≤ 2 / α * ∫ x, ‖gradient g x‖ ^ 2 ∂μ := hμ g hg hs
  have h3 : ∫ x, ‖gradient g x‖ ^ 2 ∂μ ≤ (exp (-M) / Z)⁻¹ * ∫ x, ‖gradient g x‖ ^ 2 ∂ν :=
    integral_le_mul_integral hhm hc hh0 hhK hν (fun x => by positivity)
      (integrable_norm_gradient_sq hg hs)
  /-- Step 4: combine; the constants multiply to `e^{M − m}` and `Z` cancels. -/
  have hI : 0 ≤ ∫ x, ‖gradient g x‖ ^ 2 ∂ν := integral_nonneg fun x => by positivity
  have hK0 : 0 ≤ exp (-m) / Z := by positivity
  change ent ν (fun x => g x ^ 2) ≤ _
  calc ent ν (fun x => g x ^ 2)
      ≤ exp (-m) / Z * (2 / α * ((exp (-M) / Z)⁻¹ * ∫ x, ‖gradient g x‖ ^ 2 ∂ν)) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hK0)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 / (α * exp (-(M - m))) * ∫ x, ‖gradient g x‖ ^ 2 ∂ν := by
        have e1 : exp (-m) * exp m = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        have e2 : exp (-M) * exp M = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        rw [exp_neg (M - m), exp_sub]
        field_simp
        linear_combination (∫ x, ‖gradient g x‖ ^ 2 ∂ν) * e1 -
          (∫ x, ‖gradient g x‖ ^ 2 ∂ν) * e2

end HolleyStroock

end LeanTends2Ridgelet.LogSobolev
