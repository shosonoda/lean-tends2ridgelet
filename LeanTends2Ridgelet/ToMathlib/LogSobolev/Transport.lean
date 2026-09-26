import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Defs

/-!
# Transport of the log-Sobolev inequality by `C¹` maps

The standard fact (F4) of the paper in its `C¹` form: if `μ` satisfies `LSI(α)` and `T` is a
proper `C¹` map with `‖DT‖ ≤ L`, then `T_# μ` satisfies `LSI(α/L²)`
(`SatisfiesLSI.map_contDiff`; `SatisfiesLSI.map_lipschitz_contDiff` takes the Lipschitz
constant instead of the derivative bound).

The proof is the change of variables `g ↦ g ∘ T`: for a `C¹` test function `g` with compact
support on the target, `g ∘ T` is `C¹` with compact support (properness of `T`:
`hasCompactSupport_comp_of_isProperMap`) and `‖∇(g ∘ T)‖ ≤ L ‖∇g ∘ T‖` by the chain rule
(`norm_gradient_comp_le`).  Properness is needed: the definition `SatisfiesLSI` quantifies over
compactly supported test functions.  For a homeomorphism (the shear of the paper) properness is
automatic (`isProperMap_of_inverse`).

The Lipschitz version of the paper (a Lipschitz `T`, not `C¹`) would require the extension of the
LSI to Lipschitz test functions by regularization; it is not proved here.

This material belongs upstream (Mathlib).
-/

namespace LeanTends2Ridgelet.LogSobolev

open MeasureTheory Real Topology

/-! ### Compositions with proper maps -/

section Proper

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous bijection with continuous inverse is proper. -/
theorem isProperMap_of_inverse {T : X → Y} {S : Y → X} (hT : Continuous T) (hS : Continuous S)
    (h₁ : ∀ x, S (T x) = x) (h₂ : ∀ y, T (S y) = y) : IsProperMap T :=
  (Homeomorph.mk ⟨T, S, h₁, h₂⟩ hT hS).isProperMap

/-- `g ∘ T` has compact support when `g` has and `T` is proper. -/
theorem hasCompactSupport_comp_of_isProperMap [R1Space X] {g : Y → ℝ} (hg : HasCompactSupport g)
    {T : X → Y} (hT : IsProperMap T) : HasCompactSupport (g ∘ T) :=
  HasCompactSupport.of_support_subset_isCompact (hT.isCompact_preimage hg)
    fun _ hx => subset_tsupport g hx

end Proper

/-! ### The chain rule bound -/

section ChainRule

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']

/-- **Chain rule bound:** `‖∇(g ∘ T) x‖ ≤ L ‖∇g (T x)‖` when `‖DT‖ ≤ L`. -/
@[blueprint "lem:lsi-gradient-comp"
  (statement := /-- If $g$ and $T$ are differentiable and $\|DT(x)\|\le L$ for all $x$, then
    $|\nabla(g\circ T)(x)|\le L\,|\nabla g(T(x))|$. -/)]
theorem norm_gradient_comp_le {g : E' → ℝ} (hg : Differentiable ℝ g) {T : E → E'}
    (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L) (x : E) :
    ‖gradient (g ∘ T) x‖ ≤ L * ‖gradient g (T x)‖ := by
  rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, fderiv_comp x (hg _) (hT x)]
  calc ‖(fderiv ℝ g (T x)).comp (fderiv ℝ T x)‖
      ≤ ‖fderiv ℝ g (T x)‖ * ‖fderiv ℝ T x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ g (T x)‖ * L := mul_le_mul_of_nonneg_left (hL x) (norm_nonneg _)
    _ = L * ‖fderiv ℝ g (T x)‖ := mul_comm _ _

end ChainRule

/-! ### Transport -/

section Transport

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
  [MeasurableSpace E'] [OpensMeasurableSpace E']

/-- **(F4), transport by a `C¹` map.** If `μ` satisfies `LSI(α)` and `T` is a proper `C¹` map
with `‖DT(x)‖ ≤ L` for all `x`, then `T_# μ` satisfies `LSI(α/L²)`.  (The paper states (F4) for
Lipschitz maps; this is the `C¹` version, for maps with compact preimages of compact sets, as
the shear of the paper.) -/
@[blueprint "lem:lsi-transport-contdiff"
  (statement := /-- \emph{(F4, transport.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$ and
    $T$ is a proper $C^1$ map with $\|DT\|\le L$, then $T_\#\mu$ satisfies
    $\mathrm{LSI}(\alpha/L^2)$. -/)
  (proof := /-- For $g\in C^1_c$ on the target, $g\circ T\in C^1_c$ and
    $|\nabla(g\circ T)|\le L\,|\nabla g|\circ T$ (Lemma~\ref{lem:lsi-gradient-comp}), so
    $\Ent_{T_\#\mu}(g^2)=\Ent_\mu((g\circ T)^2)\le\frac2\alpha\int|\nabla(g\circ T)|^2\dd\mu
    \le\frac{2L^2}\alpha\int|\nabla g|^2\dd T_\#\mu$. -/)]
theorem SatisfiesLSI.map_contDiff {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hμ : SatisfiesLSI μ α) {T : E → E'} (hT : Measurable T) (hTd : ContDiff ℝ 1 T)
    (hTp : IsProperMap T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L) :
    SatisfiesLSI (μ.map T) (α / L ^ 2) := by
  intro g hg hs
  have hgc := hg.continuous
  have hc1 : Continuous fun y => g y ^ 2 * log (g y ^ 2) := continuous_mul_log.comp (hgc.pow 2)
  have hc2 : Continuous fun y => g y ^ 2 := hgc.pow 2
  have hc3 : Continuous fun y => ‖gradient g y‖ ^ 2 := (continuous_gradient hg).norm.pow 2
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  /-- Step 1: `g ∘ T` is a test function on `E`. -/
  have hgT : ContDiff ℝ 1 (g ∘ T) := hg.comp hTd
  have hsT : HasCompactSupport (g ∘ T) := hasCompactSupport_comp_of_isProperMap hs hTp
  /-- Step 2: change of variables in the three integrals. -/
  have e1 : ∫ y, g y ^ 2 * log (g y ^ 2) ∂μ.map T = ∫ x, g (T x) ^ 2 * log (g (T x) ^ 2) ∂μ :=
    integral_map hT.aemeasurable hc1.aestronglyMeasurable
  have e2 : ∫ y, g y ^ 2 ∂μ.map T = ∫ x, g (T x) ^ 2 ∂μ :=
    integral_map hT.aemeasurable hc2.aestronglyMeasurable
  have e3 : ∫ y, ‖gradient g y‖ ^ 2 ∂μ.map T = ∫ x, ‖gradient g (T x)‖ ^ 2 ∂μ :=
    integral_map hT.aemeasurable hc3.aestronglyMeasurable
  /-- Step 3: the chain rule bound, integrated. -/
  have hint : Integrable (fun x => L ^ 2 * ‖gradient g (T x)‖ ^ 2) μ := by
    have := integrable_norm_gradient_sq (μ := μ.map T) hg hs
    rw [integrable_map_measure hc3.aestronglyMeasurable hT.aemeasurable] at this
    exact this.const_mul _
  have h4 : ∫ x, ‖gradient (g ∘ T) x‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ x, ‖gradient g (T x)‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hint
      (ae_of_all _ fun x => ?_)
    have := norm_gradient_comp_le (hg.differentiable one_ne_zero)
      (hTd.differentiable one_ne_zero) hL x
    calc ‖gradient (g ∘ T) x‖ ^ 2 ≤ (L * ‖gradient g (T x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = L ^ 2 * ‖gradient g (T x)‖ ^ 2 := by ring
  /-- Step 4: the LSI of `μ` for `g ∘ T`. -/
  have h5 := hμ (g ∘ T) hgT hsT
  simp only [Function.comp_apply] at h5
  rw [e1, e2, e3]
  calc ∫ x, g (T x) ^ 2 * log (g (T x) ^ 2) ∂μ -
        (∫ x, g (T x) ^ 2 ∂μ) * log (∫ x, g (T x) ^ 2 ∂μ)
      ≤ 2 / α * ∫ x, ‖gradient (g ∘ T) x‖ ^ 2 ∂μ := h5
    _ ≤ 2 / α * (L ^ 2 * ∫ x, ‖gradient g (T x)‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 / (α / L ^ 2) * ∫ x, ‖gradient g (T x)‖ ^ 2 ∂μ := by
        rw [div_div_eq_mul_div]
        ring

/-- **(F4) with a Lipschitz constant.** If `μ` satisfies `LSI(α)` and `T` is a proper `C¹` map
which is `L`-Lipschitz, then `T_# μ` satisfies `LSI(α/L²)`. -/
@[blueprint "lem:lsi-transport-lipschitz-contdiff"
  (statement := /-- \emph{(F4, transport.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$ and
    $T$ is a proper $C^1$ map which is Lipschitz with constant $L$, then $T_\#\mu$ satisfies
    $\mathrm{LSI}(\alpha/L^2)$. -/)]
theorem SatisfiesLSI.map_lipschitz_contDiff {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (hμ : SatisfiesLSI μ α) {T : E → E'} (hT : Measurable T)
    (hTd : ContDiff ℝ 1 T) (hTp : IsProperMap T) {L : NNReal} (hL : LipschitzWith L T) :
    SatisfiesLSI (μ.map T) (α / (L : ℝ) ^ 2) :=
  SatisfiesLSI.map_contDiff hα hμ hT hTd hTp fun x =>
    ((hTd.differentiable one_ne_zero) x).hasFDerivAt.le_of_lipschitz hL

end Transport

end LeanTends2Ridgelet.LogSobolev
