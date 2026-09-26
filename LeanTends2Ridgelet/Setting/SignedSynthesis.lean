import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Measures
import LeanTends2Ridgelet.ToMathlib.SignedMeasureIntegral

/-!
# Synthesis of a signed measure

Section 6 (Setting) of the paper: for a finite signed measure `γ` on `Z` the synthesis
`(Sγ)(x) = ∫ φ_z(x) γ(dz)` (`signedSynthesis`), so that the realization of a particle measure
is the synthesis of its coefficient measure, `F_ρ = S(Πρ)`, and the risk depends on `ρ` only
through `Πρ`. The `β = 0` problem of the zero-temperature limit is a problem on signed
measures.
-/

namespace LeanTends2Ridgelet

open MeasureTheory

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The synthesis `(Sγ)(x) = ∫ φ_z(x) γ(dz)` of a finite signed measure `γ` on `Z`. -/
@[blueprint "def:signed-synthesis"
  (statement := /-- For a finite signed Borel measure $\gamma$ on $Z$ the synthesis is
    $(S\gamma)(x):=\int_Z\varphi_z(x)\,\gamma(\dd z)$; if $\gamma=h\nu$ with $h\in L^2(\nu)$
    then $S\gamma=S_\nu h$, and $F_\rho=S\,\Pi\rho$ when $\int|a|\,\dd\rho<\infty$. -/)]
noncomputable def signedSynthesis (Φ : Feature X Z) (γ : SignedMeasure Z) (x : X) : ℝ :=
  γ.integral fun z => Φ z x

/-- The risk of a coefficient measure, `L(γ) = ½ ‖Sγ − f‖²_{L²(P)}`. -/
@[blueprint "def:signed-risk"
  (statement := /-- For a finite signed measure $\gamma$ on $Z$,
    $L(\gamma):=\tfrac12\|S\gamma-f\|^2_{L^2(P_X)}$. -/)]
noncomputable def signedRisk (Φ : Feature X Z) (P : Measure X) (f : X → ℝ)
    (γ : SignedMeasure Z) : ℝ :=
  (1 / 2) * ∫ x, (signedSynthesis Φ γ x - f x) ^ 2 ∂P

/-- The risk of a coefficient measure is nonnegative (no integrability needed: the Bochner
integral of a nonnegative function is nonnegative). -/
theorem signedRisk_nonneg (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) (γ : SignedMeasure Z) :
    0 ≤ signedRisk Φ P f γ :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)

end LeanTends2Ridgelet
