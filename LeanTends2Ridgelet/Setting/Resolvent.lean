import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Operators

/-!
# The resolvent quadratic form `Q^ν_λ(f) = ⟪f, (K_ν + λ)⁻¹ f⟫`

Section 12.4 of the paper (`lem:range-sqrt`, `thm:order-of-limits-L`, `prop:energy-no-R`).
For a feature map `Φ`, a probability measure `P` on the inputs, a hidden law `ν` and `λ > 0`,
the quadratic form of the resolvent `(K_ν + λ)⁻¹` of the kernel operator `K_ν = S_ν S_ν*`,

  `Q^ν_λ(f) := ⟪f, (K_ν + λ)⁻¹ f⟫_{L²(P)}`   (`Qlam`),

measures the cost of representing `f` at regularization `λ`: `(λ/2) Q^ν_λ(f)` is the minimum
of the Tikhonov functional `u ↦ ½‖S_ν u − f‖² + (λ/2)‖u‖²` (`HeavyTail/EnergyNoR`), `λ ↦ Q^ν_λ(f)`
is nonincreasing with limit `‖S_ν† f‖²` if `f ∈ ran S_ν` and `+∞` otherwise
(`lem:range-sqrt`, `HeavyTail/Resolvent`), and it is Lipschitz in the kernel operator,
`|Q^ν_λ(f) − Q^{ν'}_λ(f)| ≤ λ⁻² ‖K_ν − K_{ν'}‖ ‖f‖²` (`thm:order-of-limits-L` (a)).

Only the definition is here (a definition module, importable by the Comparator challenge);
the theorems are in `HeavyTail/Resolvent` and `HeavyTail/EnergyNoR`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

/-- The resolvent quadratic form `Q^ν_λ(f) = ⟪f, (K_ν + λ)⁻¹ f⟫_{L²(P)}` of `lem:range-sqrt`,
with `kernelResolvent` for `(K_ν + λ)⁻¹`.  For `λ > 0` it equals
`‖S*(K_ν + λ)⁻¹ f‖²_{L²(ν)} + λ ‖(K_ν + λ)⁻¹ f‖²_{L²(P)}` (`Qlam_eq_norm_sq_add`), and
`(λ/2) Q^ν_λ(f)` is the minimum of the Tikhonov functional. -/
@[blueprint "def:ht-Q"
  (statement := /-- For $\nu\in\calP(Z)$, $\lambda>0$ and $f\in L^2(P_X)$ the
    \emph{resolvent quadratic form} is
    $Q^\nu_\lambda(f):=\langle f,(K_\nu+\lambda)^{-1}f\rangle_{L^2(P_X)}$, where
    $K_\nu=S_\nu S_\nu^*$ is the kernel operator and $(K_\nu+\lambda)^{-1}$ its resolvent
    (Definition~\ref{def:kernel-resolvent}). Equivalently, with $g=(K_\nu+\lambda)^{-1}f$,
    $Q^\nu_\lambda(f)=\|S^*g\|^2_{L^2(\nu)}+\lambda\|g\|^2_{L^2(P_X)}$; and
    $\frac\lambda2Q^\nu_\lambda(f)=\min_{u\in L^2(\nu)}\bigl[\frac12\|S_\nu u-f\|^2
    +\frac\lambda2\|u\|^2\bigr]$ (Proposition~\ref{prop:energy-no-R}). -/)]
noncomputable def Qlam (lam : ℝ) (f : Lp ℝ 2 P) : ℝ :=
  ⟪f, kernelResolvent Φ P ν lam f⟫

end LeanTends2Ridgelet
