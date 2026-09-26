import Mathlib
import Architect

/-!
# The iterated derivative of a composition with a continuous linear map: norm bound

Mathlib's `ContinuousLinearMap.iteratedFDeriv_comp_right` identifies the iterated derivative of
`f ∘ L`, for a continuous linear map `L : G →L[𝕜] E` and a `C^N` map `f`, `n ≤ N`, with
`(iteratedFDeriv 𝕜 n f (L z)).compContinuousLinearMap (fun _ => L)`.  Together with
`ContinuousMultilinearMap.norm_compContinuousLinearMap_le` this gives the operator norm bound

`‖iteratedFDeriv 𝕜 n (f ∘ L) z‖ ≤ ‖iteratedFDeriv 𝕜 n f (L z)‖ * ‖L‖ ^ n`

(`ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le`), the chain rule for the composition
with a linear map.  Mathlib has the equality for linear isometry equivalences
(`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`) but not this inequality.

This material belongs upstream (Mathlib, `Mathlib/Analysis/Calculus/ContDiff/Bounds`).
-/

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Chain rule bound for the composition with a continuous linear map.** If `f` is `C^N` and
`n ≤ N`, then `‖∇^n (f ∘ L)(z)‖ ≤ ‖∇^n f (L z)‖ · ‖L‖^n`. -/
theorem ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le (L : G →L[𝕜] E) {f : E → F}
    {N : WithTop ℕ∞} (hf : ContDiff 𝕜 N f) {n : ℕ} (hn : n ≤ N) (z : G) :
    ‖iteratedFDeriv 𝕜 n (f ∘ L) z‖ ≤ ‖iteratedFDeriv 𝕜 n f (L z)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf z hn]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp
