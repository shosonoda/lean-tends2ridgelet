import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.SampleThreshold
import LeanTends2Ridgelet.ToFoML.HausslerCovering

/-!
# Haussler's covering bound for the `tanh` feature class (`lem:tanh-haussler`)

The `N`-free covering bound `coveringNumber_le_of_pdimLE_haussler` of
`ToFoML/HausslerCovering.lean`, applied to the `tanh` feature class on `ℝ^m` (pseudo-dimension
at most `m + 1`, `tanhFeature_pdimLE`), gives the hypothesis `HausslerCovering m 8 6` of
`SampleThreshold/Complexity.lean`:
`N(ε, Φ|_x, L²(P_N)) ≤ (8/ε)^{6(m+1)}` for every `0 < ε ≤ 1/2`, every `N` and every sample.
Through `tanh_featureRademacher_le_of_haussler` and `tanh_productRademacher_le_of_haussler` this
yields the paper's log-free bounds `lem:tanh-complexity` (b) and `lem:psi-complexity` with the
explicit absolute constants
`C_P = (1 + 6√(log 16) + 12√2)√6 ≤ 69` and `C'_P = (1 + 6√(log 32) + 12√2)√12 ≤ 101`.
-/

namespace LeanTends2Ridgelet

/-- **Haussler's covering bound for the `tanh` feature class** (`lem:tanh-haussler`):
`HausslerCovering m 8 6`, i.e. `N(ε, Φ|_x, L²(P_N)) ≤ (8/ε)^{6(m+1)}` for `0 < ε ≤ 1/2`, every
`N` and every sample `x` in `ℝ^m`. -/
@[blueprint "lem:tanh-haussler"
  (statement := /-- For every $m$, $\mathrm{HC}(m,8,6)$ holds: for every $N$, every
    $x_1,\dots,x_N\in\R^m$ and every $0<\eps\le1/2$,
    $\mathcal N(\eps,\Phi,L_2(P_N))\le(8/\eps)^{6(m+1)}$. -/)
  (proof := /-- Lemma~\ref{lem:haussler-covering} with $d=m+1$
    (Lemma~\ref{lem:tanh-complexity-pdim}) and $|\varphi_z|\le1$. -/)]
theorem tanh_hausslerCovering (m : ℕ) : HausslerCovering m 8 6 := by
  intro N x ε hε hε2
  exact coveringNumber_le_of_pdimLE_haussler (tanhFeature m).φ x (Nat.le_add_left 1 m)
    (tanhFeature_pdimLE m) (fun z k => (tanhFeature m).abs_le_one z (x k)) hε (by linarith)

end LeanTends2Ridgelet
