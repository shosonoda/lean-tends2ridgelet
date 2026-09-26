import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.RegularizationLimit
import LeanTends2Ridgelet.Basic.Operators

/-!
# Representability and the minimum-norm representer

Section 6.1 of the paper (`ass:representability`, `lem:minimum-norm-representer`), for a feature
map `Φ : Feature X Z`, a probability measure `P` on the inputs, a target `f ∈ L²(P)` and the
reference hidden law `ν₀`, with `S₀ = S_{ν₀} : L²(ν₀) → L²(P)` the synthesis operator:

* the representability assumption (R), `f ∈ ran S₀` (`Representable`), and the canonical
  (minimum-norm) ridgelet transform `u₀† = S₀† f`, the orthogonal projection of any
  representer onto `(ker S₀)ᗮ` (`canonicalRidgelet`), are defined in
  `Setting/RegularizationLimit`;
* `lem:minimum-norm-representer`: `u₀†` is a representer, does not depend on the choice of the
  representer (`canonicalRidgelet_eq`, `synthesis_canonicalRidgelet`), satisfies Pythagoras
  `‖u‖² = ‖u₀†‖² + ‖u − u₀†‖²` for every representer `u` (`norm_sq_representer_eq`), hence is
  the representer of minimum norm (`norm_canonicalRidgelet_le`, `eq_canonicalRidgelet_of_norm_le`)
  and the unique representer in `(ker S₀)ᗮ = closure (ran S₀*)`
  (`eq_canonicalRidgelet_of_mem_orthogonal`, `orthogonal_ker_synthesis`).

In the project the reference law `ν₀` is a primitive probability measure (the paper writes
`ν₀ ∝ e^{−V/β} dz`), so the convention (eq:convention-V1) of the paper, "keep `ν₀` fixed while
`(λ, β)` vary", is automatic: `ν₀` never depends on `(λ, β)`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-! ### The minimum-norm representer -/

/-- The synthesis operator does not see the projection onto `(ker S_{ν₀})ᗮ`:
`S_{ν₀} (P_{(ker S)ᗮ} u) = S_{ν₀} u`, since `u − P_{(ker S)ᗮ} u ∈ ker S`. -/
theorem synthesis_starProjection_orthogonal_ker (u : Lp ℝ 2 ν₀) :
    synthesis Φ P ν₀ (((synthesis Φ P ν₀).ker)ᗮ.starProjection u) =
      synthesis Φ P ν₀ u := by
  have h := Submodule.sub_starProjection_mem_orthogonal
    (K := ((synthesis Φ P ν₀).ker)ᗮ) u
  rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h.symm

/-- Two representers of the same function have the same projection onto `(ker S_{ν₀})ᗮ`:
they differ by an element of `ker S_{ν₀}`. -/
theorem starProjection_orthogonal_ker_eq {u u' : Lp ℝ 2 ν₀}
    (h : synthesis Φ P ν₀ u = synthesis Φ P ν₀ u') :
    ((synthesis Φ P ν₀).ker)ᗮ.starProjection u =
      ((synthesis Φ P ν₀).ker)ᗮ.starProjection u' := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact h

/-- **`lem:minimum-norm-representer` (1), independence of the choice.** For every representer
`u₀` of `f`, `u₀† = P_{(ker S_{ν₀})ᗮ} u₀`. -/
@[blueprint "lem:minimum-norm-representer-projection"
  (statement := /-- Assume (R). $u_0^\dagger:=P_{(\ker S_{\nu_0})^\perp}u_0$ is a representer and
    does not depend on the choice of the representer $u_0$: for every representer $u_0$ of $f$,
    $S_{\nu_0}^\dagger f=P_{(\ker S_{\nu_0})^\perp}u_0$ and $S_{\nu_0}u_0^\dagger=f$.
    (Two representers differ by an element of $\ker S_{\nu_0}$, so their projections onto
    $(\ker S_{\nu_0})^\perp$ coincide; and $u_0-u_0^\dagger\in\ker S_{\nu_0}$.) -/)]
theorem canonicalRidgelet_eq {f : Lp ℝ 2 P} {u₀ : Lp ℝ 2 ν₀} (h : synthesis Φ P ν₀ u₀ = f) :
    canonicalRidgelet Φ P ν₀ f = ((synthesis Φ P ν₀).ker)ᗮ.starProjection u₀ := by
  have hf : Representable Φ P ν₀ f := (representable_iff Φ P ν₀ f).mpr ⟨u₀, h⟩
  unfold canonicalRidgelet
  rw [dif_pos hf]
  /-- The chosen representer and `u₀` have the same synthesis `f`. -/
  exact starProjection_orthogonal_ker_eq Φ P ν₀
    ((Classical.choose_spec (LinearMap.mem_range.mp hf)).trans h.symm)

/-- **`lem:minimum-norm-representer` (1), `u₀†` is a representer.** Under (R),
`S_{ν₀} u₀† = f`. -/
theorem synthesis_canonicalRidgelet {f : Lp ℝ 2 P} (hf : Representable Φ P ν₀ f) :
    synthesis Φ P ν₀ (canonicalRidgelet Φ P ν₀ f) = f := by
  obtain ⟨u₀, hu₀⟩ := (representable_iff Φ P ν₀ f).mp hf
  rw [canonicalRidgelet_eq Φ P ν₀ hu₀, synthesis_starProjection_orthogonal_ker, hu₀]

/-- `u₀† ∈ (ker S_{ν₀})ᗮ` (also when `f` is not representable, where `u₀† = 0`). -/
theorem canonicalRidgelet_mem_orthogonal (f : Lp ℝ 2 P) :
    canonicalRidgelet Φ P ν₀ f ∈ ((synthesis Φ P ν₀).ker)ᗮ := by
  unfold canonicalRidgelet
  split_ifs
  · exact Submodule.starProjection_apply_mem _ _
  · exact Submodule.zero_mem _

/-- **`lem:minimum-norm-representer` (2), Pythagoras.** For every representer `u` of `f`,
`‖u‖² = ‖u₀†‖² + ‖u − u₀†‖²` in `L²(ν₀)`. -/
@[blueprint "lem:minimum-norm-representer-pythagoras"
  (statement := /-- Assume (R). For every representer $u$ of $f$,
    $\|u\|^2_{L^2(\nu_0)}=\|u_0^\dagger\|^2_{L^2(\nu_0)}+\|u-u_0^\dagger\|^2_{L^2(\nu_0)}$.
    In particular $\|u_0^\dagger\|\le\|u\|$, with equality if and only if $u=u_0^\dagger$.
    ($u-u_0^\dagger\in\ker S_{\nu_0}\perp u_0^\dagger$, and Pythagoras.) -/)]
theorem norm_sq_representer_eq {f : Lp ℝ 2 P} {u : Lp ℝ 2 ν₀} (h : synthesis Φ P ν₀ u = f) :
    ‖u‖ ^ 2 = ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 + ‖u - canonicalRidgelet Φ P ν₀ f‖ ^ 2 := by
  rw [canonicalRidgelet_eq Φ P ν₀ h]
  /-- Pythagoras for the orthogonal projections onto `K = (ker S)ᗮ` and `Kᗮ`, where the
  projection onto `Kᗮ` is `u − P_K u`. -/
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection u
    ((synthesis Φ P ν₀).ker)ᗮ
  rw [Submodule.starProjection_orthogonal_val (K := (synthesis Φ P ν₀).kerᗮ)] at hp
  linarith

/-- **`lem:minimum-norm-representer` (2), minimality.** `‖u₀†‖ ≤ ‖u‖` for every representer
`u`. -/
theorem norm_canonicalRidgelet_le {f : Lp ℝ 2 P} {u : Lp ℝ 2 ν₀} (h : synthesis Φ P ν₀ u = f) :
    ‖canonicalRidgelet Φ P ν₀ f‖ ≤ ‖u‖ := by
  have hp := norm_sq_representer_eq Φ P ν₀ h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by nlinarith [sq_nonneg ‖u - canonicalRidgelet Φ P ν₀ f‖])

/-- **`lem:minimum-norm-representer` (2)/(3), the case of equality.** A representer `h` with
`‖h‖ ≤ ‖u₀†‖` is `u₀†`. -/
@[blueprint "lem:minimum-norm-representer-unique"
  (statement := /-- Assume (R). $u_0^\dagger$ is the unique representer in
    $(\ker S_{\nu_0})^\perp=\overline{\ran S_{\nu_0}^*}$, and if $h\in L^2(\nu_0)$ satisfies
    $S_{\nu_0}h=f$ and $\|h\|_{L^2(\nu_0)}\le\|u_0^\dagger\|_{L^2(\nu_0)}$ then $h=u_0^\dagger$.
    (A representer $h\in(\ker S_{\nu_0})^\perp$ satisfies
    $h-u_0^\dagger\in\ker S_{\nu_0}\cap(\ker S_{\nu_0})^\perp=\{0\}$; for the last claim,
    Pythagoras with $\|h\|^2\le\|u_0^\dagger\|^2$ forces $\|h-u_0^\dagger\|=0$.) -/)]
theorem eq_canonicalRidgelet_of_norm_le {f : Lp ℝ 2 P} {h : Lp ℝ 2 ν₀}
    (hh : synthesis Φ P ν₀ h = f) (hle : ‖h‖ ≤ ‖canonicalRidgelet Φ P ν₀ f‖) :
    h = canonicalRidgelet Φ P ν₀ f := by
  have hp := norm_sq_representer_eq Φ P ν₀ hh
  have hle2 : ‖h‖ ^ 2 ≤ ‖canonicalRidgelet Φ P ν₀ f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h0 : ‖h - canonicalRidgelet Φ P ν₀ f‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))

/-- **`lem:minimum-norm-representer` (3), uniqueness in `(ker S_{ν₀})ᗮ`.** A representer lying
in `(ker S_{ν₀})ᗮ` is `u₀†`. -/
theorem eq_canonicalRidgelet_of_mem_orthogonal {f : Lp ℝ 2 P} {h : Lp ℝ 2 ν₀}
    (hh : synthesis Φ P ν₀ h = f) (hmem : h ∈ ((synthesis Φ P ν₀).ker)ᗮ) :
    h = canonicalRidgelet Φ P ν₀ f := by
  /-- `h − u₀† ∈ ker S ∩ (ker S)ᗮ = {0}`. -/
  have h1 : h - canonicalRidgelet Φ P ν₀ f ∈ (synthesis Φ P ν₀).ker := by
    rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hh,
      synthesis_canonicalRidgelet Φ P ν₀ ((representable_iff Φ P ν₀ f).mpr ⟨h, hh⟩), sub_self]
  have h2 : h - canonicalRidgelet Φ P ν₀ f ∈ ((synthesis Φ P ν₀).ker)ᗮ :=
    Submodule.sub_mem _ hmem (canonicalRidgelet_mem_orthogonal Φ P ν₀ f)
  have h3 : h - canonicalRidgelet Φ P ν₀ f ∈
      (synthesis Φ P ν₀).ker ⊓ ((synthesis Φ P ν₀).ker)ᗮ := ⟨h1, h2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h3
  exact h3

/-- **`lem:minimum-norm-representer` (3), the identity `(ker S_{ν₀})ᗮ = closure (ran S_{ν₀}*)`**
(general Hilbert space theory). -/
theorem orthogonal_ker_synthesis :
    ((synthesis Φ P ν₀).ker)ᗮ =
      ((synthesisAdjoint Φ P ν₀).range).topologicalClosure :=
  ContinuousLinearMap.orthogonal_ker (synthesis Φ P ν₀)

/-- The canonical ridgelet transform lies in the closure of the range of the adjoint
`S_{ν₀}* = S*` (the analysis map). -/
theorem canonicalRidgelet_mem_closure_range_adjoint (f : Lp ℝ 2 P) :
    canonicalRidgelet Φ P ν₀ f ∈ ((synthesisAdjoint Φ P ν₀).range).topologicalClosure :=
  (orthogonal_ker_synthesis Φ P ν₀) ▸ canonicalRidgelet_mem_orthogonal Φ P ν₀ f

end LeanTends2Ridgelet
