import Mathlib
import Architect

/-!
# Feature maps

The abstract setting of the paper (Section 2, assumption (A3) generalized): the input space
`X` and the hidden-parameter space `Z` are measurable spaces, and a *feature map* is a jointly
measurable function `φ : Z → X → ℝ` bounded by one.  The concrete feature
`φ_{(w,b)}(x) = tanh(wᵀx − b)` of the paper is `tanhFeature` in
`LeanTends2Ridgelet.Setting.Tanh`.

Only the bound `|φ| ≤ 1` and joint measurability are part of the structure; the Lipschitz
property in the hidden parameter (used through `√(R_X² + 1)` in the paper) is the separate
predicate `Feature.LipschitzIn`, added as a hypothesis where needed.
-/

namespace LeanTends2Ridgelet

open MeasureTheory

/-- A feature map `φ : Z → X → ℝ` on measurable spaces `X` (inputs) and `Z` (hidden
parameters): jointly measurable and bounded by one.  This abstracts assumption (A3) of the
paper, where `φ_{(w,b)}(x) = tanh(wᵀx − b)`. -/
@[blueprint "def:feature"
  (statement := /-- Let $\calX$ and $Z$ be measurable spaces. A \emph{feature map} is a jointly
    measurable function $\varphi\colon Z\times\calX\to\R$, $(z,x)\mapsto\varphi_z(x)$, with
    $|\varphi_z(x)|\le1$ for all $z\in Z$ and $x\in\calX$. Assumption (A3) of the paper,
    $\varphi_{(w,b)}(x)=\tanh(w^\top x-b)$ on $Z=\R^m\times\R$, is the instance
    `tanhFeature`. -/)]
structure Feature (X Z : Type*) [MeasurableSpace X] [MeasurableSpace Z] where
  /-- The feature `φ z x = φ_z(x)`. -/
  φ : Z → X → ℝ
  /-- Joint measurability of `(z, x) ↦ φ z x`. -/
  measurable : Measurable (Function.uncurry φ)
  /-- The uniform bound `|φ_z(x)| ≤ 1`. -/
  abs_le_one : ∀ z x, |φ z x| ≤ 1

namespace Feature

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- A feature map is applied as a function: `Φ z x = Φ.φ z x`. -/
instance : CoeFun (Feature X Z) (fun _ => Z → X → ℝ) := ⟨Feature.φ⟩

/-- Unfolding the coercion to a function. -/
@[simp] theorem coe_apply (Φ : Feature X Z) (z : Z) (x : X) : Φ z x = Φ.φ z x := rfl

/-- For a fixed hidden parameter `z`, the feature `x ↦ Φ z x` is measurable. -/
@[simp, fun_prop]
theorem measurable_curry (Φ : Feature X Z) (z : Z) : Measurable (Φ z) := by
  have h : Φ z = fun x => Function.uncurry Φ.φ (z, x) := rfl
  rw [h]
  exact Φ.measurable.comp measurable_prodMk_left

/-- For a fixed input `x`, the function `z ↦ Φ z x` is measurable. -/
@[simp, fun_prop]
theorem measurable_swap (Φ : Feature X Z) (x : X) : Measurable fun z => Φ z x := by
  have h : (fun z => Φ z x) = fun z => Function.uncurry Φ.φ (z, x) := rfl
  rw [h]
  exact Φ.measurable.comp measurable_prodMk_right

/-- The bound `|Φ z x| ≤ 1` for the coerced function. -/
theorem abs_apply_le_one (Φ : Feature X Z) (z : Z) (x : X) : |Φ z x| ≤ 1 := Φ.abs_le_one z x

/-- The bound `‖Φ z x‖ ≤ 1` for the coerced function. -/
theorem norm_apply_le_one (Φ : Feature X Z) (z : Z) (x : X) : ‖Φ z x‖ ≤ 1 :=
  Φ.abs_le_one z x

/-- The bound `Φ z x ^ 2 ≤ 1`. -/
theorem sq_apply_le_one (Φ : Feature X Z) (z : Z) (x : X) : Φ z x ^ 2 ≤ 1 := by
  have h := Φ.abs_le_one z x
  nlinarith [abs_nonneg (Φ z x), sq_abs (Φ z x)]

/-- The feature map is Lipschitz in the hidden parameter, uniformly in the input: there is a
constant `L` with `|Φ z x − Φ z' x| ≤ L · dist z z'` for all `x`, `z`, `z'`.  For the tanh
feature of the paper under (A1) this holds with `L = √(R_X² + 1)`. -/
@[blueprint "def:feature-lipschitz"
  (statement := /-- Let $Z$ be a metric space. The feature map $\varphi$ is
    \emph{Lipschitz in the hidden parameter} if there is $L\ge0$ such that
    $|\varphi_z(x)-\varphi_{z'}(x)|\le L\,d(z,z')$ for all $x\in\calX$ and $z,z'\in Z$. Under
    (A1) and (A3) this holds with $L=\sqrt{R_X^2+1}$. -/)]
def LipschitzIn [PseudoMetricSpace Z] (Φ : Feature X Z) : Prop :=
  ∃ L : ℝ, ∀ x z z', |Φ z x - Φ z' x| ≤ L * dist z z'

/-! ### Restriction and reparametrization of feature maps -/

/-- The restriction of a feature map to the inputs in a set `A ⊆ X` (as a subtype with the
subtype measurable space): `(Φ.restrict A) z x = Φ z x`.  Used with `A = {|x| ≤ R_X}`, which
is assumption (A1). -/
@[blueprint "def:feature-restrict"
  (statement := /-- For a feature map $\varphi$ on $Z\times\calX$ and a subset
    $A\subseteq\calX$, the \emph{restriction} of $\varphi$ to $A$ is the feature map
    $Z\times A\to\R$, $(z,x)\mapsto\varphi_z(x)$; it is used with $A=\{|x|\le R_X\}$, which
    is assumption (A1). -/)]
def restrict (Φ : Feature X Z) (A : Set X) : Feature A Z where
  φ z x := Φ z x.1
  measurable := by
    have h : Function.uncurry (fun z (x : A) => Φ z x.1) =
        Function.uncurry Φ.φ ∘ Prod.map id Subtype.val := by
      ext ⟨z, x⟩; rfl
    rw [h]
    exact Φ.measurable.comp (measurable_id.prodMap measurable_subtype_coe)
  abs_le_one z x := Φ.abs_le_one z x.1

/-- Unfolding `Feature.restrict`. -/
@[simp] theorem restrict_apply (Φ : Feature X Z) (A : Set X) (z : Z) (x : A) :
    Φ.restrict A z x = Φ z x.1 := rfl

/-- The reparametrization of a feature map along a measurable map `e : Z' → Z` of hidden
parameters: `(Φ.comap e he) z' x = Φ (e z') x`.  Used to transport the tanh feature from the
sup-normed product `ℝ^m × ℝ` to the Euclidean `ℝ^{m+1} = WithLp 2 (ℝ^m × ℝ)`. -/
@[blueprint "def:feature-comap"
  (statement := /-- For a feature map $\varphi$ on $Z\times\calX$ and a measurable map
    $e\colon Z'\to Z$, the \emph{reparametrized} feature map on $Z'\times\calX$ is
    $(z',x)\mapsto\varphi_{e(z')}(x)$. It is used to identify the hidden-parameter space
    $\R^m\times\R$ of (A3) with the Euclidean space $\R^{m+1}$. -/)]
def comap (Φ : Feature X Z) {Z' : Type*} [MeasurableSpace Z'] (e : Z' → Z)
    (he : Measurable e) : Feature X Z' where
  φ z' x := Φ (e z') x
  measurable := by
    have h : Function.uncurry (fun z' x => Φ (e z') x) =
        Function.uncurry Φ.φ ∘ Prod.map e id := by
      ext ⟨z, x⟩; rfl
    rw [h]
    exact Φ.measurable.comp (he.prodMap measurable_id)
  abs_le_one z' x := Φ.abs_le_one (e z') x

/-- Unfolding `Feature.comap`. -/
@[simp] theorem comap_apply (Φ : Feature X Z) {Z' : Type*} [MeasurableSpace Z'] (e : Z' → Z)
    (he : Measurable e) (z' : Z') (x : X) : Φ.comap e he z' x = Φ (e z') x := rfl

end Feature

end LeanTends2Ridgelet
