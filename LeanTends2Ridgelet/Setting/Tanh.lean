import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature
import LeanTends2Ridgelet.ToMathlib.Tanh

/-!
# The tanh feature of the paper

Assumption (A3) of the paper: the hidden parameter is `z = (w, b) ∈ ℝ^m × ℝ` and the feature is
`φ_z(x) = tanh(wᵀx − b)`.  We package it as the `Feature` structure `tanhFeature m` on
`X = EuclideanSpace ℝ (Fin m)` and `Z = EuclideanSpace ℝ (Fin m) × ℝ`.

The Lipschitz bound `‖∇_z φ_z(x)‖ ≤ √(R_X² + 1)` of (A3) is a theorem of a later phase and is
not part of the definition.  The elementary facts on `Real.tanh` (continuity, `|tanh| ≤ 1`) are
in `LeanTends2Ridgelet.ToMathlib.Tanh`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory

/-- The tanh feature `φ_{(w,b)}(x) = tanh(⟪w, x⟫ − b)` of assumption (A3), on
`X = ℝ^m` and `Z = ℝ^m × ℝ`, as a `Feature`.  Joint continuity gives measurability, and
`|tanh| ≤ 1` gives the bound. -/
@[blueprint "def:tanh-feature"
  (statement := /-- (A3) Let $m\ge1$, $\calX=\R^m$ and $Z=\R^m\times\R$. The hidden parameter
    is $z=(w,b)$ and $\varphi_z(x):=\tanh(w^\top x-b)$. Then $|\varphi_z|\le1$ and
    $(z,x)\mapsto\varphi_z(x)$ is continuous, so $\varphi$ is a feature map in the sense of
    Definition~\ref{def:feature}. -/)]
noncomputable def tanhFeature (m : ℕ) :
    Feature (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) × ℝ) where
  φ z x := Real.tanh (inner ℝ z.1 x - z.2)
  measurable := by
    apply Continuous.measurable
    apply Real.continuous_tanh.comp
    exact ((continuous_fst.fst).inner continuous_snd).sub continuous_fst.snd
  abs_le_one z x := Real.abs_tanh_le_one _

/-- Unfolding `tanhFeature`: `tanhFeature m (w, b) x = tanh(⟪w, x⟫ − b)`. -/
@[simp] theorem tanhFeature_apply (m : ℕ) (z : EuclideanSpace ℝ (Fin m) × ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    tanhFeature m z x = Real.tanh (inner ℝ z.1 x - z.2) := rfl

/-! ### The tanh feature on the Euclidean `ℝ^{m+1} = WithLp 2 (ℝ^m × ℝ)` -/

/-- The tanh feature of (A3) with the hidden parameter `z = (w, b)` in the Euclidean space
`ℝ^{m+1} = WithLp 2 (ℝ^m × ℝ)` (the L² product, an inner product space; `tanhFeature m` lives
on the sup-normed product `ℝ^m × ℝ`): `tanhFeatureL2 m z x = tanh(⟪w, x⟫ − b)`. -/
@[blueprint "def:tanh-feature-l2"
  (statement := /-- (A3) with the Euclidean hidden-parameter space: the tanh feature
    $\varphi_{(w,b)}(x)=\tanh(w^\top x-b)$ of Definition~\ref{def:tanh-feature} with
    $z=(w,b)$ in $\R^{m+1}=\R^m\times\R$ carrying the Euclidean norm
    $|(w,b)|=\sqrt{|w|^2+b^2}$ (the reparametrization, Definition~\ref{def:feature-comap},
    along the identity $\R^{m+1}\to\R^m\times\R$). -/)]
noncomputable def tanhFeatureL2 (m : ℕ) :
    Feature (EuclideanSpace ℝ (Fin m)) (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
  (tanhFeature m).comap WithLp.ofLp (WithLp.measurable_ofLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))

/-- Unfolding `tanhFeatureL2`: `tanhFeatureL2 m (w, b) x = tanh(⟪w, x⟫ − b)`. -/
@[simp] theorem tanhFeatureL2_apply (m : ℕ) (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
    (x : EuclideanSpace ℝ (Fin m)) :
    tanhFeatureL2 m z x = Real.tanh (inner ℝ (WithLp.ofLp z).1 x - (WithLp.ofLp z).2) := rfl

end LeanTends2Ridgelet
