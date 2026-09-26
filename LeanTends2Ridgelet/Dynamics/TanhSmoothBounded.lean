import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Tanh
import LeanTends2Ridgelet.Setting.Dynamics
import LeanTends2Ridgelet.ToMathlib.Tanh

/-!
# The tanh feature is smooth with bounded derivatives on a bounded input domain

The well-posedness theory of the mean-field Langevin dynamics uses the abstraction
`Feature.SmoothBounded` of assumptions (A1) and (A3): for every input `x` the map
`z ↦ φ_z(x)` is `C^∞` with derivatives of every order bounded uniformly in `x` and `z`.  This
file proves it for the tanh feature `φ_{(w,b)}(x) = tanh(⟪w, x⟫ − b)` of (A3), for inputs in
the closed ball `|x| ≤ R_X` of (A1).

Two points of the formalization:

* On all of `ℝ^m` the bound fails (`∇_w φ_{(w,b)}(x) = tanh'(⟪w, x⟫ − b) x` is unbounded in
  `x`), so the statement is for the restriction `Feature.restrict` of the feature to the ball.
* `Feature.SmoothBounded` is defined for an inner product space of hidden parameters, and the
  product `EuclideanSpace ℝ (Fin m) × ℝ` of `tanhFeature` carries the sup norm, not an inner
  product.  The paper's `Θ = ℝ^{m+1}` with its Euclidean norm is the L² product
  `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`; `tanhFeatureL2` is the tanh feature transported to
  it (`Feature.comap` along `WithLp.ofLp`), and the theorem is stated for it.  In the Euclidean
  norm the affine map `(w, b) ↦ ⟪w, x⟫ − b` is `⟪(x, −1), ·⟫` of norm exactly
  `√(|x|² + 1)`, which gives the paper's constants.

The proof: `tanh` is `C^∞` with `tanh⁽ⁿ⁾ = p_n(tanh)` for the polynomials `p_0 = X`,
`p_{n+1} = p_n' · (1 − X²)`, hence `|tanh⁽ⁿ⁾| ≤ sup_{[-1,1]} |p_n| =: c_n`, and the chain rule
for a continuous linear inner map `L` gives `‖∇^n (tanh ∘ L)‖ ≤ c_n ‖L‖^n` (the derivatives of
`tanh` and the chain-rule bound are in `LeanTends2Ridgelet.ToMathlib.Tanh`).  For the
sup-normed product the same argument gives the bound `c_n (|x| + 1)^n`
(`norm_iteratedFDeriv_tanhFeature_le`).
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ContDiff

/-! ### The tanh feature on the sup-normed product `ℝ^m × ℝ` -/

/-- The continuous linear map `(w, b) ↦ ⟪x, w⟫ − b` on `ℝ^m × ℝ`, so that
`tanhFeature m z x = tanh (affineMap x z)`. -/
noncomputable def affineMap {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ) -
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ

/-- Unfolding `affineMap`. -/
@[simp] theorem affineMap_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m) × ℝ) : affineMap x z = inner ℝ x z.1 - z.2 := by
  simp [affineMap]

/-- The tanh feature as the composition `tanh ∘ affineMap x`. -/
theorem tanhFeature_eq_comp (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    (fun z => tanhFeature m z x) = Real.tanh ∘ affineMap x := by
  ext z
  simp [real_inner_comm]

/-- The operator norm bound `‖affineMap x‖ ≤ ‖x‖ + 1` (the product `ℝ^m × ℝ` carries the sup
norm `‖(w, b)‖ = max ‖w‖ |b|`). -/
theorem norm_affineMap_le {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖affineMap x‖ ≤ ‖x‖ + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [affineMap_apply, Real.norm_eq_abs]
  calc |inner ℝ x z.1 - z.2| ≤ |inner ℝ x z.1| + |z.2| := abs_sub _ _
    _ ≤ ‖x‖ * ‖z.1‖ + ‖z.2‖ := by
      gcongr
      · exact abs_real_inner_le_norm x z.1
      · exact le_of_eq (Real.norm_eq_abs _).symm
    _ ≤ ‖x‖ * ‖z‖ + ‖z‖ := by
      gcongr
      · exact norm_fst_le z
      · exact norm_snd_le z
    _ = (‖x‖ + 1) * ‖z‖ := by ring

/-- For every input `x`, the tanh feature `z ↦ tanh(⟪w, x⟫ − b)` is `C^∞` on `ℝ^m × ℝ`. -/
theorem tanhFeature_contDiff (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ∞ fun z => tanhFeature m z x := by
  rw [tanhFeature_eq_comp]
  exact Real.contDiff_tanh.comp (affineMap x).contDiff

/-- The `n`-th derivative of `z ↦ tanh(⟪w, x⟫ − b)` on the sup-normed product `ℝ^m × ℝ` is
bounded by `|tanh⁽ⁿ⁾(⟪w, x⟫ − b)| · (‖x‖ + 1)^n`. -/
theorem norm_iteratedFDeriv_tanhFeature_le (m : ℕ) (n : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖iteratedFDeriv ℝ n (fun z => tanhFeature m z x) z‖ ≤
      ‖iteratedDeriv n Real.tanh (affineMap x z)‖ * (‖x‖ + 1) ^ n := by
  rw [tanhFeature_eq_comp]
  refine (Real.norm_iteratedFDeriv_tanh_comp_le (affineMap x) n z).trans ?_
  gcongr
  exact norm_affineMap_le x

/-- The continuous linear map `(w, b) ↦ ⟪x, w⟫ − b = ⟪(x, −1), (w, b)⟫` on the Euclidean
`ℝ^{m+1}`, so that `tanhFeatureL2 m z x = tanh (affineMapL2 x z)`. -/
noncomputable def affineMapL2 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 (x, -1))

/-- Unfolding `affineMapL2`. -/
@[simp] theorem affineMapL2_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    affineMapL2 x z = inner ℝ x (WithLp.ofLp z).1 - (WithLp.ofLp z).2 := by
  simp [affineMapL2, WithLp.prod_inner_apply, sub_eq_add_neg]

/-- The tanh feature on `ℝ^{m+1}` as the composition `tanh ∘ affineMapL2 x`. -/
theorem tanhFeatureL2_eq_comp (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    (fun z => tanhFeatureL2 m z x) = Real.tanh ∘ affineMapL2 x := by
  ext z
  simp [real_inner_comm]

/-- The operator norm of `(w, b) ↦ ⟪x, w⟫ − b` on the Euclidean `ℝ^{m+1}` is exactly
`‖(x, −1)‖ = √(‖x‖² + 1)`. -/
theorem norm_affineMapL2 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖affineMapL2 x‖ = Real.sqrt (‖x‖ ^ 2 + 1) := by
  rw [affineMapL2, innerSL_apply_norm, WithLp.prod_norm_eq_of_L2]
  simp

/-- The `n`-th derivative of `z ↦ tanh(⟪w, x⟫ − b)` on the Euclidean `ℝ^{m+1}` is bounded by
`|tanh⁽ⁿ⁾(⟪w, x⟫ − b)| · (‖x‖² + 1)^{n/2}`. -/
theorem norm_iteratedFDeriv_tanhFeatureL2_le (m : ℕ) (n : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ‖iteratedFDeriv ℝ n (fun z => tanhFeatureL2 m z x) z‖ ≤
      ‖iteratedDeriv n Real.tanh (affineMapL2 x z)‖ * Real.sqrt (‖x‖ ^ 2 + 1) ^ n := by
  rw [tanhFeatureL2_eq_comp, ← norm_affineMapL2]
  exact Real.norm_iteratedFDeriv_tanh_comp_le (affineMapL2 x) n z

/-- **The gradient bound of (A3).** For the tanh feature on the Euclidean `ℝ^{m+1}`,
`‖∇_z φ_z(x)‖ ≤ √(‖x‖² + 1)` for all `x` and `z`: the gradient is
`tanh'(⟪w, x⟫ − b) · (x, −1)` with `|tanh'| ≤ 1` and `‖(x, −1)‖ = √(‖x‖² + 1)`. -/
@[blueprint "lem:tanh-gradient-bound"
  (statement := /-- For the tanh feature (A3) with $z=(w,b)\in\R^{m+1}$ (Euclidean norm),
    $\|\nabla_z\varphi_z(x)\|\le\sqrt{|x|^2+1}$ for all $x\in\R^m$ and $z\in\R^{m+1}$.
    Indeed $\nabla_z\varphi_z(x)=\tanh'(w^\top x-b)\,(x,-1)$ with $0<\tanh'\le1$ and
    $|(x,-1)|=\sqrt{|x|^2+1}$. In particular, under (A1) the feature is Lipschitz in the
    hidden parameter with constant $\sqrt{R_X^2+1}$. -/)]
theorem norm_iteratedFDeriv_one_tanhFeatureL2_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ‖iteratedFDeriv ℝ 1 (fun z => tanhFeatureL2 m z x) z‖ ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
  /-- Step 1: the chain rule bound `‖∇_z φ_z(x)‖ ≤ |tanh'(⟪w, x⟫ − b)| · ‖(x, −1)‖`. -/
  refine (norm_iteratedFDeriv_tanhFeatureL2_le m 1 x z).trans ?_
  /-- Step 2: `|tanh'| = 1 − tanh² ≤ 1` and `‖(x, −1)‖ = √(‖x‖² + 1)`. -/
  rw [pow_one]
  calc ‖iteratedDeriv 1 Real.tanh (affineMapL2 x z)‖ * Real.sqrt (‖x‖ ^ 2 + 1)
      ≤ 1 * Real.sqrt (‖x‖ ^ 2 + 1) := by
        gcongr
        exact Real.norm_iteratedDeriv_one_tanh_le _
    _ = Real.sqrt (‖x‖ ^ 2 + 1) := one_mul _

/-- **The tanh feature is smooth with bounded derivatives on a bounded input domain.**  Under
(A1) (`|x| ≤ R_X`) and (A3) (tanh feature, hidden parameter in the Euclidean `ℝ^{m+1}`),
`z ↦ φ_z(x)` is `C^∞` and `sup_{|x| ≤ R_X, z} ‖∇_z^n φ_z(x)‖ ≤ ‖tanh⁽ⁿ⁾‖_∞ (R_X² + 1)^{n/2} < ∞`
for every `n`, so the restriction of the tanh feature to the closed ball of radius `R_X`
satisfies `Feature.SmoothBounded`. -/
@[blueprint "lem:tanh-smooth-bounded"
  (statement := /-- For the tanh feature (A3), with $z=(w,b)\in\R^{m+1}$ (Euclidean norm,
    Definition~\ref{def:tanh-feature-l2}), and inputs $|x|\le R_X$ (A1), the map
    $z\mapsto\varphi_z(x)$ is $C^\infty$ and, for every $n\ge0$,
    \[
      \sup_{|x|\le R_X,\ z}\|\nabla_z^n\varphi_z(x)\|
        \le\|\tanh^{(n)}\|_\infty\,(R_X^2+1)^{n/2}<\infty ,
    \]
    where $\|\tanh^{(n)}\|_\infty\le\sup_{|s|\le1}|p_n(s)|$ for the polynomials $p_0=X$,
    $p_{n+1}=p_n'\,(1-X^2)$ with $\tanh^{(n)}=p_n(\tanh)$. Hence the restriction of the tanh
    feature to $\{|x|\le R_X\}$ (Definition~\ref{def:feature-restrict}) is smooth with bounded
    derivatives in the sense of Definition~\ref{def:feature-smooth-bounded}. -/)]
theorem tanhFeatureL2_smoothBounded (m : ℕ) (R : ℝ) :
    ((tanhFeatureL2 m).restrict (Metric.closedBall 0 R)).SmoothBounded := by
  refine ⟨fun x => ?_, fun n => ?_⟩
  · /-- Step 1: smoothness. `z ↦ tanh(⟪w, x⟫ − b)` is the composition of the `C^∞` function
    `tanh` with the continuous linear map `(w, b) ↦ ⟪(x, −1), (w, b)⟫`. -/
    simp only [Feature.restrict_apply]
    rw [tanhFeatureL2_eq_comp]
    exact Real.contDiff_tanh.comp (affineMapL2 x.1).contDiff
  · /-- Step 2: the `n`-th derivative of `tanh` is bounded by a constant `c_n`
    (`tanh⁽ⁿ⁾ = p_n(tanh)` with `|tanh| ≤ 1`). -/
    obtain ⟨C, hC⟩ := Real.exists_bound_iteratedDeriv_tanh n
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    /-- Step 3: the chain rule for the linear map `(w, b) ↦ ⟪(x, −1), (w, b)⟫` of norm
    `√(‖x‖² + 1) ≤ √(R_X² + 1)` gives `‖∇_z^n φ_z(x)‖ ≤ c_n (R_X² + 1)^{n/2}`. -/
    refine ⟨C * Real.sqrt (R ^ 2 + 1) ^ n, fun x z => ?_⟩
    have hx : ‖x.1‖ ≤ R := by
      have := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hL : Real.sqrt (‖x.1‖ ^ 2 + 1) ≤ Real.sqrt (R ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x.1])
    simp only [Feature.restrict_apply]
    refine (norm_iteratedFDeriv_tanhFeatureL2_le m n x.1 z).trans ?_
    exact mul_le_mul (hC _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hL n) (by positivity) hC0

end LeanTends2Ridgelet
