import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.IteratedFDerivComp

/-!
# The real hyperbolic tangent: continuity, derivatives and bounds

Elementary analytic facts on `Real.tanh` that Mathlib does not have (Mathlib defines `Real.tanh`
and proves `tanh_eq_sinh_div_cosh`, `abs_tanh_lt_one`, `tanh_sq_lt_one`, but has no continuity or
differentiability lemma):

* `continuous_tanh`, `differentiable_tanh`, `contDiff_tanh`: `tanh = sinh / cosh` with
  `cosh > 0`;
* `hasDerivAt_tanh`, `deriv_tanh`: `tanh' = 1 − tanh²`;
* `tanhPoly`, `iteratedDeriv_tanh`: `tanh⁽ⁿ⁾ = p_n(tanh)` for the polynomials `p_0 = X`,
  `p_{n+1} = p_n' · (1 − X²)`, hence every derivative of `tanh` is bounded
  (`exists_bound_iteratedDeriv_tanh`), the first one by `1` (`norm_iteratedDeriv_one_tanh_le`);
* `norm_iteratedFDeriv_tanh_comp_le`: the chain-rule bound
  `‖∇^n (tanh ∘ L)(z)‖ ≤ |tanh⁽ⁿ⁾(L z)| ‖L‖^n` for a continuous linear `L : G → ℝ`.

This material belongs upstream (Mathlib, `Mathlib/Analysis/SpecialFunctions/Trigonometric`).
-/

open scoped ContDiff

namespace Real

/-- `Real.tanh` is continuous (as the quotient `sinh / cosh` with `cosh > 0`). -/
theorem continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- `Real.tanh` is differentiable (as the quotient `sinh / cosh` with `cosh > 0`). -/
theorem differentiable_tanh : Differentiable ℝ Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.differentiable_sinh.div Real.differentiable_cosh fun x => (Real.cosh_pos x).ne'

/-- The bound `|tanh t| ≤ 1`. -/
theorem abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le

/-- `tanh` is `C^n` for every `n` (as the quotient `sinh / cosh` with `cosh > 0`). -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

/-- The derivative of `tanh`: `tanh' = 1 − tanh²`. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have heq : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
      1 - Real.tanh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp
  exact (hd.congr_deriv heq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh x)

/-- The derivative of `tanh` as a function: `deriv tanh = 1 − tanh²`. -/
theorem deriv_tanh : deriv Real.tanh = fun t => 1 - Real.tanh t ^ 2 :=
  funext fun t => (hasDerivAt_tanh t).deriv

/-- The polynomials `p_n` with `tanh⁽ⁿ⁾ = p_n(tanh)`: `p_0 = X` and
`p_{n+1} = p_n' · (1 − X²)`, from `tanh' = 1 − tanh²`. -/
noncomputable def tanhPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | n + 1 => Polynomial.derivative (tanhPoly n) * (1 - Polynomial.X ^ 2)

/-- The `n`-th derivative of `tanh` is the polynomial `tanhPoly n` evaluated at `tanh`. -/
theorem iteratedDeriv_tanh (n : ℕ) :
    iteratedDeriv n Real.tanh = fun t => (tanhPoly n).eval (Real.tanh t) := by
  induction n with
  | zero => ext t; simp [tanhPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have hd : HasDerivAt (fun t => (tanhPoly n).eval (Real.tanh t))
        ((tanhPoly n).derivative.eval (Real.tanh t) * (1 - Real.tanh t ^ 2)) t :=
      ((tanhPoly n).hasDerivAt (Real.tanh t)).comp t (hasDerivAt_tanh t)
    rw [hd.deriv]
    simp [tanhPoly]

/-- Every derivative of `tanh` is bounded: `|tanh⁽ⁿ⁾(t)| ≤ c_n := sup_{|s| ≤ 1} |p_n(s)|`. -/
theorem exists_bound_iteratedDeriv_tanh (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖iteratedDeriv n Real.tanh t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (tanhPoly n).continuous.continuousOn
  refine ⟨C, fun t => ?_⟩
  rw [iteratedDeriv_tanh]
  exact hC _ (abs_le.mp (abs_tanh_le_one t))

/-- The first derivative of `tanh` is bounded by one: `|tanh'| = 1 − tanh² ≤ 1`. -/
theorem norm_iteratedDeriv_one_tanh_le (t : ℝ) : ‖iteratedDeriv 1 Real.tanh t‖ ≤ 1 := by
  rw [iteratedDeriv_one, deriv_tanh, Real.norm_eq_abs]
  have := Real.tanh_sq_lt_one t
  rw [abs_le]
  constructor <;> nlinarith

/-- **Chain rule bound for `tanh`.** For a continuous linear map `L : G → ℝ`, the `n`-th
derivative of `tanh ∘ L` at `z` is bounded by `|tanh⁽ⁿ⁾(L z)| · ‖L‖^n`. -/
theorem norm_iteratedFDeriv_tanh_comp_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] ℝ) (n : ℕ) (z : G) :
    ‖iteratedFDeriv ℝ n (Real.tanh ∘ L) z‖ ≤ ‖iteratedDeriv n Real.tanh (L z)‖ * ‖L‖ ^ n := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact L.norm_iteratedFDeriv_comp_right_le (contDiff_tanh (n := ∞)) (mod_cast le_top) z

end Real
