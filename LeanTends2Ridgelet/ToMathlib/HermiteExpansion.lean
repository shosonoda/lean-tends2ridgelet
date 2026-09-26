import Mathlib
import Architect
import OperatorRidgelet.ToMathlib.HermiteGaussian

/-!
# The Hermite expansion in `L²(γ)` and the Mehler kernel identity

Let `γ = 𝒩(0,1)` be the standard Gaussian measure on `ℝ` and `He_n = Polynomial.hermiteR n` the
probabilists' Hermite polynomials (orthogonal in `L²(γ)` with `∫ He_m He_n dγ = n! δ_{mn}`,
`ProbabilityTheory.integral_gaussianReal_hermiteR_mul_hermiteR`). This file provides

* the correlated standard Gaussian pair `corrGaussian ρ` on `ℝ × ℝ` (the law of
  `(X, ρ X + √(1 − ρ²) Z)` for independent standard Gaussians `X, Z`), with both marginals `γ`;
* the Gaussian smoothing identity `∫ He_n(ρ x + √(1 − ρ²) z) dγ(z) = ρ^n He_n(x)`
  (`integral_gaussianReal_hermiteR_affine`) and its consequence
  `∫ He_m(x) He_n(y) d(corrGaussian ρ) = ρ^n n! δ_{mn}`
  (`integral_corrGaussian_hermiteR_mul_hermiteR`, `lem:hermite-correlated`);
* the completeness of the Hermite polynomials in `L²(γ)`
  (`ae_eq_zero_of_forall_integral_hermiteR_eq_zero`, `lem:hermite-complete`), through the
  vanishing of the characteristic function of the signed measure `g γ` and its injectivity
  `MeasureTheory.Measure.ext_of_charFun`;
* the Hermite Hilbert basis `hermiteBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 γ)` of the normalized
  polynomials `He_n / √n!` and the Parseval identity `‖g‖² = ∑ a_n(g)²`,
  `a_n(g) = ∫ g He_n dγ / √n!` (`hasSum_gaussianHermiteCoeff_sq'`, `lem:hermite-parseval`);
* the Mehler-type kernel identity `∫ f(x) g(y) d(corrGaussian ρ) = ∑ a_n(f) a_n(g) ρ^n` for
  `f, g ∈ L²(γ)` and `|ρ| ≤ 1` (`hasSum_gaussianHermiteCoeff_mul_corrGaussian`,
  `lem:hermite-kernel-general`).

This material belongs upstream (Mathlib, `Mathlib/Probability/Distributions/Gaussian` and
`Mathlib/RingTheory/Polynomial/Hermite`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Polynomial Real ENNReal InnerProductSpace Topology

noncomputable section

namespace Polynomial

/-! ### The derivative and the three-term recursion of the Hermite polynomials -/

/-- `He_{n+1}' = (n + 1) He_n`. -/
theorem derivative_hermiteR_succ (n : ℕ) :
    derivative (hermiteR (n + 1)) = C ((n : ℝ) + 1) * hermiteR n := by
  induction n with
  | zero => simp [hermiteR_succ]
  | succ n ih =>
    rw [hermiteR_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_mul,
      derivative_C, hermiteR_succ n]
    push_cast
    simp only [C_add, C_1]
    ring

/-- The three-term recursion `He_{n+2} = X He_{n+1} − (n + 1) He_n`. -/
theorem hermiteR_add_two (n : ℕ) :
    hermiteR (n + 2) = X * hermiteR (n + 1) - C ((n : ℝ) + 1) * hermiteR n := by
  rw [hermiteR_succ (n + 1), derivative_hermiteR_succ]

/-- `He_1 = X`. -/
theorem hermiteR_one : hermiteR 1 = X := by
  simp [hermiteR_succ]

end Polynomial

namespace ProbabilityTheory

open Polynomial

/-! ### Linearity helpers for Gaussian integrals of polynomials -/

/-- `∫ (a P)(y) dγ = a ∫ P(y) dγ`. -/
theorem integral_gaussianReal_eval_C_mul (a : ℝ) (P : ℝ[X]) :
    ∫ y, (C a * P).eval y ∂gaussianReal 0 1 = a * ∫ y, P.eval y ∂gaussianReal 0 1 := by
  simp only [eval_mul, eval_C]
  exact integral_const_mul a _

/-! ### The Gaussian smoothing identity for Hermite polynomials -/

/-- The Gaussian smoothing identity: for `ρ² + c² = 1`,
`∫ He_n(ρ x + c z) dγ(z) = ρ^n He_n(x)` (the Hermite polynomials diagonalize the
Ornstein–Uhlenbeck semigroup). Proved by the three-term recursion and Gaussian integration by
parts. -/
@[blueprint "lem:hermite-smoothing"
  (statement := /-- For $\rho^2+c^2=1$ and every $x\in\R$,
    $\int He_n(\rho x+cz)\,\gamma(\dd z)=\rho^nHe_n(x)$: the Hermite polynomials are the
    eigenfunctions of the Ornstein--Uhlenbeck semigroup. (Two-step induction with the recursion
    $He_{n+2}=XHe_{n+1}-(n+1)He_n$ and Gaussian integration by parts.) -/)]
theorem integral_gaussianReal_hermiteR_affine (n : ℕ) {ρ c : ℝ} (h : ρ ^ 2 + c ^ 2 = 1) (x : ℝ) :
    ∫ z, (hermiteR n).eval (ρ * x + c * z) ∂gaussianReal 0 1 = ρ ^ n * (hermiteR n).eval x := by
  -- the affine polynomial `A(z) = ρ x + c z`
  set A : ℝ[X] := C (ρ * x) + C c * X with hA
  have hevA : ∀ (P : ℝ[X]) (z : ℝ), (P.comp A).eval z = P.eval (ρ * x + c * z) := by
    intro P z
    simp [hA, eval_comp]
  have hint : ∀ P : ℝ[X],
      ∫ z, P.eval (ρ * x + c * z) ∂gaussianReal 0 1 = ∫ z, (P.comp A).eval z ∂gaussianReal 0 1 := by
    intro P
    exact integral_congr_ae (Eventually.of_forall fun z => (hevA P z).symm)
  -- two-step induction
  suffices H : ∀ n : ℕ,
      (∫ z, (hermiteR n).eval (ρ * x + c * z) ∂gaussianReal 0 1 = ρ ^ n * (hermiteR n).eval x) ∧
      (∫ z, (hermiteR (n + 1)).eval (ρ * x + c * z) ∂gaussianReal 0 1 =
        ρ ^ (n + 1) * (hermiteR (n + 1)).eval x) from (H n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [hermiteR_one]
    simp only [eval_X]
    have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_add (integrable_const _) (hid.const_mul c), integral_const_mul c,
      integral_id_gaussianReal]
    simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    /- Step: `He_{n+2}(A) = A He_{n+1}(A) − (n+1) He_n(A)`, and Gaussian integration by parts gives
    `∫ z He_{n+1}(A(z)) dγ = c (n+1) ∫ He_n(A(z)) dγ`. -/
    have hsplit : (hermiteR (n + 2)).comp A =
        C (ρ * x) * (hermiteR (n + 1)).comp A + C c * (X * (hermiteR (n + 1)).comp A) -
          C ((n : ℝ) + 1) * (hermiteR n).comp A := by
      rw [hermiteR_add_two, sub_comp, mul_comp, X_comp, C_mul_comp, hA]
      ring
    have hibp : ∫ z, (X * (hermiteR (n + 1)).comp A).eval z ∂gaussianReal 0 1 =
        c * ((n : ℝ) + 1) * ∫ z, ((hermiteR n).comp A).eval z ∂gaussianReal 0 1 := by
      rw [integral_gaussianReal_ibp_real, derivative_comp, derivative_hermiteR_succ, C_mul_comp,
        hA]
      simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_add, mul_one,
        zero_mul]
      rw [← mul_assoc, ← C_mul, integral_gaussianReal_eval_C_mul]
    have h1 := ih.1
    have h2 := ih.2
    rw [hint] at h1 h2 ⊢
    rw [hsplit, integral_gaussianReal_eval_sub, integral_gaussianReal_eval_add,
      integral_gaussianReal_eval_C_mul, integral_gaussianReal_eval_C_mul,
      integral_gaussianReal_eval_C_mul, hibp, h1, h2, hermiteR_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    linear_combination ((↑n + 1) * ρ ^ n * (hermiteR n).eval x) * h

/-! ### Square integrability against the Gaussian -/

/-- Hölder's triple `1/2 + 1/2 = 1`, for products of two `L²` functions. -/
instance instHolderTripleTwoTwoOne : ENNReal.HolderTriple 2 2 1 where
  inv_add_inv_eq_inv := by rw [ENNReal.inv_two_add_inv_two, inv_one]

/-- Polynomials are square integrable against the standard Gaussian. -/
theorem memLp_two_gaussianReal_eval (P : ℝ[X]) :
    MemLp (fun y : ℝ => P.eval y) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := integrable_gaussianReal_eval (P ^ 2)
  simpa only [eval_pow] using h

/-- `e^{a|y|}` is square integrable against the standard Gaussian. -/
theorem memLp_two_gaussianReal_rexp_abs (a : ℝ) :
    MemLp (fun y : ℝ => Real.exp (a * |y|)) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine ((integrable_gaussianReal_rexp (2 * a)).add
    (integrable_gaussianReal_rexp (-(2 * a)))).mono' (by fun_prop) ?_
  filter_upwards with y
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_nat_mul]
  have h1 : (2 : ℕ) * (a * |y|) ≤ |2 * a * y| := by
    push_cast
    rw [abs_mul (2 * a), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
  calc Real.exp ((2 : ℕ) * (a * |y|)) ≤ Real.exp |2 * a * y| := Real.exp_le_exp.2 h1
    _ ≤ Real.exp (2 * a * y) + Real.exp (-(2 * a * y)) := Real.exp_abs_le _
    _ = Real.exp (2 * a * y) + Real.exp (-(2 * a) * y) := by ring_nf

/-! ### The correlated standard Gaussian pair -/

/-- The affine map `(x, z) ↦ (x, ρ x + √(1 − ρ²) z)`. -/
def corrGaussianMap (ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)

theorem measurable_corrGaussianMap (ρ : ℝ) : Measurable (corrGaussianMap ρ) := by
  unfold corrGaussianMap
  fun_prop

/-- The law of a pair `(X, Y)` of standard Gaussians with correlation `ρ ∈ [-1, 1]`, realized as
`Y = ρ X + √(1 − ρ²) Z` with `X, Z` independent standard Gaussians. -/
@[blueprint "def:corr-gaussian"
  (statement := /-- For $\rho\in[-1,1]$, the law of $(X,\rho X+\sqrt{1-\rho^2}Z)$ with $X,Z$
    independent standard Gaussians: the standard Gaussian pair with correlation $\rho$. -/)]
def corrGaussian (ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (corrGaussianMap ρ)

instance isProbabilityMeasure_corrGaussian (ρ : ℝ) : IsProbabilityMeasure (corrGaussian ρ) :=
  Measure.isProbabilityMeasure_map (measurable_corrGaussianMap ρ).aemeasurable

/-- The first marginal of `corrGaussian ρ` is the standard Gaussian. -/
@[blueprint "lem:corr-gaussian-marginals"
  (statement := /-- Both marginals of the correlated standard Gaussian pair are $\gamma$. -/)]
theorem corrGaussian_map_fst (ρ : ℝ) : (corrGaussian ρ).map Prod.fst = gaussianReal 0 1 := by
  rw [corrGaussian, Measure.map_map measurable_fst (measurable_corrGaussianMap ρ)]
  have : (Prod.fst ∘ corrGaussianMap ρ) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod]
  simp

/-- The second marginal of `corrGaussian ρ` is the standard Gaussian (for `|ρ| ≤ 1`). -/
theorem corrGaussian_map_snd {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (corrGaussian ρ).map Prod.snd = gaussianReal 0 1 := by
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by
    have := (sq_le_one_iff_abs_le_one ρ).2 hρ
    linarith
  rw [corrGaussian, Measure.map_map measurable_snd (measurable_corrGaussianMap ρ)]
  have : (Prod.snd ∘ corrGaussianMap ρ) = (fun q : ℝ × ℝ => q.1 + q.2) ∘
      Prod.map (fun x : ℝ => ρ * x) (fun z : ℝ => √(1 - ρ ^ 2) * z) :=
    rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_mul]
  change (gaussianReal _ _) ∗ (gaussianReal _ _) = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    push_cast
    simp [Real.sq_sqrt hρ2]

/-- The measure-preserving first projection. -/
theorem measurePreserving_fst_corrGaussian (ρ : ℝ) :
    MeasurePreserving Prod.fst (corrGaussian ρ) (gaussianReal 0 1) :=
  ⟨measurable_fst, corrGaussian_map_fst ρ⟩

/-- The measure-preserving second projection. -/
theorem measurePreserving_snd_corrGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    MeasurePreserving Prod.snd (corrGaussian ρ) (gaussianReal 0 1) :=
  ⟨measurable_snd, corrGaussian_map_snd hρ⟩

/-- Integrals against `corrGaussian ρ` as iterated Gaussian integrals. -/
theorem integral_corrGaussian {ρ : ℝ} {F : ℝ × ℝ → ℝ} (hF : Integrable F (corrGaussian ρ)) :
    ∫ p, F p ∂corrGaussian ρ =
      ∫ x, ∫ z, F (x, ρ * x + √(1 - ρ ^ 2) * z) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hF' : Integrable F (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (corrGaussianMap ρ)) :=
    hF
  have hint : Integrable (fun p : ℝ × ℝ => F (corrGaussianMap ρ p))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_map_measure hF'.aestronglyMeasurable
      (measurable_corrGaussianMap ρ).aemeasurable).1 hF'
  rw [corrGaussian, integral_map (measurable_corrGaussianMap ρ).aemeasurable
    hF'.aestronglyMeasurable, integral_prod _ hint]
  rfl

/-- `f ∈ L²(γ)` gives `f ∘ fst ∈ L²(corrGaussian ρ)`. -/
theorem memLp_comp_fst_corrGaussian (ρ : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    MemLp (fun p : ℝ × ℝ => f p.1) 2 (corrGaussian ρ) := by
  have hf' : MemLp f 2 ((corrGaussian ρ).map Prod.fst) := by rwa [corrGaussian_map_fst]
  exact (memLp_map_measure_iff hf'.aestronglyMeasurable measurable_fst.aemeasurable).1 hf'

/-- `g ∈ L²(γ)` gives `g ∘ snd ∈ L²(corrGaussian ρ)` (for `|ρ| ≤ 1`). -/
theorem memLp_comp_snd_corrGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1)) :
    MemLp (fun p : ℝ × ℝ => g p.2) 2 (corrGaussian ρ) := by
  have hg' : MemLp g 2 ((corrGaussian ρ).map Prod.snd) := by rwa [corrGaussian_map_snd hρ]
  exact (memLp_map_measure_iff hg'.aestronglyMeasurable measurable_snd.aemeasurable).1 hg'

/-- `f(x) g(y)` is integrable against `corrGaussian ρ` for `f, g ∈ L²(γ)`. -/
theorem integrable_mul_corrGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (corrGaussian ρ) :=
  (memLp_comp_fst_corrGaussian ρ hf).integrable_mul (memLp_comp_snd_corrGaussian hρ hg)

/-- **`lem:hermite-correlated`.** `∫ He_m(x) He_n(y) d(corrGaussian ρ) = ρ^n n! δ_{mn}`. -/
@[blueprint "lem:hermite-correlated"
  (statement := /-- For $|\rho|\le1$ and standard Gaussians $(X,Y)$ with correlation $\rho$,
    $\E[He_m(X)He_n(Y)]=\rho^n\,n!\,\delta_{mn}$. (Proof: $\E[He_n(\rho x+\sqrt{1-\rho^2}Z)]
    =\rho^nHe_n(x)$ by the three-term recursion and Gaussian integration by parts, then
    orthogonality.) -/)]
theorem integral_corrGaussian_hermiteR_mul_hermiteR {ρ : ℝ} (hρ : |ρ| ≤ 1) (m n : ℕ) :
    ∫ p, (hermiteR m).eval p.1 * (hermiteR n).eval p.2 ∂corrGaussian ρ =
      if m = n then ρ ^ n * (n.factorial : ℝ) else 0 := by
  have hc : ρ ^ 2 + (√(1 - ρ ^ 2)) ^ 2 = 1 := by
    have := (sq_le_one_iff_abs_le_one ρ).2 hρ
    rw [Real.sq_sqrt (by linarith)]
    ring
  rw [integral_corrGaussian (integrable_mul_corrGaussian hρ (memLp_two_gaussianReal_eval _)
    (memLp_two_gaussianReal_eval _))]
  simp only [integral_const_mul, integral_gaussianReal_hermiteR_affine n hc]
  simp_rw [mul_left_comm _ (ρ ^ n), integral_const_mul,
    integral_gaussianReal_hermiteR_mul_hermiteR]
  split_ifs <;> simp

/-! ### Completeness of the Hermite polynomials in `L²(γ)` -/

/-- A function of `L²(γ)` orthogonal to every Hermite polynomial is orthogonal to every
polynomial (the Hermite polynomials span the polynomials, by induction on the degree). -/
theorem integral_mul_eval_eq_zero_of_forall_hermiteR {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1))
    (h : ∀ n, ∫ y, g y * (hermiteR n).eval y ∂gaussianReal 0 1 = 0) (P : ℝ[X]) :
    ∫ y, g y * P.eval y ∂gaussianReal 0 1 = 0 := by
  have hint : ∀ Q : ℝ[X], Integrable (fun y => g y * Q.eval y) (gaussianReal 0 1) := fun Q =>
    hg.integrable_mul (memLp_two_gaussianReal_eval Q)
  suffices H : ∀ N : ℕ, ∀ Q : ℝ[X], Q.degree < N →
      ∫ y, g y * Q.eval y ∂gaussianReal 0 1 = 0 from
    H (P.natDegree + 1) P (by
      calc P.degree ≤ P.natDegree := degree_le_natDegree
        _ < ((P.natDegree + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self _)
  intro N
  induction N with
  | zero =>
    intro Q hQ
    have hQ0 : Q = 0 := by
      ext m
      simpa using (degree_lt_iff_coeff_zero Q 0).1 hQ m (Nat.zero_le m)
    simp [hQ0]
  | succ N ih =>
    intro Q hQ
    /- Step: subtract the top Hermite component `Q(N) He_N`; the remainder has degree `< N`. -/
    obtain ⟨R, hR⟩ : ∃ R : ℝ[X], R = Q - C (Q.coeff N) * hermiteR N := ⟨_, rfl⟩
    have hRdeg : R.degree < N := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [hR, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hm with hm | hm
      · subst hm
        have h1 : (hermiteR N).coeff N = 1 := by
          have := (monic_hermiteR N).coeff_natDegree
          rwa [natDegree_hermiteR] at this
        rw [h1]; ring
      · have h1 : Q.coeff m = 0 := (degree_lt_iff_coeff_zero Q (N + 1)).1 hQ m hm
        have h2 : (hermiteR N).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_hermiteR]; exact hm)
        rw [h1, h2]; ring
    have hsplit : (fun y => g y * Q.eval y) =
        fun y => g y * R.eval y + Q.coeff N * (g y * (hermiteR N).eval y) := by
      funext y
      rw [hR]
      simp only [eval_sub, eval_mul, eval_C]
      ring
    rw [hsplit, integral_add (hint R) ((hint _).const_mul _), integral_const_mul, ih R hRdeg,
      h N]
    ring

/-- A function of `L²(γ)` orthogonal to every Hermite polynomial has vanishing moments. -/
theorem integral_mul_pow_eq_zero_of_forall_hermiteR {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1))
    (h : ∀ n, ∫ y, g y * (hermiteR n).eval y ∂gaussianReal 0 1 = 0) (k : ℕ) :
    ∫ y, g y * y ^ k ∂gaussianReal 0 1 = 0 := by
  simpa only [eval_pow, eval_X] using integral_mul_eval_eq_zero_of_forall_hermiteR hg h (X ^ k)

/-- A function of `L²(γ)` orthogonal to every Hermite polynomial has vanishing Fourier
transform against `γ`: `∫ g(y) e^{i t y} dγ(y) = 0` (expand the exponential in its power series
and use dominated convergence with the bound `|g(y)| e^{|t| |y|}`). -/
theorem integral_mul_cexp_eq_zero_of_forall_hermiteR {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1))
    (h : ∀ n, ∫ y, g y * (hermiteR n).eval y ∂gaussianReal 0 1 = 0) (t : ℝ) :
    ∫ y, (g y : ℂ) * Complex.exp (t * y * Complex.I) ∂gaussianReal 0 1 = 0 := by
  have hmom : ∀ k : ℕ, Integrable (fun y => g y * y ^ k) (gaussianReal 0 1) := fun k =>
    (hg.integrable_mul (memLp_two_gaussianReal_eval (X ^ k))).congr
      (Eventually.of_forall fun y => by simp [eval_pow])
  -- the partial sums of the exponential series, times `g`
  set F : ℕ → ℝ → ℂ := fun N y => ∑ k ∈ Finset.range N,
    ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * ((g y * y ^ k : ℝ) : ℂ) with hF
  have hFeq : ∀ N y, F N y = (g y : ℂ) *
      ∑ k ∈ Finset.range N, ((t : ℂ) * y * Complex.I) ^ k / (k.factorial : ℂ) := by
    intro N y
    rw [hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hFI : ∀ N, Integrable (F N) (gaussianReal 0 1) := fun N =>
    integrable_finsetSum _ fun k _ => (hmom k).ofReal.const_mul _
  /- Step: every partial sum has integral zero, by the vanishing of the moments. -/
  have hFint : ∀ N, ∫ y, F N y ∂gaussianReal 0 1 = 0 := by
    intro N
    simp only [hF]
    rw [integral_finsetSum _ fun k _ => (hmom k).ofReal.const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, integral_complex_ofReal,
      integral_mul_pow_eq_zero_of_forall_hermiteR hg h k]
    simp
  /- Step: dominated convergence with the bound `|g(y)| e^{|t||y|}`. -/
  have hlim : Tendsto (fun N => ∫ y, F N y ∂gaussianReal 0 1) atTop
      (𝓝 (∫ y, (g y : ℂ) * Complex.exp (t * y * Complex.I) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖g y‖ * Real.exp (|t| * |y|)) (fun N => (hFI N).aestronglyMeasurable) ?_ ?_ ?_
    · exact hg.norm.integrable_mul (memLp_two_gaussianReal_rexp_abs |t|)
    · intro N
      filter_upwards with y
      rw [hFeq, norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hx : ‖(t : ℂ) * y * Complex.I‖ = |t| * |y| := by
        simp
      calc ‖∑ k ∈ Finset.range N, ((t : ℂ) * y * Complex.I) ^ k / (k.factorial : ℂ)‖
          ≤ ∑ k ∈ Finset.range N, ‖(t : ℂ) * y * Complex.I‖ ^ k / (k.factorial : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_div, norm_pow]
            simp
        _ ≤ Real.exp ‖(t : ℂ) * y * Complex.I‖ := Real.sum_le_exp_of_nonneg (norm_nonneg _) N
        _ = Real.exp (|t| * |y|) := by rw [hx]
    · filter_upwards with y
      simp only [hFeq]
      have hexp := (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * y * Complex.I)).tendsto_sum_nat
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      exact hexp.const_mul _
  simp only [hFint] at hlim
  exact (tendsto_const_nhds_iff.1 hlim).symm

/-- **`lem:hermite-complete`, completeness of the Hermite polynomials in `L²(γ)`.** If `g ∈ L²(γ)`
satisfies `∫ g He_n dγ = 0` for every `n`, then `g = 0` a.e. (The signed measure `g γ` has
vanishing characteristic function, so its positive and negative parts coincide.) -/
@[blueprint "lem:hermite-complete"
  (statement := /-- If $g\in L^2(\gamma)$ and $\int gHe_n\,\dd\gamma=0$ for all $n\ge0$, then
    $g=0$ $\gamma$-a.e.: the Hermite polynomials are complete in $L^2(\gamma)$. (Every monomial is
    a combination of Hermite polynomials, so all moments of $g\gamma$ vanish; by dominated
    convergence its Fourier transform vanishes, and the positive and negative parts of $g\gamma$
    have the same characteristic function, hence coincide.) -/)]
theorem ae_eq_zero_of_forall_integral_hermiteR_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1))
    (h : ∀ n, ∫ y, g y * (hermiteR n).eval y ∂gaussianReal 0 1 = 0) :
    g =ᵐ[gaussianReal 0 1] 0 := by
  have hg1 : Integrable g (gaussianReal 0 1) := hg.integrable one_le_two
  have hgp : AEMeasurable (fun y => ENNReal.ofReal (g y)) (gaussianReal 0 1) :=
    hg1.1.aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun y => ENNReal.ofReal (-g y)) (gaussianReal 0 1) :=
    hg1.1.aemeasurable.neg.ennreal_ofReal
  /- Step: the positive and negative parts `g⁺ γ`, `g⁻ γ` of the signed measure `g γ`. -/
  set μp : Measure ℝ := (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (g y) with hμp
  set μm : Measure ℝ := (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (-g y) with hμm
  haveI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hg1.2
  haveI : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hg1.neg.2
  /- Step: their characteristic functions coincide, since `∫ g e^{ity} dγ = 0`. -/
  have hchar : charFun μp = charFun μm := by
    funext t
    have hE : MemLp (fun y : ℝ => Complex.exp (t * y * Complex.I)) ∞ (gaussianReal 0 1) :=
      memLp_top_of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
        rw [Complex.norm_exp]
        simp)
    rw [charFun_apply_real, charFun_apply_real, hμp, hμm,
      integral_withDensity_eq_integral_toReal_smul₀ hgp
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hgm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal']
    have hi1 : Integrable (fun y : ℝ => max (g y) 0 • Complex.exp (t * y * Complex.I))
        (gaussianReal 0 1) := hg1.pos_part.smul_of_top_left hE
    have hi2 : Integrable (fun y : ℝ => max (-g y) 0 • Complex.exp (t * y * Complex.I))
        (gaussianReal 0 1) := hg1.neg_part.smul_of_top_left hE
    rw [← sub_eq_zero, ← integral_sub hi1 hi2]
    rw [← integral_mul_cexp_eq_zero_of_forall_hermiteR hg h t]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← sub_smul, Complex.real_smul]
    congr 2
    rcases le_or_gt 0 (g y) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0.le, max_eq_left (by linarith)]; ring
  /- Step: injectivity of the characteristic function gives `g⁺ = g⁻` a.e., hence `g = 0`. -/
  have hμ : μp = μm := Measure.ext_of_charFun hchar
  have hae := (withDensity_eq_iff_of_sigmaFinite hgp hgm).1 hμ
  filter_upwards [hae] with y hy
  have := congrArg ENNReal.toReal hy
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at this
  simp only [Pi.zero_apply]
  rcases le_or_gt 0 (g y) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith)] at this; linarith
  · rw [max_eq_right h0.le, max_eq_left (by linarith)] at this; linarith

/-! ### The Hermite Hilbert basis of `L²(γ)` and Parseval's identity -/

/-- The normalized Hermite polynomial `He_n / √n!`. -/
def normalizedHermiteR (n : ℕ) (y : ℝ) : ℝ :=
  (hermiteR n).eval y / √(n.factorial : ℝ)

theorem memLp_two_normalizedHermiteR (n : ℕ) :
    MemLp (normalizedHermiteR n) 2 (gaussianReal 0 1) :=
  ((memLp_two_gaussianReal_eval (hermiteR n)).const_mul (√(n.factorial : ℝ))⁻¹).ae_eq
    (Eventually.of_forall fun y => by simp only [normalizedHermiteR, div_eq_inv_mul])

/-- The normalized Hermite polynomials as elements of `L²(γ)`. -/
def hermiteLp (n : ℕ) : Lp ℝ 2 (gaussianReal 0 1) :=
  (memLp_two_normalizedHermiteR n).toLp _

theorem coeFn_hermiteLp (n : ℕ) : hermiteLp n =ᵐ[gaussianReal 0 1] normalizedHermiteR n :=
  MemLp.coeFn_toLp _

/-- The Hermite coefficient `a_n(f) = ∫ f He_n dγ / √n!` of a function. -/
@[blueprint "def:gaussian-hermite-coeff"
  (statement := /-- $a_n(f):=\frac1{\sqrt{n!}}\int f\,He_n\,\dd\gamma$, the coefficient of
    $f\in L^2(\gamma)$ on the normalized Hermite polynomial $He_n/\sqrt{n!}$. -/)]
def gaussianHermiteCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ y, f y * (hermiteR n).eval y ∂gaussianReal 0 1) / √(n.factorial : ℝ)

theorem gaussianHermiteCoeff_congr {f g : ℝ → ℝ} (h : f =ᵐ[gaussianReal 0 1] g) (n : ℕ) :
    gaussianHermiteCoeff f n = gaussianHermiteCoeff g n := by
  unfold gaussianHermiteCoeff
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- `⟪He_n/√n!, f⟫_{L²(γ)} = a_n(f)`. -/
theorem inner_hermiteLp (f : Lp ℝ 2 (gaussianReal 0 1)) (n : ℕ) :
    ⟪hermiteLp n, f⟫_ℝ = gaussianHermiteCoeff f n := by
  rw [L2.inner_def, gaussianHermiteCoeff, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hermiteLp n] with y hy
  rw [hy, Real.inner_apply, normalizedHermiteR]
  ring

/-- The normalized Hermite polynomials are orthonormal in `L²(γ)`. -/
theorem orthonormal_hermiteLp : Orthonormal ℝ hermiteLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have : ∫ a, ⟪hermiteLp m a, hermiteLp n a⟫_ℝ ∂gaussianReal 0 1 =
      (∫ a, (hermiteR m).eval a * (hermiteR n).eval a ∂gaussianReal 0 1) /
        (√(m.factorial : ℝ) * √(n.factorial : ℝ)) := by
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hermiteLp m, coeFn_hermiteLp n] with a hm hn
    rw [hm, hn, Real.inner_apply, normalizedHermiteR, normalizedHermiteR, div_mul_div_comm]
  rw [this, integral_gaussianReal_hermiteR_mul_hermiteR]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt (by positivity), div_self (by positivity)]
  · simp

/-- **Completeness**: the orthogonal complement of the span of the Hermite polynomials in
`L²(γ)` is trivial. -/
theorem orthogonal_span_range_hermiteLp :
    (Submodule.span ℝ (Set.range hermiteLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have h : ∀ n, ∫ y, f y * (hermiteR n).eval y ∂gaussianReal 0 1 = 0 := by
    intro n
    have h1 : ⟪hermiteLp n, f⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self n)) hf
    rw [inner_hermiteLp, gaussianHermiteCoeff] at h1
    rcases div_eq_zero_iff.1 h1 with h1 | h1
    · exact h1
    · exact absurd h1 (by positivity)
  exact Lp.eq_zero_iff_ae_eq_zero.2
    (ae_eq_zero_of_forall_integral_hermiteR_eq_zero (Lp.memLp f) h)

/-- **The Hermite Hilbert basis.** The normalized Hermite polynomials `He_n / √n!` form a Hilbert
basis of `L²(γ)`. -/
@[blueprint "def:hermite-basis"
  (statement := /-- The normalized Hermite polynomials $He_n/\sqrt{n!}$, $n\ge0$, form an
    orthonormal basis of $L^2(\gamma)$ (orthogonality and completeness). -/)]
def hermiteBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 1)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteLp orthogonal_span_range_hermiteLp

@[simp]
theorem coe_hermiteBasis : ⇑hermiteBasis = hermiteLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem inner_hermiteBasis (f : Lp ℝ 2 (gaussianReal 0 1)) (n : ℕ) :
    ⟪hermiteBasis n, f⟫_ℝ = gaussianHermiteCoeff f n := by
  rw [coe_hermiteBasis, inner_hermiteLp]

/-- Parseval's identity in `L²(γ)`: `‖f‖² = ∑ a_n(f)²`. -/
theorem hasSum_gaussianHermiteCoeff_sq (f : Lp ℝ 2 (gaussianReal 0 1)) :
    HasSum (fun n => gaussianHermiteCoeff f n ^ 2) (‖f‖ ^ 2) := by
  have h := hermiteBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  have hfun : (fun n => ⟪f, hermiteBasis n⟫_ℝ * ⟪hermiteBasis n, f⟫_ℝ) =
      fun n => gaussianHermiteCoeff f n ^ 2 := by
    funext n
    rw [inner_hermiteBasis, real_inner_comm, inner_hermiteBasis]
    ring
  rw [hfun] at h
  exact h

/-- **`lem:hermite-parseval`.** Parseval's identity for a function `f ∈ L²(γ)`:
`∫ f² dγ = ∑ a_n(f)²`. -/
@[blueprint "lem:hermite-parseval"
  (statement := /-- For $f\in L^2(\gamma)$, $\|f\|_{L^2(\gamma)}^2=\sum_{n\ge0}a_n(f)^2$, the
    series converging. -/)]
theorem hasSum_gaussianHermiteCoeff_sq' {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    HasSum (fun n => gaussianHermiteCoeff f n ^ 2) (∫ y, f y ^ 2 ∂gaussianReal 0 1) := by
  have h := hasSum_gaussianHermiteCoeff_sq (hf.toLp f)
  have hcoef : ∀ n, gaussianHermiteCoeff (hf.toLp f) n = gaussianHermiteCoeff f n := fun n =>
    gaussianHermiteCoeff_congr hf.coeFn_toLp n
  simp only [hcoef] at h
  convert h using 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, Real.inner_apply, sq]

/-! ### The Mehler-type kernel identity -/

section Mehler

variable {ρ : ℝ}

/-- The inner product in `L²(corrGaussian ρ)` of `F ∘ fst` and `G ∘ snd`. -/
theorem inner_compMeasurePreserving_corrGaussian (hρ : |ρ| ≤ 1)
    (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    ⟪Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_corrGaussian ρ) F,
      Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_corrGaussian hρ) G⟫_ℝ =
      ∫ p, F p.1 * G p.2 ∂corrGaussian ρ := by
  rw [L2.inner_def]
  have h1 : (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_corrGaussian ρ) F :
      ℝ × ℝ → ℝ) =ᵐ[corrGaussian ρ] F ∘ Prod.fst :=
    Lp.coeFn_compMeasurePreserving F _
  have h2 : (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_corrGaussian hρ) G :
      ℝ × ℝ → ℝ) =ᵐ[corrGaussian ρ] G ∘ Prod.snd :=
    Lp.coeFn_compMeasurePreserving G _
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2, Real.inner_apply]
  rfl

/-- `⟪He_m ∘ fst / √m!, He_n ∘ snd / √n!⟫_{L²(corrGaussian ρ)} = ρ^n δ_{mn}`. -/
theorem integral_corrGaussian_hermiteBasis_mul (hρ : |ρ| ≤ 1) (m n : ℕ) :
    ∫ p, hermiteBasis m p.1 * hermiteBasis n p.2 ∂corrGaussian ρ = if m = n then ρ ^ n else 0 := by
  have hm : (fun p : ℝ × ℝ => hermiteBasis m p.1) =ᵐ[corrGaussian ρ]
      fun p => normalizedHermiteR m p.1 := by
    rw [coe_hermiteBasis]
    exact (measurePreserving_fst_corrGaussian ρ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_hermiteLp m)
  have hn : (fun p : ℝ × ℝ => hermiteBasis n p.2) =ᵐ[corrGaussian ρ]
      fun p => normalizedHermiteR n p.2 := by
    rw [coe_hermiteBasis]
    exact (measurePreserving_snd_corrGaussian hρ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_hermiteLp n)
  have : ∫ p, hermiteBasis m p.1 * hermiteBasis n p.2 ∂corrGaussian ρ =
      (∫ p, (hermiteR m).eval p.1 * (hermiteR n).eval p.2 ∂corrGaussian ρ) /
        (√(m.factorial : ℝ) * √(n.factorial : ℝ)) := by
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hm, hn] with p hpm hpn
    rw [hpm, hpn, normalizedHermiteR, normalizedHermiteR, div_mul_div_comm]
  rw [this, integral_corrGaussian_hermiteR_mul_hermiteR hρ]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt (by positivity), mul_div_assoc, div_self (by positivity), mul_one]
  · simp

/-- **The Mehler-type kernel identity in `L²(γ)`.** For `F, G ∈ L²(γ)` and `|ρ| ≤ 1`,
`∫ F(x) G(y) d(corrGaussian ρ) = ∑ ⟪He_n/√n!, F⟫ ⟪He_n/√n!, G⟫ ρ^n`. -/
@[blueprint "lem:hermite-kernel-general-Lp"
  (statement := /-- For $F,G\in L^2(\gamma)$ and $|\rho|\le1$,
    $\E[F(X)G(Y)]=\sum_{n\ge0}\langle He_n/\sqrt{n!},F\rangle\langle He_n/\sqrt{n!},G\rangle\rho^n$.
    (Expand $F$ and $G$ in the Hermite basis, use $\E[He_m(X)He_n(Y)]=\rho^n\,n!\,\delta_{mn}$
    and the continuity of $(F,G)\mapsto\E[F(X)G(Y)]$ on $L^2(\gamma)\times L^2(\gamma)$.) -/)]
theorem hasSum_inner_hermiteBasis_mul_corrGaussian (hρ : |ρ| ≤ 1)
    (F G : Lp ℝ 2 (gaussianReal 0 1)) :
    HasSum (fun n => ⟪hermiteBasis n, F⟫_ℝ * ⟪hermiteBasis n, G⟫_ℝ * ρ ^ n)
      (∫ p, F p.1 * G p.2 ∂corrGaussian ρ) := by
  set Φ₁ : Lp ℝ 2 (gaussianReal 0 1) →ₗᵢ[ℝ] Lp ℝ 2 (corrGaussian ρ) :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_corrGaussian ρ) with hΦ₁
  set Φ₂ : Lp ℝ 2 (gaussianReal 0 1) →ₗᵢ[ℝ] Lp ℝ 2 (corrGaussian ρ) :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_corrGaussian hρ) with hΦ₂
  have hB : ∀ U V : Lp ℝ 2 (gaussianReal 0 1),
      ⟪Φ₁ U, Φ₂ V⟫_ℝ = ∫ p, U p.1 * V p.2 ∂corrGaussian ρ := fun U V =>
    inner_compMeasurePreserving_corrGaussian hρ U V
  /- Step: expand `G` in the Hermite basis inside `⟪Φ₁ (b m), Φ₂ G⟫`. -/
  have hrow : ∀ m, ⟪Φ₁ (hermiteBasis m), Φ₂ G⟫_ℝ = ⟪hermiteBasis m, G⟫_ℝ * ρ ^ m := by
    intro m
    have h1 := (Φ₂.toContinuousLinearMap.hasSum (hermiteBasis.hasSum_repr G))
    have h2 := (innerSL ℝ (Φ₁ (hermiteBasis m))).hasSum h1
    simp only [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul,
      smul_eq_mul, HilbertBasis.repr_apply_apply, hB,
      integral_corrGaussian_hermiteBasis_mul hρ] at h2
    have h3 : HasSum (fun n => ⟪hermiteBasis n, G⟫_ℝ * if m = n then ρ ^ n else 0)
        (⟪hermiteBasis m, G⟫_ℝ * ρ ^ m) := by
      convert hasSum_ite_eq' m (⟪hermiteBasis m, G⟫_ℝ * ρ ^ m) using 1
      funext n
      split_ifs with h
      · subst h; rfl
      · ring
    rw [hB]
    exact h2.unique h3
  /- Step: expand `F` in the Hermite basis inside `⟪Φ₁ F, Φ₂ G⟫`. -/
  have h1 := (Φ₁.toContinuousLinearMap.hasSum (hermiteBasis.hasSum_repr F))
  have h2 := (innerSL ℝ (Φ₂ G)).hasSum h1
  simp only [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul,
    smul_eq_mul, HilbertBasis.repr_apply_apply] at h2
  rw [real_inner_comm, hB] at h2
  have hfun : (fun m => ⟪hermiteBasis m, F⟫_ℝ * ⟪Φ₂ G, Φ₁ (hermiteBasis m)⟫_ℝ) =
      fun m => ⟪hermiteBasis m, F⟫_ℝ * ⟪hermiteBasis m, G⟫_ℝ * ρ ^ m := by
    funext m
    rw [real_inner_comm (Φ₁ (hermiteBasis m)), hrow]
    ring
  rw [hfun] at h2
  exact h2

/-- **`lem:hermite-kernel-general`, the Mehler-type kernel identity.** For `f, g ∈ L²(γ)` and
`|ρ| ≤ 1`, `∫ f(x) g(y) d(corrGaussian ρ) = ∑ a_n(f) a_n(g) ρ^n`. -/
@[blueprint "lem:hermite-kernel-general"
  (statement := /-- For $f,g\in L^2(\gamma)$, $|\rho|\le1$ and standard Gaussians $(X,Y)$ with
    correlation $\rho$, $\E[f(X)g(Y)]=\sum_{n\ge0}a_n(f)\,a_n(g)\,\rho^n$, the series
    converging (absolutely, by Parseval and $|\rho|\le1$). -/)]
theorem hasSum_gaussianHermiteCoeff_mul_corrGaussian (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    HasSum (fun n => gaussianHermiteCoeff f n * gaussianHermiteCoeff g n * ρ ^ n)
      (∫ p, f p.1 * g p.2 ∂corrGaussian ρ) := by
  have h := hasSum_inner_hermiteBasis_mul_corrGaussian hρ (hf.toLp f) (hg.toLp g)
  simp only [inner_hermiteBasis, gaussianHermiteCoeff_congr hf.coeFn_toLp,
    gaussianHermiteCoeff_congr hg.coeFn_toLp] at h
  convert h using 1
  refine integral_congr_ae ?_
  have h1 : (fun p : ℝ × ℝ => (hf.toLp f) p.1) =ᵐ[corrGaussian ρ] fun p => f p.1 :=
    (measurePreserving_fst_corrGaussian ρ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  have h2 : (fun p : ℝ × ℝ => (hg.toLp g) p.2) =ᵐ[corrGaussian ρ] fun p => g p.2 :=
    (measurePreserving_snd_corrGaussian hρ).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

/-- The Mehler-type kernel identity as a `tsum`:
`∫ f(x) g(y) d(corrGaussian ρ) = ∑' n, a_n(f) a_n(g) ρ^n`. -/
theorem integral_corrGaussian_mul_eq_tsum (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    ∫ p, f p.1 * g p.2 ∂corrGaussian ρ =
      ∑' n, gaussianHermiteCoeff f n * gaussianHermiteCoeff g n * ρ ^ n :=
  (hasSum_gaussianHermiteCoeff_mul_corrGaussian hρ hf hg).tsum_eq.symm

/-- The diagonal case `f = g`: `∫ f(x) f(y) d(corrGaussian ρ) = ∑' n, a_n(f)² ρ^n`. -/
theorem integral_corrGaussian_self_eq_tsum (hρ : |ρ| ≤ 1) {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    ∫ p, f p.1 * f p.2 ∂corrGaussian ρ = ∑' n, gaussianHermiteCoeff f n ^ 2 * ρ ^ n := by
  rw [integral_corrGaussian_mul_eq_tsum hρ hf hf]
  simp only [sq]

end Mehler

end ProbabilityTheory
