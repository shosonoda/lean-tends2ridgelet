import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Dynamics

/-!
# The entropy functional and its variational bounds

Tools for the proofs of the standard facts on log-Sobolev inequalities (Holley–Stroock
perturbation, transport by `C¹` maps, tensorization, the KL form) in the other files of this
directory:

* the entropy functional `ent μ f = ∫ f log f dμ − (∫ f dμ) log (∫ f dμ)` (the paper's
  `Ent_μ(f)`), and `satisfiesLSI_iff`: `LSI(α)` reads `ent μ (g²) ≤ (2/α) ∫ ‖∇g‖² dμ` for
  every `C¹` test function `g` with compact support;
* the two elementary inequalities behind the variational formulas of the entropy:
  `phi_nonneg`, `u log u − u log t − u + t ≥ 0` for `u ≥ 0 < t`, and Young's inequality
  `mul_le_mul_log_sub_add_exp`, `u v ≤ u log u − u + e^v` for `u ≥ 0`;
* `ent_le_of_pos`: `Ent_μ(f) ≤ ∫ f log f dμ − (∫ f dμ) log t − ∫ f dμ + t` for every `t > 0`
  (the "inf" formula `Ent_μ(f) = inf_t ∫ (f log (f/t) − f + t) dμ`), `integral_mul_le_ent`:
  `∫ f h dμ ≤ Ent_μ(f) + (∫ f dμ) (∫ e^h dμ − 1)` (the "sup" formula
  `Ent_μ(f) = sup {∫ f h dμ : ∫ e^h dμ ≤ 1}`), and `ent_nonneg`;
* `abs_mul_log_le_of_le`: `|u log u| ≤ 1 + |v log v|` for `0 ≤ u ≤ v` (domination of
  `u log u` on bounded sets);
* for a `C¹` test function `g` with compact support: the gradient is continuous with compact
  support (`continuous_gradient`, `hasCompactSupport_gradient`), `‖∇g‖ = ‖Dg‖`
  (`norm_gradient_eq_norm_fderiv`), and the three integrands `g²`, `g² log g²`, `‖∇g‖²` of
  the LSI are integrable against every finite measure (`integrable_sq`, `integrable_sq_mul_log`,
  `integrable_norm_gradient_sq`).

This material belongs upstream (Mathlib).
-/

namespace LeanTends2Ridgelet.LogSobolev

open MeasureTheory Real Filter
open scoped ENNReal Topology

/-! ### The entropy functional -/

section Entropy

variable {α : Type*} [MeasurableSpace α]

/-- The entropy functional `Ent_μ(f) = ∫ f log f dμ − (∫ f dμ) log (∫ f dμ)` of a nonnegative
function (with Mathlib's convention `log 0 = 0`, i.e. `0 log 0 = 0`). -/
@[blueprint "def:lsi-ent"
  (statement := /-- For a measure $\mu$ and $f\ge0$ with $f,\ f\log f\in L^1(\mu)$,
    \[
      \Ent_\mu(f):=\int f\log f\dd\mu-\Bigl(\int f\dd\mu\Bigr)\log\Bigl(\int f\dd\mu\Bigr)
    \]
    (with $0\log0=0$). -/)]
noncomputable def ent (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x * log (f x) ∂μ - (∫ x, f x ∂μ) * log (∫ x, f x ∂μ)

/-- `LSI(α)` in terms of the entropy functional: `Ent_μ(g²) ≤ (2/α) ∫ ‖∇g‖² dμ` for every `C¹`
function `g` with compact support. -/
@[blueprint "lem:lsi-ent-iff"
  (statement := /-- $\mu$ satisfies $\mathrm{LSI}(\alpha)$ if and only if
    $\Ent_\mu(g^2)\le\frac2\alpha\int|\nabla g|^2\dd\mu$ for all $g\in C^1_c$. -/)]
theorem satisfiesLSI_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    SatisfiesLSI μ α ↔ ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ent μ (fun x => g x ^ 2) ≤ 2 / α * ∫ x, ‖gradient g x‖ ^ 2 ∂μ :=
  Iff.rfl

/-- **Young's inequality for `u log u − u` and `e^v`:** `u v ≤ u log u − u + e^v` for `u ≥ 0`. -/
@[blueprint "lem:lsi-young"
  (statement := /-- For $u\ge0$ and $v\in\R$, $uv\le u\log u-u+e^v$. -/)]
theorem mul_le_mul_log_sub_add_exp {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    u * v ≤ u * log u - u + exp v := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [(exp_pos v).le]
  · have h := add_one_le_exp (v - log u)
    rw [exp_sub, exp_log hu, le_div_iff₀ hu] at h
    nlinarith

/-- The integrand of the "inf" formula of the entropy is nonnegative:
`u log u − u log t − u + t ≥ 0` for `u ≥ 0` and `t > 0` (it is `t φ(u/t)` with
`φ(v) = v log v − v + 1 ≥ 0`). -/
@[blueprint "lem:lsi-phi-nonneg"
  (statement := /-- For $u\ge0$ and $t>0$, $u\log u-u\log t-u+t\ge0$. -/)]
theorem phi_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    0 ≤ u * log u - u * log t - u + t := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [ht.le]
  · have h := log_le_sub_one_of_pos (div_pos ht hu)
    rw [log_div ht.ne' hu.ne'] at h
    have h2 : u * (log t - log u) ≤ u * (t / u - 1) := mul_le_mul_of_nonneg_left h hu.le
    have h3 : u * (t / u) = t := mul_div_cancel₀ t hu.ne'
    nlinarith

/-- `|u log u| ≤ 1 + |v log v|` for `0 ≤ u ≤ v`: `|u log u| < 1` on `[0, 1]` and `u log u` is
nondecreasing on `[1, ∞)`. -/
@[blueprint "lem:lsi-mul-log-bound"
  (statement := /-- For $0\le u\le v$, $|u\log u|\le1+|v\log v|$. -/)]
theorem abs_mul_log_le_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |u * log u| ≤ 1 + |v * log v| := by
  rcases le_or_gt u 1 with h1 | h1
  · rcases hu.eq_or_lt with rfl | hu'
    · simp only [zero_mul, abs_zero]
      positivity
    · have := abs_log_mul_self_lt u hu' h1
      rw [mul_comm] at this
      linarith [abs_nonneg (v * log v)]
  · have hlu : 0 ≤ log u := log_nonneg h1.le
    have hlv : log u ≤ log v := log_le_log (by linarith) huv
    have h2 : u * log u ≤ v * log v := mul_le_mul huv hlv hlu (by linarith)
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self (v * log v)]

variable {μ : Measure α} {f : α → ℝ}

/-- **The "inf" formula, upper bound:** for every `t > 0`,
`Ent_μ(f) ≤ ∫ f log f dμ − (∫ f dμ) log t − ∫ f dμ + t` (i.e.
`Ent_μ(f) ≤ ∫ (f log (f/t) − f + t) dμ` for a probability measure `μ`). -/
@[blueprint "lem:lsi-ent-le-inf"
  (statement := /-- For $f\ge0$ and every $t>0$,
    $\Ent_\mu(f)\le\int f\log f\dd\mu-\bigl(\int f\dd\mu\bigr)\log t-\int f\dd\mu+t$; for a
    probability measure this is $\Ent_\mu(f)\le\int\bigl(f\log\tfrac ft-f+t\bigr)\dd\mu$, with
    equality for $t=\int f\dd\mu$. -/)]
theorem ent_le_of_pos (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ent μ f ≤ ∫ x, f x * log (f x) ∂μ - (∫ x, f x ∂μ) * log t - ∫ x, f x ∂μ + t := by
  have := phi_nonneg (integral_nonneg (μ := μ) hf) ht
  unfold ent
  linarith

/-- **The "sup" formula, lower bound:** `∫ f h dμ ≤ Ent_μ(f) + (∫ f dμ) (∫ e^h dμ − 1)` for a
probability measure `μ` (so `∫ f h dμ ≤ Ent_μ(f)` whenever `∫ e^h dμ ≤ 1`). -/
@[blueprint "lem:lsi-ent-ge-sup"
  (statement := /-- For a probability measure $\mu$, $f\ge0$ and $h$ with $f,\ f\log f,\ fh,\ e^h
    \in L^1(\mu)$,
    $\int fh\dd\mu\le\Ent_\mu(f)+\bigl(\int f\dd\mu\bigr)\bigl(\int e^h\dd\mu-1\bigr)$. -/)]
theorem integral_mul_le_ent (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f μ)
    (hfl : Integrable (fun x => f x * log (f x)) μ) {h : α → ℝ}
    (hfh : Integrable (fun x => f x * h x) μ) (hexp : Integrable (fun x => exp (h x)) μ) :
    ∫ x, f x * h x ∂μ ≤ ent μ f + (∫ x, f x ∂μ) * (∫ x, exp (h x) ∂μ - 1) := by
  have ha : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf
  rcases ha.eq_or_lt with ha0 | hapos
  · /-- Step 1: if `∫ f dμ = 0` then `f = 0` a.e. and both sides vanish. -/
    have hf0 : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf hfi).mp ha0.symm
    have h1 : ∫ x, f x * h x ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hf0.mono fun x hx => by simp [hx])]
      simp
    have h2 : ∫ x, f x * log (f x) ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hf0.mono fun x hx => by simp [hx])]
      simp
    unfold ent
    rw [h1, h2, ← ha0]
    simp
  · /-- Step 2: Young's inequality with `v = h + log ∫ f dμ`, integrated. -/
    set a := ∫ x, f x ∂μ with ha_def
    have key : ∀ x, f x * (h x + log a) ≤ f x * log (f x) - f x + exp (h x + log a) := fun x =>
      mul_le_mul_log_sub_add_exp (hf x) _
    have hint1 : Integrable (fun x => f x * (h x + log a)) μ := by
      simp_rw [mul_add]
      exact hfh.add (hfi.mul_const _)
    have hsub : Integrable (fun x => f x * log (f x) - f x) μ := hfl.sub hfi
    have hint2 : Integrable (fun x => f x * log (f x) - f x + exp (h x + log a)) μ := by
      simp_rw [exp_add, exp_log hapos]
      exact hsub.add (hexp.mul_const _)
    have := integral_mono hint1 hint2 key
    simp_rw [mul_add, exp_add, exp_log hapos] at this
    rw [integral_add hfh (hfi.mul_const _), integral_mul_const,
      integral_add hsub (hexp.mul_const _), integral_sub hfl hfi,
      integral_mul_const] at this
    unfold ent
    rw [← ha_def]
    nlinarith

/-- The entropy of a nonnegative function is nonnegative (Jensen). -/
@[blueprint "lem:lsi-ent-nonneg"
  (statement := /-- For a probability measure $\mu$ and $f\ge0$ with $f,\ f\log f\in L^1(\mu)$,
    $\Ent_\mu(f)\ge0$. -/)]
theorem ent_nonneg [IsProbabilityMeasure μ] (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f μ)
    (hfl : Integrable (fun x => f x * log (f x)) μ) : 0 ≤ ent μ f := by
  have := integral_mul_le_ent (h := fun _ => 0) hf hfi hfl (by simp)
    (by simp)
  simpa using this

/-- The entropy vanishes on functions that vanish a.e. -/
theorem ent_of_ae_eq_zero (hf0 : f =ᵐ[μ] 0) : ent μ f = 0 := by
  unfold ent
  have h1 : ∫ x, f x * log (f x) ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hf0.mono fun x hx => by simp [hx])]
    simp
  have h2 : ∫ x, f x ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hf0.mono fun x hx => by simp [hx])]
    simp
  rw [h1, h2]
  simp

end Entropy

/-! ### Test functions of the log-Sobolev inequality -/

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The norm of the gradient is the operator norm of the Fréchet derivative. -/
theorem norm_gradient_eq_norm_fderiv (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient]
  exact ((InnerProductSpace.toDual ℝ E).norm_map _).symm

/-- The gradient of a `C¹` function is continuous. -/
theorem continuous_gradient {g : E → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradient g) := by
  have : gradient g = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

/-- The gradient of a function with compact support has compact support. -/
theorem hasCompactSupport_gradient {g : E → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (gradient g) :=
  (hg.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- `g²` has compact support when `g` has. -/
theorem hasCompactSupport_sq {g : E → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport fun x => g x ^ 2 :=
  hs.comp_left (g := fun u : ℝ => u ^ 2) (by simp)

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {g : E → ℝ}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- `g²` is integrable for a continuous `g` with compact support. -/
theorem integrable_sq (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun x => g x ^ 2) μ := by
  have h1 : Continuous fun x => g x ^ 2 := hg.pow 2
  exact h1.integrable_of_hasCompactSupport (hasCompactSupport_sq hs)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- `g² log g²` is integrable for a continuous `g` with compact support. -/
theorem integrable_sq_mul_log (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun x => g x ^ 2 * log (g x ^ 2)) μ := by
  have h1 : Continuous fun x => g x ^ 2 * log (g x ^ 2) := continuous_mul_log.comp (hg.pow 2)
  have h2 : HasCompactSupport fun x => g x ^ 2 * log (g x ^ 2) :=
    (hasCompactSupport_sq hs).comp_left (g := fun u : ℝ => u * log u) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

/-- `‖∇g‖²` is integrable for a `C¹` function `g` with compact support. -/
theorem integrable_norm_gradient_sq (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    Integrable (fun x => ‖gradient g x‖ ^ 2) μ := by
  have h1 : Continuous fun x => ‖gradient g x‖ ^ 2 := (continuous_gradient hg).norm.pow 2
  have h2 : HasCompactSupport fun x => ‖gradient g x‖ ^ 2 :=
    (hasCompactSupport_gradient hs).comp_left (g := fun v : E => ‖v‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

end TestFunction

end LeanTends2Ridgelet.LogSobolev
