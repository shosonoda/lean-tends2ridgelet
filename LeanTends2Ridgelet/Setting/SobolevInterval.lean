import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.HeavyTail

/-!
# The Sobolev space `H¹(−1, 1)` of the sign network (Section 12)

Definitions for `thm:rkhs-H1` and `thm:range-K-limit` of the paper: the reproducing kernel
Hilbert space of the limit kernel `K^{(∞)}(x, x') = 1 − c_α |x − x'|` is `H¹(−1, 1)`.  Mathlib
(v4.32.0) has Sobolev spaces only on the whole space through the Fourier transform
(`Mathlib/Analysis/Distribution/Sobolev.lean`), so the interval spaces are defined concretely:

* `MemH1 f g`: `f ∈ H¹(−1, 1)` with weak derivative `g`, i.e. `g ∈ L²(P_X)` and
  `f(x) = f(−1) + ∫_{−1}^x g` on `[−1, 1]` (absolutely continuous with an `L²` derivative;
  `g` is unique `P_X`-a.e.), and `MemH2 f g h` (`f ∈ H²(−1, 1)` with `f' = g`, `f'' = h`);
* the squared norm `‖f‖²_{H∞} = ((1+α)/α) ‖f'‖²_{L²(P_X)} + (1+α) ((f(1) + f(−1))/2)²`
  (`eq:H1-norm`, `h1NormSq`);
* the minimum-norm representer `u_ϖ†` of `eq:H1-representer` (`uRep`), as a function on `ℝ`;
* the boundary conditions `f'(±1) = ∓(α/2)(f(1) + f(−1))` of `eq:range-K-limit`
  (`RangeKInfBoundary`).

The probability-measure instances for `P_X` and `ϖ = U[−ℓ_α, ℓ_α]` are in
`LeanTends2Ridgelet.Setting.HeavyTail`.

The theorems (`thm:rkhs-H1`, `thm:range-K-limit` (i)) are in `LeanTends2Ridgelet.HeavyTail.RKHS`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory Set
open scoped ENNReal

/-! ### `H¹(−1, 1)` and `H²(−1, 1)` -/

/-- **`f ∈ H¹(−1, 1)` with weak derivative `g`**: `g ∈ L²(P_X)` and `f` is the primitive of `g`
on `[−1, 1]`, `f(x) = f(−1) + ∫_{−1}^x g(t) dt`.  Only the values of `f` on `[−1, 1]` (and of `g`
a.e. on `(−1, 1)`) matter; `f` is continuous on `[−1, 1]`, so the boundary values `f(±1)` are
meaningful. -/
@[blueprint "def:ht-H1"
  (statement := /-- $f\in H^1(-1,1)$ \emph{with weak derivative} $g$ if $g\in L^2(P_X)$ and
    $f(x)=f(-1)+\int_{-1}^xg(t)\,\dd t$ for all $x\in[-1,1]$ (absolutely continuous with an
    $L^2$ derivative; $g=f'$ is unique a.e.). $H^1(-1,1)$ is the set of $f$ admitting such a
    $g$. -/)]
structure MemH1 (f g : ℝ → ℝ) : Prop where
  /-- The weak derivative is in `L²(P_X)`. -/
  memLp : MemLp g 2 PX
  /-- `f` is the primitive of `g` on `[−1, 1]`. -/
  eq_integral : ∀ x ∈ Icc (-1 : ℝ) 1, f x = f (-1) + ∫ t in (-1 : ℝ)..x, g t

/-- **`f ∈ H²(−1, 1)`** with `f' = g` and `f'' = h`: `f ∈ H¹` with derivative `g` and `g ∈ H¹`
with derivative `h`. -/
@[blueprint "def:ht-H2"
  (statement := /-- $f\in H^2(-1,1)$ with $f'=g$ and $f''=h$ if $f\in H^1(-1,1)$ with weak
    derivative $g$ and $g\in H^1(-1,1)$ with weak derivative $h$. -/)]
structure MemH2 (f g h : ℝ → ℝ) : Prop where
  /-- `f ∈ H¹` with derivative `g`. -/
  memH1 : MemH1 f g
  /-- `g ∈ H¹` with derivative `h`. -/
  deriv_memH1 : MemH1 g h

/-- The boundary conditions of `eq:range-K-limit`,
`f'(1) = −(α/2)(f(1) + f(−1))` and `f'(−1) = +(α/2)(f(1) + f(−1))`, for `f` with `f' = g`. -/
@[blueprint "def:ht-range-K-boundary"
  (statement := /-- For $f$ with $f'=g$ continuous on $[-1,1]$, the \emph{boundary conditions}
    of \eqref{eq:range-K-limit} are $f'(1)=-\frac\alpha2\bigl(f(1)+f(-1)\bigr)$ and
    $f'(-1)=+\frac\alpha2\bigl(f(1)+f(-1)\bigr)$. -/)]
def RangeKInfBoundary (α : ℝ) (f g : ℝ → ℝ) : Prop :=
  g 1 = -(α / 2) * (f 1 + f (-1)) ∧ g (-1) = α / 2 * (f 1 + f (-1))

/-! ### The norm and the representer -/

/-- **The squared `H∞` norm** of `eq:H1-norm`,
`‖f‖²_{H∞} = ((1+α)/α) ‖f'‖²_{L²(P_X)} + (1+α) ((f(1) + f(−1))/2)²`, for `f` with `f' = g`. -/
@[blueprint "def:ht-H1-norm"
  (statement := /-- For $f\in H^1(-1,1)$ with $f'=g$ and $c_0:=\frac{f(1)+f(-1)}2$,
    $\|f\|^2_{\calH_\infty}:=\frac{1+\alpha}\alpha\|f'\|^2_{L^2(P_X)}+(1+\alpha)c_0^2$
    \eqref{eq:H1-norm}, where $\|f'\|^2_{L^2(P_X)}=\frac12\int_{-1}^1f'(x)^2\dd x$. -/)]
noncomputable def h1NormSq (α : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ellAlpha α * ∫ x, g x ^ 2 ∂PX + (1 + α) * ((f 1 + f (-1)) / 2) ^ 2

/-- **The minimum-norm representer** `u_ϖ†` of `eq:H1-representer`, for `f` with `f' = g`:
`((1+α)/α) g(t)` on `(−1, 1)`, `+(1+α) c₀` on `(−ℓ_α, −1)`, `−(1+α) c₀` on `(1, ℓ_α)` and `0`
elsewhere, `c₀ = (f(1) + f(−1))/2`. -/
@[blueprint "def:ht-H1-representer"
  (statement := /-- For $f\in H^1(-1,1)$ with $f'=g$ and $c_0:=\frac{f(1)+f(-1)}2$,
    $u_\varpi^\dagger(t):=\frac{1+\alpha}\alpha g(t)\mathbf 1_{(-1,1)}(t)
    +(1+\alpha)c_0\bigl[\mathbf 1_{(-\ell_\alpha,-1)}(t)-\mathbf 1_{(1,\ell_\alpha)}(t)\bigr]$
    \eqref{eq:H1-representer}. -/)]
noncomputable def uRep (α : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ellAlpha α * (Ioo (-1 : ℝ) 1).indicator g t +
    (1 + α) * ((f 1 + f (-1)) / 2) *
      ((Ioo (-ellAlpha α) (-1)).indicator 1 t - (Ioo 1 (ellAlpha α)).indicator 1 t)

/-- `u_ϖ†(t) = ((1+α)/α) g(t)` on `(−1, 1)`. -/
theorem uRep_of_mem_Ioo (α : ℝ) (hα : 0 < α) (f g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    uRep α f g t = ellAlpha α * g t := by
  have hℓ : 1 < ellAlpha α := by unfold ellAlpha; rw [lt_div_iff₀ hα]; linarith
  have h1 : t ∉ Ioo (-ellAlpha α) (-1) := fun h => by linarith [h.2, ht.1]
  have h2 : t ∉ Ioo 1 (ellAlpha α) := fun h => by linarith [h.1, ht.2]
  simp [uRep, indicator_of_mem ht, indicator_of_notMem h1, indicator_of_notMem h2]

/-- `u_ϖ†(t) = (1+α) c₀` on `(−ℓ_α, −1)`. -/
theorem uRep_of_mem_left (α : ℝ) (f g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (-ellAlpha α) (-1)) :
    uRep α f g t = (1 + α) * ((f 1 + f (-1)) / 2) := by
  have h1 : t ∉ Ioo (-1 : ℝ) 1 := fun h => by linarith [h.1, ht.2]
  have h2 : t ∉ Ioo 1 (ellAlpha α) := fun h => by linarith [h.1, ht.2]
  simp [uRep, indicator_of_mem ht, indicator_of_notMem h1, indicator_of_notMem h2]

/-- `u_ϖ†(t) = −(1+α) c₀` on `(1, ℓ_α)`. -/
theorem uRep_of_mem_right (α : ℝ) (f g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo 1 (ellAlpha α)) :
    uRep α f g t = -((1 + α) * ((f 1 + f (-1)) / 2)) := by
  have h1 : t ∉ Ioo (-1 : ℝ) 1 := fun h => by linarith [h.2, ht.1]
  have h2 : t ∉ Ioo (-ellAlpha α) (-1) := fun h => by linarith [h.2, ht.1]
  simp [uRep, indicator_of_mem ht, indicator_of_notMem h1, indicator_of_notMem h2]

end LeanTends2Ridgelet
