import Mathlib
import Architect
import LeanTends2Ridgelet.ToMathlib.HalfspaceVC

/-!
# Pseudo-dimension bounds (material for FoML)

For a function class `F : ι → 𝒳 → ℝ` we define pseudo-shattering of a finite family of points
`(x_k, t_k) ∈ 𝒳 × ℝ` and the predicate `PdimLE F d` ("the pseudo-dimension of `F` is at most
`d`": no `d + 1` points are pseudo-shattered).  Then

* `PdimLE.comp_monotone`: composition with a nondecreasing function whose level sets
  `{u : t ≤ g u}` are half-lines (or trivial) does not increase the pseudo-dimension
  (Anthony–Bartlett, Theorem 11.3);
* `pdimLE_affineClass`: the affine class `{x ↦ ⟪w, x⟫ − b}` on a `d`-dimensional inner
  product space has pseudo-dimension at most `d + 1` (`ToMathlib/HalfspaceVC.lean`);
* `pdimLE_tanhRidgeClass` (`lem:tanh-pseudo-dim`): the `tanh` ridge class
  `{x ↦ tanh(⟪w, x⟫ − b)}` has pseudo-dimension at most `d + 1` (the paper's
  `lem:tanh-complexity` (a), with `d = m`).

The classes are written with raw parameters `(w, b) : E × ℝ` so that this module depends on
Mathlib and FoML only; the project's `tanhFeature` unfolds to `tanhRidgeClass` by `rfl`.
Everything is stated in the top-level namespace, as in FoML.
-/

open scoped BigOperators
open Finset

universe u v

variable {ι : Type u} {𝒳 : Type v}

/-! ### `tanh` is strictly increasing (Mathlib material) -/

/-- `tanh a ≤ tanh u ↔ a ≤ u` (through `artanh`, strictly increasing on `(-1, 1)`). -/
theorem Real.tanh_le_tanh_iff {a u : ℝ} : Real.tanh a ≤ Real.tanh u ↔ a ≤ u := by
  have ha : Real.tanh a ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩
  have hu : Real.tanh u ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh u, Real.tanh_lt_one u⟩
  rw [← Real.artanh_le_artanh_iff ha hu, Real.artanh_tanh, Real.artanh_tanh]

/-! ### Pseudo-shattering and pseudo-dimension -/

/-- The class `F` **pseudo-shatters** the points `(x k, t k)`, `k : Fin n`: every sign pattern
`T ⊆ Fin n` is realized as `{k : t k ≤ F i (x k)}` by some `i`. -/
@[blueprint "def:pseudo-shatter"
  (statement := /-- A class $F=\{F_i:i\in\iota\}$ of real functions on $\calX$
    \emph{pseudo-shatters} the points $(x_1,t_1),\dots,(x_n,t_n)\in\calX\times\R$ if for every
    $T\subseteq[n]$ there is $i$ with $t_k\le F_i(x_k)\iff k\in T$ for all $k$. -/)]
def PseudoShatters (F : ι → 𝒳 → ℝ) {n : ℕ} (x : Fin n → 𝒳) (t : Fin n → ℝ) : Prop :=
  ∀ T : Finset (Fin n), ∃ i, ∀ k, (t k ≤ F i (x k) ↔ k ∈ T)

/-- **The pseudo-dimension of `F` is at most `d`**: `F` pseudo-shatters no family of more than
`d` points. -/
@[blueprint "def:pdim-le"
  (statement := /-- The \emph{pseudo-dimension} of $F$ is at most $d$,
    $\operatorname{Pdim}(F)\le d$, if $F$ pseudo-shatters no family of $n>d$ points. -/)]
def PdimLE (F : ι → 𝒳 → ℝ) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → 𝒳) (t : Fin n → ℝ), PseudoShatters F x t → n ≤ d

theorem PdimLE.mono {F : ι → 𝒳 → ℝ} {d d' : ℕ} (h : PdimLE F d) (hd : d ≤ d') : PdimLE F d' :=
  fun n x t hsh => (h n x t hsh).trans hd

/-- **Composition with a nondecreasing function** (Anthony–Bartlett, Theorem 11.3).  If every
level set `{u : t ≤ g u}` of `g` is a closed half-line `{u : s ≤ u}`, or all of `ℝ`, or empty,
then `g ∘ F` has pseudo-dimension at most that of `F`. -/
@[blueprint "lem:pdim-comp-monotone"
  (statement := /-- Let $g\colon\R\to\R$ be such that for every $t\in\R$ the level set
    $\{u:t\le g(u)\}$ is of the form $\{u:s\le u\}$, or $\R$, or $\emptyset$ (e.g.\ $g=\tanh$,
    with $s=\operatorname{artanh}t$ for $|t|<1$). If $\operatorname{Pdim}(F)\le d$ then
    $\operatorname{Pdim}(g\circ F)\le d$, where $g\circ F=\{g\circ F_i:i\in\iota\}$. -/)
  (proof := /-- If $(x_k,t_k)_{k\le n}$ are pseudo-shattered by $g\circ F$, no level set
    $\{u:t_k\le g(u)\}$ is trivial (the patterns $T=\emptyset$ and $T=[n]$ would be
    unrealizable), so $t_k\le g(u)\iff s_k\le u$ for some $s_k$, and $(x_k,s_k)_{k\le n}$ are
    pseudo-shattered by $F$; hence $n\le d$. -/)]
theorem PdimLE.comp_monotone {F : ι → 𝒳 → ℝ} {d : ℕ} (h : PdimLE F d) (g : ℝ → ℝ)
    (hg : ∀ t : ℝ, (∃ s : ℝ, ∀ u, (t ≤ g u ↔ s ≤ u)) ∨ (∀ u, t ≤ g u) ∨ (∀ u, ¬ t ≤ g u)) :
    PdimLE (fun i x => g (F i x)) d := by
  intro n x t hsh
  /-- Step 1: every level set of `g` at a threshold `t k` is a genuine half-line. -/
  have hall : ∀ k, ∃ s : ℝ, ∀ u, (t k ≤ g u ↔ s ≤ u) := by
    intro k
    rcases hg (t k) with hk | hk | hk
    · exact hk
    · exfalso
      obtain ⟨i, hi⟩ := hsh ∅
      exact (hi k).mp (hk _) |> Finset.notMem_empty k
    · exfalso
      obtain ⟨i, hi⟩ := hsh Finset.univ
      exact hk _ ((hi k).mpr (Finset.mem_univ k))
  choose s hs using hall
  /-- Step 2: the points `(x k, s k)` are pseudo-shattered by `F`. -/
  refine h n x s fun T => ?_
  obtain ⟨i, hi⟩ := hsh T
  exact ⟨i, fun k => (hs k _).symm.trans (hi k)⟩

/-! ### The affine and the `tanh` ridge classes -/

section Ridge

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine class `{x ↦ ⟪w, x⟫ − b : (w, b) ∈ E × ℝ}`. -/
@[blueprint "def:affine-class"
  (statement := /-- The \emph{affine class} on $E$ is
    $\mathcal A:=\{x\mapsto\langle w,x\rangle-b:(w,b)\in E\times\R\}$. -/)]
def affineClass : E × ℝ → E → ℝ := fun z x => inner ℝ z.1 x - z.2

/-- The `tanh` ridge class `{x ↦ tanh(⟪w, x⟫ − b) : (w, b) ∈ E × ℝ}` (the paper's `Φ`). -/
@[blueprint "def:tanh-ridge-class"
  (statement := /-- The \emph{$\tanh$ ridge class} on $E$ is
    $\Phi:=\{x\mapsto\tanh(\langle w,x\rangle-b):(w,b)\in E\times\R\}$. -/)]
noncomputable def tanhRidgeClass : E × ℝ → E → ℝ := fun z x => Real.tanh (inner ℝ z.1 x - z.2)

@[simp] theorem affineClass_apply (z : E × ℝ) (x : E) :
    affineClass E z x = inner ℝ z.1 x - z.2 := rfl

@[simp] theorem tanhRidgeClass_apply (z : E × ℝ) (x : E) :
    tanhRidgeClass E z x = Real.tanh (inner ℝ z.1 x - z.2) := rfl

variable [FiniteDimensional ℝ E]

/-- **The affine class has pseudo-dimension at most `finrank E + 1`** (Anthony–Bartlett,
Theorem 11.4; `not_pseudoShatters_affine`). -/
@[blueprint "lem:pdim-affine-class"
  (statement := /-- $\operatorname{Pdim}(\mathcal A)\le\dim E+1$. -/)]
theorem pdimLE_affineClass : PdimLE (affineClass E) (Module.finrank ℝ E + 1) := by
  intro n x t hsh
  by_contra hlt
  push Not at hlt
  exact not_pseudoShatters_affine x t hlt fun T => by
    obtain ⟨z, hz⟩ := hsh T
    exact ⟨z.1, z.2, hz⟩

/-- **`lem:tanh-complexity` (a): the `tanh` ridge class has pseudo-dimension at most
`finrank E + 1`** (`m + 1` on `ℝ^m`).  Composition of the affine class with the strictly
increasing `tanh`, whose level sets `{u : t ≤ tanh u}` are `{u : artanh t ≤ u}` for `|t| < 1`,
`ℝ` for `t ≤ −1` and empty for `t ≥ 1`. -/
@[blueprint "lem:tanh-pseudo-dim"
  (statement := /-- The pseudo-dimension of the class $\Phi=\{x\mapsto\tanh(\langle w,x\rangle-b)
    :(w,b)\in E\times\R\}$ of $\tanh$ ridge functions on a $d$-dimensional inner product space
    $E$ is at most $d+1$. -/)
  (proof := /-- Since $|\tanh|<1$, for $t\le-1$ the level set $\{u:t\le\tanh u\}$ is $\R$ and
    for $t\ge1$ it is empty; for $|t|<1$ it is $\{u:\operatorname{artanh}t\le u\}$ by strict
    monotonicity of $\tanh$. Lemma~\ref{lem:pdim-comp-monotone} reduces to the affine class,
    Lemma~\ref{lem:pdim-affine-class}. -/)]
theorem pdimLE_tanhRidgeClass : PdimLE (tanhRidgeClass E) (Module.finrank ℝ E + 1) := by
  have h := (pdimLE_affineClass E).comp_monotone Real.tanh fun t => ?_
  · exact h
  by_cases h1 : t ≤ -1
  · exact Or.inr (Or.inl fun u => h1.trans (Real.neg_one_lt_tanh u).le)
  by_cases h2 : 1 ≤ t
  · exact Or.inr (Or.inr fun u hu => absurd (hu.trans_lt (Real.tanh_lt_one u)) (not_lt.mpr h2))
  push Not at h1 h2
  refine Or.inl ⟨Real.artanh t, fun u => ?_⟩
  conv_lhs => rw [← Real.tanh_artanh ⟨h1, h2⟩]
  exact Real.tanh_le_tanh_iff

/-- The `tanh` ridge class on `ℝ^m` has pseudo-dimension at most `m + 1`. -/
theorem pdimLE_tanhRidgeClass_euclidean (m : ℕ) :
    PdimLE (tanhRidgeClass (EuclideanSpace ℝ (Fin m))) (m + 1) := by
  have := pdimLE_tanhRidgeClass (EuclideanSpace ℝ (Fin m))
  rwa [finrank_euclideanSpace_fin] at this

end Ridge
