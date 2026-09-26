import Mathlib
import Architect

/-!
# Pseudo-shattering by affine functionals and the VC dimension of halfspaces (Mathlib material)

Let `E` be a finite-dimensional real inner product space of dimension `d`.

* `exists_ne_zero_sum_smul_eq_zero_and_sum_eq_zero`: more than `d + 1` points `x_i` of `E` admit
  coefficients `c ≠ 0` with `∑ c_i x_i = 0` and `∑ c_i = 0` (linear dependence of the lifted
  vectors `(x_i, 1) ∈ E × ℝ`).
* `not_pseudoShatters_affine`: **the affine class `{x ↦ ⟪w, x⟫ − b}` pseudo-shatters no
  `d + 2` points** `(x_i, s_i)`: for every `(w, b)` the sign pattern
  `(1[s_i ≤ ⟪w, x_i⟫ − b])_i` is constrained by the identity
  `∑ c_i (⟪w, x_i⟫ − b − s_i) = −∑ c_i s_i`.  This is the argument of the paper's proof of
  `lem:tanh-complexity` (a) (the pseudo-dimension of the affine class is `d + 1`,
  Anthony–Bartlett, Theorem 11.4).
* `exists_not_halfspace_pattern` (`lem:vc-halfspace`): **the class of affine halfspaces
  `{v : 0 < ⟪w, v⟫ + c}` shatters no set of `d + 2` points**, i.e. its VC dimension is at most
  `d + 1`; `exists_not_halfspace_pattern_euclidean` is the special case `E = ℝ^d`.

Everything is stated in the top-level namespace.
-/

open scoped BigOperators
open Finset

section Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- More than `finrank E + 1` points of `E` are affinely dependent: there are coefficients
`c ≠ 0` with `∑ c_i x_i = 0` and `∑ c_i = 0`. -/
theorem exists_ne_zero_sum_smul_eq_zero_and_sum_eq_zero {n : ℕ} (x : Fin n → E)
    (hn : Module.finrank ℝ E + 1 < n) :
    ∃ c : Fin n → ℝ, c ≠ 0 ∧ ∑ i, c i • x i = 0 ∧ ∑ i, c i = 0 := by
  let v : Fin n → E × ℝ := fun i => (x i, 1)
  have hv : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at this
    omega
  obtain ⟨c, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hv
  refine ⟨c, fun h => hi (by simp [h]), ?_, ?_⟩
  · have := congrArg Prod.fst hsum
    simpa [v, Prod.fst_sum] using this
  · have := congrArg Prod.snd hsum
    simpa [v, Prod.snd_sum] using this

omit [FiniteDimensional ℝ E] in
/-- The sign argument of the paper: if `c ≠ 0`, `∑ c_i = 0`, `κ := ∑ c_i s_i ≥ 0` and
`∑ c_i (⟪w, x_i⟫ − b − s_i) = −κ` for all `(w, b)`, then the pattern `{i : 0 ≤ c_i}` is not
realized by `1[s_i ≤ ⟪w, x_i⟫ − b]`. -/
private theorem not_pattern_of_key {n : ℕ} (x : Fin n → E) (s c : Fin n → ℝ) (hc0 : c ≠ 0)
    (hc1 : ∑ i, c i = 0)
    (hkey : ∀ (w : E) (b : ℝ), ∑ i, c i * (inner ℝ w (x i) - b - s i) = -∑ i, c i * s i)
    (hκ : 0 ≤ ∑ i, c i * s i)
    (hT : ∀ T : Finset (Fin n), ∃ (w : E) (b : ℝ), ∀ i, (s i ≤ inner ℝ w (x i) - b ↔ i ∈ T)) :
    False := by
  classical
  -- some coefficient is negative (otherwise all vanish, since they sum to zero)
  have hneg : ∃ i, c i < 0 := by
    by_contra h
    push Not at h
    apply hc0
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j).mp hc1 i (mem_univ _)
  obtain ⟨i₀, hi₀⟩ := hneg
  obtain ⟨w, b, hwb⟩ := hT (univ.filter fun i => 0 ≤ c i)
  simp only [mem_filter, mem_univ, true_and] at hwb
  -- every term `c_i (⟪w, x_i⟫ − b − s_i)` is nonnegative, the one of `i₀` is positive
  have hterm : ∀ i, 0 ≤ c i * (inner ℝ w (x i) - b - s i) := by
    intro i
    by_cases hci : 0 ≤ c i
    · exact mul_nonneg hci (by linarith [(hwb i).mpr hci])
    · push Not at hci
      have : inner ℝ w (x i) - b - s i < 0 := by
        have := (hwb i).not.mpr (not_le.mpr hci)
        push Not at this
        linarith
      exact (mul_pos_of_neg_of_neg hci this).le
  have hpos : 0 < ∑ i, c i * (inner ℝ w (x i) - b - s i) := by
    refine Finset.sum_pos' (fun i _ => hterm i) ⟨i₀, mem_univ _, ?_⟩
    have : inner ℝ w (x i₀) - b - s i₀ < 0 := by
      have := (hwb i₀).not.mpr (not_le.mpr hi₀)
      push Not at this
      linarith
    exact mul_pos_of_neg_of_neg hi₀ this
  rw [hkey w b] at hpos
  linarith

/-- **The affine class pseudo-shatters no `finrank E + 2` points** (the paper's proof of
`lem:tanh-complexity` (a); Anthony–Bartlett, Theorem 11.4): for `n > finrank E + 1` points
`(x_i, s_i) ∈ E × ℝ` there is a sign pattern `T ⊆ Fin n` not realized by any
`i ↦ 1[s_i ≤ ⟪w, x_i⟫ − b]`. -/
@[blueprint "lem:pdim-affine"
  (statement := /-- Let $E$ be a real inner product space of dimension $d$ and let $n\ge d+2$.
    For all points $(x_i,s_i)\in E\times\R$, $i=1,\dots,n$, there is a pattern $T\subseteq[n]$
    such that no $(w,b)\in E\times\R$ satisfies $s_i\le\langle w,x_i\rangle-b\iff i\in T$ for
    all $i$. In other words, the affine class $\{x\mapsto\langle w,x\rangle-b\}$ has
    pseudo-dimension at most $d+1$. -/)
  (proof := /-- The $n>d+1$ vectors $(x_i,1)\in E\times\R$ are linearly dependent: there is
    $c\ne0$ with $\sum_ic_ix_i=0$ and $\sum_ic_i=0$, hence
    $\sum_ic_i(\langle w,x_i\rangle-b-s_i)=-\kappa$ with $\kappa:=\sum_ic_is_i$ for all $(w,b)$.
    Replacing $c$ by $-c$ we may assume $\kappa\ge0$. Since $c\ne0$ sums to zero, some $c_{i_0}$
    is negative. If $(w,b)$ realized the pattern $T=\{i:c_i\ge0\}$, every term
    $c_i(\langle w,x_i\rangle-b-s_i)$ would be nonnegative and the term $i_0$ positive, so the
    sum would be positive, contradicting $-\kappa\le0$. -/)]
theorem not_pseudoShatters_affine {n : ℕ} (x : Fin n → E) (s : Fin n → ℝ)
    (hn : Module.finrank ℝ E + 1 < n) :
    ¬ ∀ T : Finset (Fin n), ∃ (w : E) (b : ℝ), ∀ i, (s i ≤ inner ℝ w (x i) - b ↔ i ∈ T) := by
  intro hT
  obtain ⟨c, hc0, hcx, hc1⟩ := exists_ne_zero_sum_smul_eq_zero_and_sum_eq_zero x hn
  /-- Step 1: the key identity `∑ c_i (⟪w, x_i⟫ − b − s_i) = −∑ c_i s_i`. -/
  have hkey : ∀ (w : E) (b : ℝ),
      ∑ i, c i * (inner ℝ w (x i) - b - s i) = -∑ i, c i * s i := by
    intro w b
    have h1 : ∑ i, c i * inner ℝ w (x i) = 0 := by
      have : inner ℝ w (∑ i, c i • x i) = (0 : ℝ) := by rw [hcx, inner_zero_right]
      rw [inner_sum] at this
      simpa [inner_smul_right] using this
    have h2 : ∑ i, c i * b = 0 := by rw [← Finset.sum_mul, hc1, zero_mul]
    calc ∑ i, c i * (inner ℝ w (x i) - b - s i)
        = ∑ i, c i * inner ℝ w (x i) - ∑ i, c i * b - ∑ i, c i * s i := by
          simp only [mul_sub, Finset.sum_sub_distrib]
      _ = -∑ i, c i * s i := by rw [h1, h2]; ring
  /-- Step 2: reduce to `κ = ∑ c_i s_i ≥ 0` by replacing `c` with `−c`, and conclude by the
  sign argument. -/
  rcases le_or_gt 0 (∑ i, c i * s i) with hκ | hκ
  · exact not_pattern_of_key x s c hc0 hc1 hkey hκ hT
  · refine not_pattern_of_key x s (-c) (neg_ne_zero.mpr hc0) (by simp [hc1]) ?_ ?_ hT
    · intro w b
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hkey w b, neg_neg]
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith

/-- **VC dimension of affine halfspaces** (`lem:vc-halfspace`): a set `S` of
`finrank E + 2` points is not shattered by the halfspaces `{v : 0 < ⟪w, v⟫ + c}`: some pattern
`T ⊆ S` is realized by no `(w, c)`. -/
@[blueprint "lem:vc-halfspace"
  (statement := /-- Let $E$ be a real inner product space of dimension $d$ and let
    $S\subset E$ have $d+2$ points. There is $T\subseteq S$ such that for no $(w,c)\in E\times\R$
    one has $\{v\in S:\langle w,v\rangle+c>0\}=T$. Hence the VC dimension of the class of
    affine halfspaces of $E$ is at most $d+1$. -/)
  (proof := /-- Enumerate $S=\{x_1,\dots,x_{d+2}\}$. A halfspace pattern
    $\langle w,x_i\rangle+c>0\iff i\in T$ is the complementary affine pattern
    $0\le\langle-w,x_i\rangle-c\iff i\notin T$, so shattering $S$ by halfspaces would
    pseudo-shatter the points $(x_i,0)$ by the affine class, contradicting
    Lemma~\ref{lem:pdim-affine}. -/)]
theorem exists_not_halfspace_pattern (S : Finset E) (hS : S.card = Module.finrank ℝ E + 2) :
    ∃ T ⊆ S, ∀ (w : E) (c : ℝ), ¬ ∀ v ∈ S, (0 < inner ℝ w v + c ↔ v ∈ T) := by
  classical
  by_contra h
  push Not at h
  let e := S.equivFin
  let x : Fin S.card → E := fun i => (e.symm i).1
  apply not_pseudoShatters_affine x (fun _ => (0 : ℝ)) (by omega)
  intro T'
  obtain ⟨w, c, hwc⟩ := h ((univ.filter fun i => i ∉ T').image x) (by
    intro v hv
    simp only [mem_image, mem_filter] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact (e.symm i).2)
  refine ⟨-w, c, fun i => ?_⟩
  have hi := hwc (x i) (e.symm i).2
  have hmem : x i ∈ (univ.filter fun j => j ∉ T').image x ↔ i ∉ T' := by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hji⟩
      have : j = i := e.symm.injective (Subtype.ext hji)
      rwa [← this]
    · intro hi
      exact ⟨i, hi, rfl⟩
  rw [hmem] at hi
  rw [inner_neg_left]
  constructor
  · intro h0
    by_contra hiT
    have := hi.mpr hiT
    linarith
  · intro hiT
    have := hi.not.mpr (not_not.mpr hiT)
    push Not at this
    linarith

end Affine

/-- `lem:vc-halfspace` in `ℝ^d`: no `d + 2` points of `EuclideanSpace ℝ (Fin d)` are shattered
by affine halfspaces. -/
theorem exists_not_halfspace_pattern_euclidean {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hS : S.card = d + 2) :
    ∃ T ⊆ S, ∀ (w : EuclideanSpace ℝ (Fin d)) (c : ℝ), ¬ ∀ v ∈ S, (0 < inner ℝ w v + c ↔ v ∈ T) :=
  exists_not_halfspace_pattern S (by rw [hS, finrank_euclideanSpace_fin])
