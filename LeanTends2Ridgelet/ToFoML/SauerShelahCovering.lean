import Mathlib
import Architect
import FoML.Entropy.Dudley
import LeanTends2Ridgelet.ToFoML.PseudoDimension

/-!
# Covering numbers from the pseudo-dimension, and Dudley bounds (material for FoML)

Let `F : ι → 𝒳 → ℝ` be a class with `|F i (S k)| ≤ 1` on the sample `S : Fin N → 𝒳` and with
pseudo-dimension at most `d` (`PdimLE F d`).

* **Sauer–Shelah covering bound** (`coveringNumber_le_of_pdimLE`): the `L²(P_N)` covering
  number of the class on the sample satisfies
  `N(ε, F, L²(P_N)) ≤ (N(⌊2/ε⌋₊ + 1) + 1)^d` (`≤ (4N/ε)^d` for `ε ≤ 1`).  Proof: round the
  values to the grid `−1 + jε`, `0 ≤ j ≤ ⌊2/ε⌋₊`; two functions with the same level sets
  `{(k, j) : −1 + jε ≤ F i (S k)}` are `ε`-close in every coordinate; the family of level
  sets, a set family on the `N(⌊2/ε⌋₊+1)` points `(k, j)`, has VC dimension at most `d` (a
  shattered set of pairs is a pseudo-shattered family of points `(S k, −1 + jε)`), and the
  Sauer–Shelah–Perles lemma (Mathlib's `Finset.card_shatterer_le_sum_vcDim`) bounds its size by
  `∑_{k ≤ d} C(n, k) ≤ (n + 1)^d`.  Haussler's `N`-free bound `e(d+1)(2e/ε)^d` is *not*
  proved here; the present bound carries a factor `log N` into the rates.
* **Product classes** (`coveringNumber_pairProduct_le`): `N(ε, F·G) ≤ N(ε/2, F) N(ε/2, G)` for
  classes bounded by one (the paper's proof (b) of `lem:psi-complexity`).
* **Dudley bookkeeping** (`empiricalRademacherComplexity_le_of_coveringNumber_le`): a covering
  bound `N(x) ≤ (A/x)^d` on `(0, 1/2]` gives, through FoML's `dudley_entropy_integral_abs`,
  `\hatRad_N(F) ≤ 4α + (6/√N) √(d log(2A/α))` for every `0 < α < 1/2`; with `α = 1/(4√N)`,
  `\hatRad_N(F) ≤ 18 √(d log(N+1)/N)` for a class of pseudo-dimension `d`
  (`empiricalRademacherComplexity_le_of_pdimLE`) and
  `\hatRad_N(F·G) ≤ 26 √(d log(N+1)/N)` for the product of two such classes
  (`empiricalRademacherComplexity_pairProduct_le_of_pdimLE`).

Everything is stated in the top-level namespace, as in FoML.
-/

open scoped BigOperators
open Finset

universe u v w

variable {ι : Type u} {𝒳 : Type v} {N : ℕ}

/-! ### Rounding to a grid -/

/-- Two numbers of `[−1, 1]` with the same level sets on the grid `−1 + jε`, `0 ≤ j ≤ ⌊2/ε⌋₊`,
are less than `ε` apart (one direction). -/
private theorem lt_add_of_forall_level_iff {ε v v' : ℝ} (hε : 0 < ε) (hv : |v| ≤ 1)
    (hv' : |v'| ≤ 1)
    (h : ∀ j : ℕ, j ≤ ⌊2 / ε⌋₊ → (-1 + j * ε ≤ v ↔ -1 + j * ε ≤ v')) : v' < v + ε := by
  set M := ⌊2 / ε⌋₊ with hM
  set j₀ := ⌊(v + 1) / ε⌋₊ with hj₀def
  have hv1 : 0 ≤ (v + 1) / ε := div_nonneg (by linarith [(abs_le.mp hv).1]) hε.le
  have hj₀ : -1 + j₀ * ε ≤ v := by
    have := Nat.floor_le hv1
    rw [le_div_iff₀ hε] at this
    linarith
  have hj₀' : v < -1 + (j₀ + 1) * ε := by
    have := Nat.lt_floor_add_one ((v + 1) / ε)
    rw [div_lt_iff₀ hε] at this
    linarith
  by_cases hMj : j₀ + 1 ≤ M
  · have h1 := h (j₀ + 1) hMj
    push_cast at h1
    have : ¬ (-1 + ((j₀ : ℝ) + 1) * ε ≤ v) := not_le.mpr hj₀'
    rw [h1] at this
    push Not at this
    linarith
  · push Not at hMj
    have hM' : (M : ℝ) ≤ j₀ := by exact_mod_cast Nat.lt_succ_iff.mp hMj
    have h2 : 2 / ε < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hε] at h2
    have : v' ≤ 1 := (abs_le.mp hv').2
    nlinarith

/-- Two numbers of `[−1, 1]` with the same level sets on the grid `−1 + jε`, `0 ≤ j ≤ ⌊2/ε⌋₊`,
are less than `ε` apart. -/
theorem abs_sub_lt_of_forall_level_iff {ε v v' : ℝ} (hε : 0 < ε) (hv : |v| ≤ 1) (hv' : |v'| ≤ 1)
    (h : ∀ j : ℕ, j ≤ ⌊2 / ε⌋₊ → (-1 + j * ε ≤ v ↔ -1 + j * ε ≤ v')) : |v - v'| < ε := by
  rw [abs_sub_lt_iff]
  constructor
  · linarith [lt_add_of_forall_level_iff hε hv' hv fun j hj => (h j hj).symm]
  · linarith [lt_add_of_forall_level_iff hε hv hv' h]

/-! ### Level sets and the Sauer–Shelah bound -/

section LevelSets

variable (F : ι → 𝒳 → ℝ) (S : Fin N → 𝒳)

/-- The level set `A_i = {(k, j) : −1 + jε ≤ F i (S k)}` of the function `F i` on the sample,
on the grid `−1 + jε`, `0 ≤ j ≤ M`. -/
noncomputable def levelSet (ε : ℝ) (M : ℕ) (i : ι) : Finset (Fin N × Fin (M + 1)) :=
  univ.filter fun p => -1 + ((p.2 : ℕ) : ℝ) * ε ≤ F i (S p.1)

theorem mem_levelSet {ε : ℝ} {M : ℕ} {i : ι} {p : Fin N × Fin (M + 1)} :
    p ∈ levelSet F S ε M i ↔ -1 + ((p.2 : ℕ) : ℝ) * ε ≤ F i (S p.1) := by
  simp [levelSet]

open scoped Classical in
/-- The family of realized level sets `{A_i : i ∈ ι}`, a set family on `Fin N × Fin (M + 1)`. -/
noncomputable def levelFamily (ε : ℝ) (M : ℕ) : Finset (Finset (Fin N × Fin (M + 1))) :=
  univ.filter fun A => ∃ i, levelSet F S ε M i = A

theorem levelSet_mem_levelFamily (ε : ℝ) (M : ℕ) (i : ι) :
    levelSet F S ε M i ∈ levelFamily F S ε M := by
  classical
  simp [levelFamily]

theorem exists_levelSet_eq_of_mem_levelFamily {ε : ℝ} {M : ℕ} {A : Finset (Fin N × Fin (M + 1))}
    (hA : A ∈ levelFamily F S ε M) : ∃ i, levelSet F S ε M i = A := by
  classical
  simpa [levelFamily] using hA

/-- A set of pairs `(k, j)` shattered by the level sets is a family of points `(S k, −1 + jε)`
pseudo-shattered by `F`; hence **the VC dimension of the level-set family is at most the
pseudo-dimension of `F`**. -/
theorem vcDim_levelFamily_le {d : ℕ} (hpd : PdimLE F d) (ε : ℝ) (M : ℕ) :
    (levelFamily F S ε M).vcDim ≤ d := by
  classical
  unfold Finset.vcDim
  rw [Finset.sup_le_iff]
  intro s hs
  rw [Finset.mem_shatterer] at hs
  let e := s.equivFin
  let emb : Fin s.card ↪ Fin N × Fin (M + 1) :=
    ⟨fun k => (e.symm k).1, fun a b hab => e.symm.injective (Subtype.ext hab)⟩
  refine hpd s.card (fun k => S (e.symm k).1.1) (fun k => -1 + (((e.symm k).1.2 : ℕ) : ℝ) * ε)
    fun T => ?_
  obtain ⟨u, hu, hsu⟩ := hs (t := T.map emb) (by
    intro p hp
    rw [mem_map] at hp
    obtain ⟨k, _, rfl⟩ := hp
    exact (e.symm k).2)
  obtain ⟨i, rfl⟩ := exists_levelSet_eq_of_mem_levelFamily F S hu
  refine ⟨i, fun k => ?_⟩
  have hk : (e.symm k).1 ∈ s ∩ levelSet F S ε M i ↔ (e.symm k).1 ∈ T.map emb := by rw [hsu]
  rw [mem_inter, mem_map, mem_levelSet] at hk
  constructor
  · intro hle
    obtain ⟨a, ha, hak⟩ := hk.mp ⟨(e.symm k).2, hle⟩
    have : a = k := emb.injective hak
    rwa [← this]
  · intro hkT
    exact (hk.mpr ⟨k, hkT, rfl⟩).2

/-- `∑_{k ≤ d} C(n, k) ≤ (n + 1)^d`. -/
theorem sum_choose_Iic_le_pow (n d : ℕ) : ∑ k ∈ Iic d, n.choose k ≤ (n + 1) ^ d := by
  have hIic : Iic d = range (d + 1) := by
    ext k
    simp
  rw [hIic, add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  calc n.choose k ≤ n ^ k := Nat.choose_le_pow n k
    _ = n ^ k * 1 ^ (d - k) * 1 := by simp
    _ ≤ n ^ k * 1 ^ (d - k) * d.choose k :=
        Nat.mul_le_mul_left _ (Nat.choose_pos (Nat.lt_succ_iff.mp hk))

/-- **Sauer–Shelah**: the family of level sets of a class of pseudo-dimension at most `d` on the
`N(M+1)` grid points has at most `(N(M+1) + 1)^d` members. -/
theorem card_levelFamily_le {d : ℕ} (hpd : PdimLE F d) (ε : ℝ) (M : ℕ) :
    (levelFamily F S ε M).card ≤ (N * (M + 1) + 1) ^ d := by
  classical
  calc (levelFamily F S ε M).card ≤ (levelFamily F S ε M).shatterer.card :=
        card_le_card_shatterer _
    _ ≤ ∑ k ∈ Iic (levelFamily F S ε M).vcDim,
          (Fintype.card (Fin N × Fin (M + 1))).choose k := card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic d, (N * (M + 1)).choose k := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact sum_le_sum_of_subset (Iic_subset_Iic.mpr (vcDim_levelFamily_le F S hpd ε M))
    _ ≤ (N * (M + 1) + 1) ^ d := sum_choose_Iic_le_pow _ _

end LevelSets

/-! ### Covering numbers of the empirical function space -/

section Covering

variable (F : ι → 𝒳 → ℝ) (S : Fin N → 𝒳)

/-- A coordinatewise strict bound on the sample gives a strict bound on the empirical
distance. -/
theorem empiricalDist_lt_of_abs_sub_lt {ε : ℝ} (hε : 0 < ε) (f g : 𝒳 → ℝ)
    (h : ∀ k, |f (S k) - g (S k)| < ε) : empiricalDist S f g < ε := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simpa [empiricalDist, empiricalNorm] using hε
  · haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨k₀, -, hk₀⟩ :=
      Finset.exists_max_image univ (fun k => |f (S k) - g (S k)|) univ_nonempty
    exact lt_of_le_of_lt
      (empiricalDist_le_of_abs_sub_le hN S f g (abs_nonneg _) fun k => hk₀ k (mem_univ _))
      (h k₀)

/-- **An explicit `ε`-cover from the level sets**: choosing one representative per realized
level set gives an internal `ε`-cover of the empirical function space with at most
`(N(⌊2/ε⌋₊ + 1) + 1)^d` centers. -/
theorem exists_cover_of_pdimLE {d : ℕ} (hpd : PdimLE F d) (hF : ∀ i k, |F i (S k)| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (EmpiricalFunctionSpace F S), t.card ≤ (N * (⌊2 / ε⌋₊ + 1) + 1) ^ d ∧
      (Set.univ : Set (EmpiricalFunctionSpace F S)) ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  classical
  set M := ⌊2 / ε⌋₊ with hM
  have hrep : ∀ A ∈ levelFamily F S ε M, ∃ i, levelSet F S ε M i = A :=
    fun A hA => exists_levelSet_eq_of_mem_levelFamily F S hA
  choose rep hrep using hrep
  refine ⟨(levelFamily F S ε M).attach.image
    fun A => (⟨rep A.1 A.2⟩ : EmpiricalFunctionSpace F S), ?_, ?_⟩
  · exact card_image_le.trans (card_attach.le.trans (card_levelFamily_le F S hpd ε M))
  · intro q _
    have hA := levelSet_mem_levelFamily F S ε M q.index
    rw [Set.mem_iUnion₂]
    refine ⟨⟨rep _ hA⟩, mem_image.mpr ⟨⟨_, hA⟩, mem_attach _ _, rfl⟩, ?_⟩
    rw [Metric.mem_ball]
    change empiricalDist S (F q.index) (F (rep (levelSet F S ε M q.index) hA)) < ε
    have hlev := hrep _ hA
    refine empiricalDist_lt_of_abs_sub_lt S hε _ _ fun k => ?_
    refine abs_sub_lt_of_forall_level_iff hε (hF _ k) (hF _ k) fun j hj => ?_
    have hmem : ((k, ⟨j, Nat.lt_succ_of_le hj⟩) : Fin N × Fin (M + 1)) ∈
        levelSet F S ε M (rep (levelSet F S ε M q.index) hA) ↔
        ((k, ⟨j, Nat.lt_succ_of_le hj⟩) : Fin N × Fin (M + 1)) ∈ levelSet F S ε M q.index := by
      rw [hlev]
    rw [mem_levelSet, mem_levelSet] at hmem
    exact hmem.symm

/-- A class bounded by one on the sample and of finite pseudo-dimension is totally bounded in the
empirical pseudometric. -/
theorem totallyBounded_of_pdimLE {d : ℕ} (hpd : PdimLE F d) (hF : ∀ i k, |F i (S k)| ≤ 1) :
    TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, -, ht⟩ := exists_cover_of_pdimLE F S hpd hF hε
  exact ⟨t, t.finite_toSet, by simpa using ht⟩

/-- **Sauer–Shelah covering bound**: `N(ε, F, L²(P_N)) ≤ (N(⌊2/ε⌋₊ + 1) + 1)^d` for a class of
pseudo-dimension at most `d` bounded by one on the sample. -/
@[blueprint "lem:sauer-shelah-covering"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample $S_1,\dots,S_N$ and
    $\operatorname{Pdim}(F)\le d$. For every $\eps>0$ the $L_2(P_N)$ covering number of $F$
    on the sample satisfies
    $\mathcal N(\eps,F,L_2(P_N))\le\bigl(N(\lfloor2/\eps\rfloor+1)+1\bigr)^d$;
    in particular $\mathcal N(\eps,F,L_2(P_N))\le(4N/\eps)^d$ for $0<\eps\le1$, $N\ge1$. -/)
  (proof := /-- Round the values to the grid $-1+j\eps$, $0\le j\le M:=\lfloor2/\eps\rfloor$.
    Two functions with the same level sets $A_i=\{(k,j):-1+j\eps\le F_i(S_k)\}$ differ by less
    than $\eps$ in every coordinate, so one representative per realized level set is an
    $\eps$-cover. A set of pairs $(k,j)$ shattered by $\{A_i\}$ is a family of points
    $(S_k,-1+j\eps)$ pseudo-shattered by $F$, so the VC dimension of $\{A_i\}$ is at most $d$,
    and the Sauer--Shelah--Perles lemma gives
    $|\{A_i\}|\le\sum_{k\le d}\binom{N(M+1)}{k}\le(N(M+1)+1)^d$. -/)]
theorem coveringNumber_le_of_pdimLE {d : ℕ} (hpd : PdimLE F d) (hF : ∀ i k, |F i (S k)| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    coveringNumber (totallyBounded_of_pdimLE F S hpd hF) ε ≤ (N * (⌊2 / ε⌋₊ + 1) + 1) ^ d := by
  obtain ⟨t, htc, ht⟩ := exists_cover_of_pdimLE F S hpd hF hε
  exact (coveringNumber_le_card_of_cover _ hε t ht).trans htc

/-- The elementary estimate `N(⌊2/ε⌋₊ + 1) + 1 ≤ 4N/ε` for `0 < ε ≤ 1` and `N ≥ 1`. -/
theorem grid_card_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 1 ≤ (N : ℝ)) :
    ((N * (⌊2 / ε⌋₊ + 1) + 1 : ℕ) : ℝ) ≤ 4 * N / ε := by
  have hu : 2 ≤ 2 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hfl : (⌊2 / ε⌋₊ : ℝ) ≤ 2 / ε := Nat.floor_le (by positivity)
  have h4 : 4 * (N : ℝ) / ε = 2 * N * (2 / ε) := by
    field_simp
    ring
  rw [h4]
  push_cast
  nlinarith

/-- The real form of the Sauer–Shelah covering bound: `N(ε, F, L²(P_N)) ≤ (4N/ε)^d` for
`0 < ε ≤ 1`, `N ≥ 1`. -/
theorem coveringNumber_le_pow_of_pdimLE {d : ℕ} (hpd : PdimLE F d) (hF : ∀ i k, |F i (S k)| ≤ 1)
    (hN : 1 ≤ (N : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((coveringNumber (totallyBounded_of_pdimLE F S hpd hF) ε : ℕ) : ℝ) ≤ (4 * N / ε) ^ d := by
  calc ((coveringNumber (totallyBounded_of_pdimLE F S hpd hF) ε : ℕ) : ℝ)
      ≤ (((N * (⌊2 / ε⌋₊ + 1) + 1) ^ d : ℕ) : ℝ) := by
        exact_mod_cast coveringNumber_le_of_pdimLE F S hpd hF hε
    _ = (((N * (⌊2 / ε⌋₊ + 1) + 1 : ℕ) : ℝ)) ^ d := by push_cast; ring
    _ ≤ (4 * N / ε) ^ d := pow_le_pow_left₀ (by positivity) (grid_card_le hε hε1 hN) d

end Covering

/-! ### Product classes -/

section Product

variable {κ : Type w} (F : ι → 𝒳 → ℝ) (G : κ → 𝒳 → ℝ) (S : Fin N → 𝒳)

/-- The product class `{F i · G j : (i, j) ∈ ι × κ}`. -/
def pairProduct : ι × κ → 𝒳 → ℝ := fun p x => F p.1 x * G p.2 x

@[simp] theorem pairProduct_apply (p : ι × κ) (x : 𝒳) :
    pairProduct F G p x = F p.1 x * G p.2 x := rfl

/-- The empirical norm of `|g|` is that of `g`. -/
theorem empiricalNorm_abs (g : 𝒳 → ℝ) :
    empiricalNorm S (fun x => |g x|) = empiricalNorm S g := by
  simp [empiricalNorm, sq_abs]

/-- The triangle inequality for the empirical norm. -/
theorem empiricalNorm_add_le (g h : 𝒳 → ℝ) :
    empiricalNorm S (g + h) ≤ empiricalNorm S g + empiricalNorm S h := by
  have := (empiricalPMet S).dist_triangle (g + h) h 0
  change empiricalDist S (g + h) 0 ≤ empiricalDist S (g + h) h + empiricalDist S h 0 at this
  simpa [empiricalDist] using this

/-- Monotonicity of the empirical norm under pointwise domination on the sample. -/
theorem empiricalNorm_le_of_abs_le_abs (f g : 𝒳 → ℝ) (h : ∀ k, |f (S k)| ≤ |g (S k)|) :
    empiricalNorm S f ≤ empiricalNorm S g := by
  unfold empiricalNorm
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro k _
  rw [← sq_abs (f (S k)), ← sq_abs (g (S k))]
  exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2

/-- `‖f‖_{L²(P_N)} ≤ ‖g‖_{L²(P_N)} + ‖h‖_{L²(P_N)}` when `|f| ≤ |g| + |h|` on the sample. -/
theorem empiricalNorm_le_add_of_abs_le (f g h : 𝒳 → ℝ)
    (hfg : ∀ k, |f (S k)| ≤ |g (S k)| + |h (S k)|) :
    empiricalNorm S f ≤ empiricalNorm S g + empiricalNorm S h := by
  calc empiricalNorm S f ≤ empiricalNorm S ((fun x => |g x|) + fun x => |h x|) := by
        apply empiricalNorm_le_of_abs_le_abs
        intro k
        exact (hfg k).trans (le_abs_self _)
    _ ≤ empiricalNorm S (fun x => |g x|) + empiricalNorm S (fun x => |h x|) :=
        empiricalNorm_add_le S _ _
    _ = empiricalNorm S g + empiricalNorm S h := by rw [empiricalNorm_abs, empiricalNorm_abs]

/-- `‖F_a G_b − F_{a'} G_{b'}‖_{L²(P_N)} ≤ ‖F_a − F_{a'}‖_{L²(P_N)} + ‖G_b − G_{b'}‖_{L²(P_N)}`
for classes bounded by one on the sample. -/
theorem empiricalDist_pairProduct_le (hF : ∀ i k, |F i (S k)| ≤ 1) (hG : ∀ j k, |G j (S k)| ≤ 1)
    (a a' : ι) (b b' : κ) :
    empiricalDist S (pairProduct F G (a, b)) (pairProduct F G (a', b')) ≤
      empiricalDist S (F a) (F a') + empiricalDist S (G b) (G b') := by
  simp only [empiricalDist]
  apply empiricalNorm_le_add_of_abs_le
  intro k
  simp only [Pi.sub_apply, pairProduct_apply]
  have h1 : F a (S k) * G b (S k) - F a' (S k) * G b' (S k) =
      (F a (S k) - F a' (S k)) * G b (S k) + F a' (S k) * (G b (S k) - G b' (S k)) := by ring
  rw [h1]
  calc |(F a (S k) - F a' (S k)) * G b (S k) + F a' (S k) * (G b (S k) - G b' (S k))|
      ≤ |(F a (S k) - F a' (S k)) * G b (S k)| + |F a' (S k) * (G b (S k) - G b' (S k))| :=
        abs_add_le _ _
    _ = |F a (S k) - F a' (S k)| * |G b (S k)| + |F a' (S k)| * |G b (S k) - G b' (S k)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |F a (S k) - F a' (S k)| * 1 + 1 * |G b (S k) - G b' (S k)| := by
        gcongr
        · exact hG b k
        · exact hF a' k
    _ = |F a (S k) - F a' (S k)| + |G b (S k) - G b' (S k)| := by ring

/-- **Product of covers**: `ε/2`-covers of `F` and `G` give an `ε`-cover of `F · G` of the
product size (the paper's proof (b) of `lem:psi-complexity`). -/
theorem exists_cover_pairProduct (hF : ∀ i k, |F i (S k)| ≤ 1) (hG : ∀ j k, |G j (S k)| ≤ 1)
    (htF : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)))
    (htG : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace G S))) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (EmpiricalFunctionSpace (pairProduct F G) S),
      t.card ≤ coveringNumber htF (ε / 2) * coveringNumber htG (ε / 2) ∧
      (Set.univ : Set (EmpiricalFunctionSpace (pairProduct F G) S)) ⊆
        ⋃ y ∈ t, Metric.ball y ε := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  let tF := coveringFinset htF hε2
  let tG := coveringFinset htG hε2
  refine ⟨(tF ×ˢ tG).image fun p =>
    (⟨(p.1.index, p.2.index)⟩ : EmpiricalFunctionSpace (pairProduct F G) S), ?_, ?_⟩
  · calc _ ≤ (tF ×ˢ tG).card := card_image_le
      _ = tF.card * tG.card := card_product _ _
      _ = _ := by rw [coveringFinset_card, coveringFinset_card]
  · intro q _
    have ha := coveringFinset_cover htF hε2
      (Set.mem_univ (⟨q.index.1⟩ : EmpiricalFunctionSpace F S))
    have hb := coveringFinset_cover htG hε2
      (Set.mem_univ (⟨q.index.2⟩ : EmpiricalFunctionSpace G S))
    rw [Set.mem_iUnion₂] at ha hb
    obtain ⟨ya, hya, hya'⟩ := ha
    obtain ⟨yb, hyb, hyb'⟩ := hb
    rw [Set.mem_iUnion₂]
    refine ⟨⟨(ya.index, yb.index)⟩,
      mem_image.mpr ⟨(ya, yb), mem_product.mpr ⟨hya, hyb⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball] at hya' hyb' ⊢
    change empiricalDist S (F q.index.1) (F ya.index) < ε / 2 at hya'
    change empiricalDist S (G q.index.2) (G yb.index) < ε / 2 at hyb'
    change empiricalDist S (pairProduct F G (q.index.1, q.index.2))
      (pairProduct F G (ya.index, yb.index)) < ε
    calc empiricalDist S (pairProduct F G (q.index.1, q.index.2))
          (pairProduct F G (ya.index, yb.index))
        ≤ empiricalDist S (F q.index.1) (F ya.index) + empiricalDist S (G q.index.2) (G yb.index) :=
          empiricalDist_pairProduct_le F G S hF hG _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hya' hyb'
      _ = ε := add_halves ε

/-- The product of two totally bounded classes bounded by one is totally bounded. -/
theorem totallyBounded_pairProduct (hF : ∀ i k, |F i (S k)| ≤ 1) (hG : ∀ j k, |G j (S k)| ≤ 1)
    (htF : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)))
    (htG : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace G S))) :
    TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (pairProduct F G) S)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, -, ht⟩ := exists_cover_pairProduct F G S hF hG htF htG hε
  exact ⟨t, t.finite_toSet, by simpa using ht⟩

/-- **Covering numbers of a product class**: `N(ε, F·G) ≤ N(ε/2, F) · N(ε/2, G)`. -/
@[blueprint "lem:covering-product"
  (statement := /-- Let $F$, $G$ be classes with $|F_i(S_k)|,|G_j(S_k)|\le1$ on the sample.
    Then $\mathcal N(\eps,F\cdot G,L_2(P_N))\le\mathcal N(\eps/2,F,L_2(P_N))\,
    \mathcal N(\eps/2,G,L_2(P_N))$, where $F\cdot G=\{F_iG_j\}$. -/)
  (proof := /-- $|F_iG_j-F_{i'}G_{j'}|\le|F_i-F_{i'}|\,|G_j|+|F_{i'}|\,|G_j-G_{j'}|
    \le|F_i-F_{i'}|+|G_j-G_{j'}|$ pointwise, hence
    $\|F_iG_j-F_{i'}G_{j'}\|_{L_2(P_N)}\le\|F_i-F_{i'}\|_{L_2(P_N)}+\|G_j-G_{j'}\|_{L_2(P_N)}$,
    and the products of the centers of $\eps/2$-covers form an $\eps$-cover. -/)]
theorem coveringNumber_pairProduct_le (hF : ∀ i k, |F i (S k)| ≤ 1)
    (hG : ∀ j k, |G j (S k)| ≤ 1)
    (htF : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)))
    (htG : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace G S))) {ε : ℝ} (hε : 0 < ε) :
    coveringNumber (totallyBounded_pairProduct F G S hF hG htF htG) ε ≤
      coveringNumber htF (ε / 2) * coveringNumber htG (ε / 2) := by
  obtain ⟨t, htc, ht⟩ := exists_cover_pairProduct F G S hF hG htF htG hε
  exact (coveringNumber_le_card_of_cover _ hε t ht).trans htc

end Product

/-! ### Dudley bookkeeping -/

section Dudley

variable [Nonempty ι] (F : ι → 𝒳 → ℝ) (S : Fin N → 𝒳)

/-- The pointwise bound of the entropy integrand: on `[α, 1/2]`, a covering bound
`N(x) ≤ (A/x)^d` gives `log(2 N(x)) ≤ d log(2A/α)`. -/
private theorem log_coveringNumber_signSymmetrization_le
    (htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S))) {A : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hA : 0 < A)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ((coveringNumber htb x : ℕ) : ℝ) ≤ (A / x) ^ d)
    {α x : ℝ} (hα : 0 < α) (hαx : α ≤ x) (hx : x ≤ 1 / 2) :
    Real.log (coveringNumber (signSymmetrization_totallyBounded (F := F) (S := S) htb) x) ≤
      d * Real.log (2 * A / α) := by
  have hx0 : 0 < x := hα.trans_le hαx
  have hpos : 0 < ((coveringNumber (signSymmetrization_totallyBounded (F := F) (S := S) htb) x :
      ℕ) : ℝ) := by
    exact_mod_cast coveringNumber_nonzero Set.univ_nonempty _ hx0
  rw [← Real.log_pow]
  apply Real.log_le_log hpos
  calc ((coveringNumber (signSymmetrization_totallyBounded (F := F) (S := S) htb) x : ℕ) : ℝ)
      ≤ 2 * ((coveringNumber htb x : ℕ) : ℝ) := by
        exact_mod_cast coveringNumber_signSymmetrization_le_two_mul htb hx0
    _ ≤ 2 * (A / x) ^ d := by gcongr; exact hcov x hx0 hx
    _ ≤ 2 * (A / α) ^ d := by gcongr
    _ ≤ 2 ^ d * (A / α) ^ d := by
        gcongr
        exact le_self_pow₀ (by norm_num) (by omega)
    _ = (2 * A / α) ^ d := by rw [← mul_pow, mul_div_assoc]

/-- **Dudley's entropy integral with a polynomial covering bound.**  If
`N(x, F, L²(P_N)) ≤ (A/x)^d` for `0 < x ≤ 1/2` (`d ≥ 1`) and `|F i (S k)| ≤ 1`, then for every
`0 < α < 1/2`, `\hatRad_N(F) ≤ 4α + (6/√N) √(d log(2A/α))`.  (FoML's
`dudley_entropy_integral_abs` with `c = 1`, the covering numbers of the sign-symmetrized class
bounded by `2 N(x) ≤ (2A/α)^d` on `[α, 1/2]`.) -/
@[blueprint "lem:dudley-polynomial-covering"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample and suppose
    $\mathcal N(x,F,L_2(P_N))\le(A/x)^d$ for $0<x\le1/2$, with $d\ge1$, $A>0$. Then for every
    $0<\alpha<1/2$,
    $\hatRad_N(F)\le4\alpha+\frac6{\sqrt N}\sqrt{d\log(2A/\alpha)}$
    (absolute convention). -/)
  (proof := /-- Dudley's entropy integral in FoML's form,
    $\hatRad_N(F)\le4\alpha+\frac{12}{\sqrt N}\int_\alpha^{1/2}
    \sqrt{\log\mathcal N(x,F\cup-F,L_2(P_N))}\dd x$, with
    $\mathcal N(x,F\cup-F)\le2\mathcal N(x,F)\le2(A/\alpha)^d\le(2A/\alpha)^d$ on $[\alpha,1/2]$
    and $\int_\alpha^{1/2}\dd x\le1/2$. -/)]
theorem empiricalRademacherComplexity_le_of_coveringNumber_le (hN : 0 < N)
    (hF : ∀ i k, |F i (S k)| ≤ 1)
    (htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S))) {A : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hA : 0 < A)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ((coveringNumber htb x : ℕ) : ℝ) ≤ (A / x) ^ d)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    empiricalRademacherComplexity N F S ≤
      4 * α + 6 / √(N : ℝ) * √(d * Real.log (2 * A / α)) := by
  have cs : ∀ i, empiricalNorm S (F i) ≤ 1 := fun i =>
    empiricalNorm_le_of_abs_le hN S (F i) zero_le_one (hF i)
  /-- Step 1: FoML's Dudley integral with `c = 1`. -/
  have hdud := dudley_entropy_integral_abs (c := 1) hα htb hN cs (by linarith)
  set htb' := signSymmetrization_totallyBounded (F := F) (S := S) htb with htb'_def
  set g : ℝ → ℝ := fun x => √(Real.log (coveringNumber htb' x)) with hg
  set C : ℝ := √(d * Real.log (2 * A / α)) with hC
  /-- Step 2: the integrand is antitone (hence integrable) and bounded by `C` on `[α, 1/2]`. -/
  have hanti : AntitoneOn g (Set.uIcc α (1 / 2)) := by
    intro a ha b hb hab
    rw [Set.uIcc_of_lt hα2] at ha hb
    have ha0 : 0 < a := hα.trans_le ha.1
    have hb0 : 0 < b := ha0.trans_le hab
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log
    · exact_mod_cast coveringNumber_nonzero Set.univ_nonempty htb' hb0
    · exact_mod_cast coveringNumber_antitone htb' ha0 hb0 hab
  have hint : ∫ x in α..(1 / 2), g x ≤ ∫ _x in α..(1 / 2), C := by
    apply intervalIntegral.integral_mono_on hα2.le hanti.intervalIntegrable
      intervalIntegrable_const
    intro x hx
    exact Real.sqrt_le_sqrt
      (log_coveringNumber_signSymmetrization_le F S htb hd hA hcov hα hx.1 hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  /-- Step 3: assemble, using `1/2 − α ≤ 1/2`. -/
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have h12 : 0 ≤ 12 / √(N : ℝ) := by positivity
  calc empiricalRademacherComplexity N F S
      ≤ 4 * α + 12 / √(N : ℝ) * ∫ x in α..(1 / 2), g x := hdud
    _ ≤ 4 * α + 12 / √(N : ℝ) * ((1 / 2 - α) * C) := by gcongr
    _ ≤ 4 * α + 12 / √(N : ℝ) * (1 / 2 * C) := by gcongr; linarith
    _ = 4 * α + 6 / √(N : ℝ) * C := by ring

/-- The choice `α = 1/(4√N)` in `empiricalRademacherComplexity_le_of_coveringNumber_le` for a
covering bound `N(x) ≤ (BN/x)^d` with `8B ≤ 2^j`:
`\hatRad_N(F) ≤ (1 + 6 √(d (j+2) log(N+1))) / √N`. -/
theorem empiricalRademacherComplexity_le_sqrt_log (hN : 0 < N) (hF : ∀ i k, |F i (S k)| ≤ 1)
    (htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S))) {B : ℝ} {d j : ℕ}
    (hd : 1 ≤ d) (hB : 0 < B) (hBj : 8 * B ≤ 2 ^ j)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      ((coveringNumber htb x : ℕ) : ℝ) ≤ (B * N / x) ^ d) :
    empiricalRademacherComplexity N F S ≤
      (1 + 6 * √(d * (((j : ℝ) + 2) * Real.log (N + 1)))) / √(N : ℝ) := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hsN : 1 ≤ √(N : ℝ) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    simpa using hN1
  have hsN0 : 0 < √(N : ℝ) := by linarith
  set α : ℝ := 1 / (4 * √(N : ℝ)) with hαdef
  have hα : 0 < α := by positivity
  have hα2 : α < 1 / 2 := by
    rw [hαdef, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmain := empiricalRademacherComplexity_le_of_coveringNumber_le F S hN hF htb hd
    (by positivity) hcov hα hα2
  /-- The logarithm: `2BN/α = 8BN√N ≤ 8BN² ≤ 2^j N² ≤ (N+1)^{j+2}`. -/
  have hlog : Real.log (2 * (B * N) / α) ≤ ((j : ℝ) + 2) * Real.log (N + 1) := by
    have h1 : 2 * (B * N) / α = 8 * B * N * √(N : ℝ) := by
      rw [hαdef]
      field_simp
      norm_num
    have h2 : ((j : ℝ) + 2) * Real.log (N + 1) = Real.log (((N : ℝ) + 1) ^ (j + 2)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h1, h2]
    apply Real.log_le_log (by positivity)
    have hsq : √(N : ℝ) ≤ N := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h2j : (2 : ℝ) ^ j ≤ ((N : ℝ) + 1) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
    have hN2 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc 8 * B * N * √(N : ℝ) ≤ 8 * B * N * N := by gcongr
      _ = (8 * B) * (N : ℝ) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ j * (N : ℝ) ^ 2 := by gcongr
      _ ≤ ((N : ℝ) + 1) ^ j * ((N : ℝ) + 1) ^ 2 := by gcongr
      _ = ((N : ℝ) + 1) ^ (j + 2) := by rw [pow_add]
  calc empiricalRademacherComplexity N F S
      ≤ 4 * α + 6 / √(N : ℝ) * √(d * Real.log (2 * (B * N) / α)) := hmain
    _ ≤ 4 * α + 6 / √(N : ℝ) * √(d * (((j : ℝ) + 2) * Real.log (N + 1))) := by gcongr
    _ = (1 + 6 * √(d * (((j : ℝ) + 2) * Real.log (N + 1)))) / √(N : ℝ) := by
        rw [hαdef]
        field_simp

/-- `d log(N+1) ≥ log 2 > 0.64` for `d ≥ 1`, `N ≥ 1`: hence `1 ≤ 1.25 √(d log(N+1))`. -/
private theorem one_le_sqrt_d_log {d : ℕ} (hd : 1 ≤ d) (hN : 0 < N) :
    1 ≤ 1.25 * √(d * Real.log (N + 1)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : Real.log 2 ≤ Real.log (N + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0.64 ≤ (d : ℝ) * Real.log (N + 1) := by
    have := Real.log_two_gt_d9
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ N + 1 by linarith)]
  have : 0.8 ≤ √(d * Real.log (N + 1)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  linarith

/-- **Rademacher complexity of a class of pseudo-dimension `d`, with a logarithmic factor**:
`\hatRad_N(F) ≤ 18 √(d log(N+1) / N)` for `|F i (S k)| ≤ 1`, `PdimLE F d`, `d ≥ 1`, `N ≥ 1`.
(Haussler's `N`-free covering bound would remove the `log(N+1)`.) -/
@[blueprint "lem:rademacher-pdim-log"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample $S_1,\dots,S_N$
    ($N\ge1$) and $\operatorname{Pdim}(F)\le d$, $d\ge1$. Then
    $\hatRad_N(F)\le18\sqrt{d\log(N+1)/N}$. -/)
  (proof := /-- The covering bound $\mathcal N(x,F,L_2(P_N))\le(4N/x)^d$ of
    Lemma~\ref{lem:sauer-shelah-covering} and Lemma~\ref{lem:dudley-polynomial-covering} with
    $\alpha=1/(4\sqrt N)$: $8N/\alpha=32N\sqrt N\le(N+1)^7$, so
    $\hatRad_N(F)\le\bigl(1+6\sqrt{7d\log(N+1)}\bigr)/\sqrt N$, and
    $1\le1.25\sqrt{d\log(N+1)}$, $6\sqrt7\le15.9$. -/)]
theorem empiricalRademacherComplexity_le_of_pdimLE (hN : 0 < N) (hF : ∀ i k, |F i (S k)| ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) (hpd : PdimLE F d) :
    empiricalRademacherComplexity N F S ≤ 18 * √(d * Real.log (N + 1) / N) := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have h := empiricalRademacherComplexity_le_sqrt_log F S hN hF
    (totallyBounded_of_pdimLE F S hpd hF) (B := 4) (j := 5) hd (by norm_num) (by norm_num)
    fun x hx hx2 => coveringNumber_le_pow_of_pdimLE F S hpd hF hN1 hx (by linarith)
  have hsN0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set y := √(d * Real.log (N + 1)) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have h1 : 1 ≤ 1.25 * y := one_le_sqrt_d_log hd hN
  have h7 : √(d * ((((5 : ℕ) : ℝ) + 2) * Real.log (N + 1))) = √7 * y := by
    rw [hy, ← Real.sqrt_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hs7 : √(7 : ℝ) ≤ 2.65 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [h7] at h
  calc empiricalRademacherComplexity N F S ≤ (1 + 6 * (√7 * y)) / √(N : ℝ) := h
    _ ≤ 18 * y / √(N : ℝ) := by
        gcongr
        nlinarith
    _ = 18 * √(d * Real.log (N + 1) / N) := by
        rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))), hy,
          mul_div_assoc]

/-- **Rademacher complexity of a product class, with a logarithmic factor**:
`\hatRad_N(F·G) ≤ 26 √(d log(N+1) / N)` for classes bounded by one on the sample with
pseudo-dimension at most `d ≥ 1`. -/
@[blueprint "lem:rademacher-product-log"
  (statement := /-- Let $F$, $G$ be classes with $|F_i(S_k)|,|G_j(S_k)|\le1$ on the sample
    ($N\ge1$) and $\operatorname{Pdim}(F),\operatorname{Pdim}(G)\le d$, $d\ge1$. Then
    $\hatRad_N(F\cdot G)\le26\sqrt{d\log(N+1)/N}$. -/)
  (proof := /-- Lemma~\ref{lem:covering-product} and Lemma~\ref{lem:sauer-shelah-covering} give
    $\mathcal N(x,F\cdot G,L_2(P_N))\le(8N/x)^{2d}$; Lemma~\ref{lem:dudley-polynomial-covering}
    with $\alpha=1/(4\sqrt N)$ and $16N/\alpha=64N\sqrt N\le(N+1)^8$ gives
    $\hatRad_N(F\cdot G)\le\bigl(1+6\sqrt{16d\log(N+1)}\bigr)/\sqrt N
    =\bigl(1+24\sqrt{d\log(N+1)}\bigr)/\sqrt N$. -/)]
theorem empiricalRademacherComplexity_pairProduct_le_of_pdimLE {κ : Type w} [Nonempty κ]
    (G : κ → 𝒳 → ℝ) (hN : 0 < N) (hF : ∀ i k, |F i (S k)| ≤ 1) (hG : ∀ j k, |G j (S k)| ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) (hpF : PdimLE F d) (hpG : PdimLE G d) :
    empiricalRademacherComplexity N (pairProduct F G) S ≤ 26 * √(d * Real.log (N + 1) / N) := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hFG : ∀ p k, |pairProduct F G p (S k)| ≤ 1 := fun p k => by
    rw [pairProduct_apply, abs_mul]
    exact mul_le_one₀ (hF _ _) (abs_nonneg _) (hG _ _)
  have hcov : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      ((coveringNumber (totallyBounded_pairProduct F G S hF hG
        (totallyBounded_of_pdimLE F S hpF hF) (totallyBounded_of_pdimLE G S hpG hG)) x : ℕ) : ℝ)
        ≤ (8 * N / x) ^ (2 * d) := by
    intro x hx hx2
    have hx2' : x / 2 ≤ 1 := by linarith
    have h8 : 4 * (N : ℝ) / (x / 2) = 8 * N / x := by
      field_simp
      ring
    calc ((coveringNumber (totallyBounded_pairProduct F G S hF hG
          (totallyBounded_of_pdimLE F S hpF hF) (totallyBounded_of_pdimLE G S hpG hG)) x :
            ℕ) : ℝ)
        ≤ ((coveringNumber (totallyBounded_of_pdimLE F S hpF hF) (x / 2) : ℕ) : ℝ) *
            ((coveringNumber (totallyBounded_of_pdimLE G S hpG hG) (x / 2) : ℕ) : ℝ) := by
          exact_mod_cast coveringNumber_pairProduct_le F G S hF hG _ _ hx
      _ ≤ (4 * N / (x / 2)) ^ d * (4 * N / (x / 2)) ^ d := by
          gcongr
          · exact coveringNumber_le_pow_of_pdimLE F S hpF hF hN1 (half_pos hx) hx2'
          · exact coveringNumber_le_pow_of_pdimLE G S hpG hG hN1 (half_pos hx) hx2'
      _ = (8 * N / x) ^ (2 * d) := by rw [h8]; ring
  have h := empiricalRademacherComplexity_le_sqrt_log (pairProduct F G) S hN hFG _ (B := 8)
    (j := 6) (by omega) (by norm_num) (by norm_num) hcov
  have hsN0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set y := √(d * Real.log (N + 1)) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have h1 : 1 ≤ 1.25 * y := one_le_sqrt_d_log hd hN
  have h16 : √(((2 * d : ℕ) : ℝ) * ((((6 : ℕ) : ℝ) + 2) * Real.log (N + 1))) = 4 * y := by
    have h4 : (4 : ℝ) = √16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hy, h4, ← Real.sqrt_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h16] at h
  calc empiricalRademacherComplexity N (pairProduct F G) S ≤ (1 + 6 * (4 * y)) / √(N : ℝ) := h
    _ ≤ 26 * y / √(N : ℝ) := by
        gcongr
        linarith
    _ = 26 * √(d * Real.log (N + 1) / N) := by
        rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))), hy,
          mul_div_assoc]

/-! ### The log-free rate from an `N`-free covering bound

If the covering bound `N(x) ≤ (A/x)^d` holds with an `A` independent of `N` (Haussler's bound),
the entropy integral converges at `0` and the rate is `C √(d/N)` without logarithm. -/

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
theorem Real.sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- `x ↦ 1/√x` is integrable on `[α, 1/2]` for `α > 0`. -/
private theorem intervalIntegrable_one_div_sqrt {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    IntervalIntegrable (fun x : ℝ => 1 / √x) MeasureTheory.volume α (1 / 2) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const Real.continuous_sqrt.continuousOn
  intro x hx
  rw [Set.uIcc_of_lt hα2] at hx
  exact Real.sqrt_ne_zero'.mpr (hα.trans_le hx.1)

/-- `∫_α^{1/2} dx/√x = 2√(1/2) − 2√α ≤ √2`. -/
private theorem integral_one_div_sqrt_le {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ∫ x in α..(1 / 2), 1 / √x ≤ √2 := by
  have hderiv : ∀ x ∈ Set.uIcc α (1 / 2), HasDerivAt (fun x => 2 * √x) (1 / √x) x := by
    intro x hx
    rw [Set.uIcc_of_lt hα2] at hx
    have hx0 : x ≠ 0 := (hα.trans_le hx.1).ne'
    have hsx : √x ≠ 0 := Real.sqrt_ne_zero'.mpr (hα.trans_le hx.1)
    refine ((Real.hasDerivAt_sqrt hx0).const_mul 2).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_one_div_sqrt hα hα2)]
  have h2 : 2 * √(1 / 2) = √2 := by
    rw [one_div, Real.sqrt_inv]
    have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hne : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [inv_eq_one_div, mul_one_div, div_eq_iff hne]
    exact h.symm
  have := Real.sqrt_nonneg α
  linarith

/-- **Dudley's entropy integral with an `N`-free polynomial covering bound** (log-free form):
if `N(x, F, L²(P_N)) ≤ (A/x)^d` for `0 < x ≤ 1/2` (`d ≥ 1`, `2A ≥ 1`) and `|F i (S k)| ≤ 1`,
then for every `0 < α < 1/2`,
`\hatRad_N(F) ≤ 4α + (12/√N) √d (√(log(2A))/2 + √2)`.  The entropy integral is evaluated
through `√(d(log 2A + log(1/x))) ≤ √d (√(log 2A) + 1/√x)` and `∫_α^{1/2} dx/√x ≤ √2`. -/
@[blueprint "lem:dudley-polynomial-covering-logfree"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample and suppose
    $\mathcal N(x,F,L_2(P_N))\le(A/x)^d$ for $0<x\le1/2$, with $d\ge1$ and $2A\ge1$. Then for
    every $0<\alpha<1/2$,
    $\hatRad_N(F)\le4\alpha+\frac{12}{\sqrt N}\sqrt d\Bigl(\tfrac12\sqrt{\log(2A)}+\sqrt2\Bigr)$
    (absolute convention). -/)
  (proof := /-- As in Lemma~\ref{lem:dudley-polynomial-covering}, but the integrand is bounded
    pointwise: $\log\mathcal N(x,F\cup-F)\le d\log(2A/x)=d(\log2A+\log(1/x))$,
    $\sqrt{\log(1/x)}\le\sqrt{1/x}$ (from $\log y\le y-1$), and
    $\int_\alpha^{1/2}x^{-1/2}\dd x=2\sqrt{1/2}-2\sqrt\alpha\le\sqrt2$. -/)]
theorem empiricalRademacherComplexity_le_of_coveringNumber_le' (hN : 0 < N)
    (hF : ∀ i k, |F i (S k)| ≤ 1)
    (htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S))) {A : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hA : 1 ≤ 2 * A)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ((coveringNumber htb x : ℕ) : ℝ) ≤ (A / x) ^ d)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    empiricalRademacherComplexity N F S ≤
      4 * α + 12 / √(N : ℝ) * (√(d : ℝ) * (√(Real.log (2 * A)) / 2 + √2)) := by
  have hA0 : 0 < A := by linarith
  have cs : ∀ i, empiricalNorm S (F i) ≤ 1 := fun i =>
    empiricalNorm_le_of_abs_le hN S (F i) zero_le_one (hF i)
  /-- Step 1: FoML's Dudley integral with `c = 1`. -/
  have hdud := dudley_entropy_integral_abs (c := 1) hα htb hN cs (by linarith)
  set htb' := signSymmetrization_totallyBounded (F := F) (S := S) htb with htb'_def
  set g : ℝ → ℝ := fun x => √(Real.log (coveringNumber htb' x)) with hg
  set L : ℝ := Real.log (2 * A) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hA
  /-- Step 2: the integrand is antitone (hence integrable). -/
  have hanti : AntitoneOn g (Set.uIcc α (1 / 2)) := by
    intro a ha b hb hab
    rw [Set.uIcc_of_lt hα2] at ha hb
    have ha0 : 0 < a := hα.trans_le ha.1
    have hb0 : 0 < b := ha0.trans_le hab
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log
    · exact_mod_cast coveringNumber_nonzero Set.univ_nonempty htb' hb0
    · exact_mod_cast coveringNumber_antitone htb' ha0 hb0 hab
  /-- Step 3: the pointwise bound `g x ≤ √d (√L + 1/√x)` on `[α, 1/2]`. -/
  have hpt : ∀ x ∈ Set.Icc α (1 / 2), g x ≤ √(d : ℝ) * (√L + 1 / √x) := by
    intro x hx
    have hx0 : 0 < x := hα.trans_le hx.1
    have h1 := log_coveringNumber_signSymmetrization_le F S htb hd hA0 hcov hx0 le_rfl hx.2
    have h2 : Real.log (2 * A / x) = L + Real.log (1 / x) := by
      rw [Real.log_div (by positivity) hx0.ne', one_div, Real.log_inv, hL]
      ring
    have hl2 : 0 ≤ Real.log (1 / x) :=
      Real.log_nonneg (one_le_one_div hx0 (hx.2.trans (by norm_num)))
    have hl3 : Real.log (1 / x) ≤ 1 / x := by
      linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0)]
    calc g x ≤ √(d * (L + Real.log (1 / x))) := Real.sqrt_le_sqrt (by rw [← h2]; exact h1)
      _ = √(d : ℝ) * √(L + Real.log (1 / x)) := Real.sqrt_mul (by positivity) _
      _ ≤ √(d : ℝ) * (√L + √(Real.log (1 / x))) := by
          gcongr
          exact Real.sqrt_add_le_add_sqrt hL0 hl2
      _ ≤ √(d : ℝ) * (√L + 1 / √x) := by
          gcongr
          calc √(Real.log (1 / x)) ≤ √(1 / x) := Real.sqrt_le_sqrt hl3
            _ = 1 / √x := by rw [one_div, Real.sqrt_inv, one_div]
  have hsqrt := intervalIntegrable_one_div_sqrt hα hα2
  have hint : ∫ x in α..(1 / 2), g x ≤ ∫ x in α..(1 / 2), √(d : ℝ) * (√L + 1 / √x) := by
    apply intervalIntegral.integral_mono_on hα2.le hanti.intervalIntegrable ?_ hpt
    exact (intervalIntegrable_const.add hsqrt).const_mul _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    hsqrt, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hI := integral_one_div_sqrt_le hα hα2
  /-- Step 4: assemble. -/
  have h12 : 0 ≤ 12 / √(N : ℝ) := by positivity
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hL' : 0 ≤ √L := Real.sqrt_nonneg _
  calc empiricalRademacherComplexity N F S
      ≤ 4 * α + 12 / √(N : ℝ) * ∫ x in α..(1 / 2), g x := hdud
    _ ≤ 4 * α + 12 / √(N : ℝ) *
        (√(d : ℝ) * ((1 / 2 - α) * √L + ∫ x in α..(1 / 2), 1 / √x)) := by gcongr
    _ ≤ 4 * α + 12 / √(N : ℝ) * (√(d : ℝ) * (√L / 2 + √2)) := by
        gcongr
        have : (1 / 2 - α) * √L ≤ √L / 2 := by nlinarith
        linarith

/-- The choice `α = 1/(4√N)` in `empiricalRademacherComplexity_le_of_coveringNumber_le'`:
**the log-free rate** `\hatRad_N(F) ≤ (1 + 6 √(log(2A)) + 12 √2) √(d/N)` from an `N`-free
covering bound `N(x, F, L²(P_N)) ≤ (A/x)^d`. -/
@[blueprint "lem:rademacher-covering-logfree"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample ($N\ge1$) and
    suppose $\mathcal N(x,F,L_2(P_N))\le(A/x)^d$ for $0<x\le1/2$, with $d\ge1$ and $2A\ge1$.
    Then $\hatRad_N(F)\le\bigl(1+6\sqrt{\log(2A)}+12\sqrt2\bigr)\sqrt{d/N}$. -/)
  (proof := /-- Lemma~\ref{lem:dudley-polynomial-covering-logfree} with $\alpha=1/(4\sqrt N)$
    and $\sqrt d\ge1$. -/)]
theorem empiricalRademacherComplexity_le_sqrt_div_of_coveringNumber_le (hN : 0 < N)
    (hF : ∀ i k, |F i (S k)| ≤ 1)
    (htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S))) {A : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hA : 1 ≤ 2 * A)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ((coveringNumber htb x : ℕ) : ℝ) ≤ (A / x) ^ d) :
    empiricalRademacherComplexity N F S ≤
      (1 + 6 * √(Real.log (2 * A)) + 12 * √2) * √((d : ℝ) / N) := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hsN : 1 ≤ √(N : ℝ) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    simpa using hN1
  have hsN0 : 0 < √(N : ℝ) := by linarith
  have hsd : 1 ≤ √(d : ℝ) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    simpa using (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  set α : ℝ := 1 / (4 * √(N : ℝ)) with hαdef
  have hα : 0 < α := by positivity
  have hα2 : α < 1 / 2 := by
    rw [hαdef, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmain := empiricalRademacherComplexity_le_of_coveringNumber_le' F S hN hF htb hd hA hcov
    hα hα2
  set L : ℝ := Real.log (2 * A) with hL
  have hL' : 0 ≤ √L := Real.sqrt_nonneg _
  have hs2 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  calc empiricalRademacherComplexity N F S
      ≤ 4 * α + 12 / √(N : ℝ) * (√(d : ℝ) * (√L / 2 + √2)) := hmain
    _ = (1 + 6 * √L * √(d : ℝ) + 12 * √2 * √(d : ℝ)) / √(N : ℝ) := by
        rw [hαdef]
        field_simp
        ring
    _ ≤ (1 + 6 * √L + 12 * √2) * √(d : ℝ) / √(N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsN0.le
        nlinarith
    _ = (1 + 6 * √L + 12 * √2) * √((d : ℝ) / N) := by
        rw [Real.sqrt_div (by positivity), mul_div_assoc]

end Dudley
