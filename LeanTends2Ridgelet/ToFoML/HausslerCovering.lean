import Mathlib
import Architect
import FoML.Entropy.Dudley
import LeanTends2Ridgelet.ToFoML.SauerShelahCovering

/-!
# Haussler's `N`-free covering bound from the pseudo-dimension (material for FoML)

Let `F : ι → 𝒳 → ℝ` be a class with `|F i (S k)| ≤ 1` on the sample `S : Fin N → 𝒳` and with
pseudo-dimension at most `d ≥ 1` (`PdimLE F d`).  The Sauer–Shelah covering bound of
`ToFoML/SauerShelahCovering.lean`, `N(ε, F, L²(P_N)) ≤ (4N/ε)^d`, carries a factor `N`.  This
module proves an **`N`-free** bound (Haussler 1995; Pollard's subsampling argument, cf.
Anthony–Bartlett, Chapter 18, and van der Vaart–Wellner, Theorem 2.6.7):

* `coveringNumber_le_of_pdimLE_haussler` (`lem:haussler-covering`):
  `N(ε, F, L²(P_N)) ≤ (8/ε)^{6d}` for every `0 < ε ≤ 1`, every `N` and every sample.

The exponent `6d` and the constant `8` are generous (Haussler's sharp bound is
`e(d+1)(2e/ε)^d` in `L¹`); what matters for the rates is the absence of `N`.

**Proof.**
1. *Packing bounds covering* (`coveringNumber_le_of_forall_separated`): a maximal
   `ε`-separated finite set is an `ε`-cover, so it suffices to bound the size `m` of an
   `ε`-separated set `t` in `L²(P_N)`.
2. *Separated pairs are separated on many coordinates*
   (`card_filter_not_le_of_le_empiricalDist`): if `‖f − g‖_{L²(P_N)} ≥ ε` and `|f|, |g| ≤ 1`,
   then `|f − g| ≥ ε/2` on at least `ε²N/8` of the `N` coordinates.
3. *Probabilistic method* (`exists_subsample_escaping`): draw `n` coordinates i.i.d. uniformly
   (all `N^n` maps `K : Fin n → Fin N`, counted with `Fintype`); a fixed pair is missed by at
   most `((1 − ε²/8)N)^n` of them, so if `m²(1 − ε²/8)^n < 1` some `K` separates every pair.
   With `n = ⌊2 log m/p⌋₊ + d + 1`, `p = ε²/8`, this holds since `(1−p)^n ≤ e^{−pn} < m^{−2}`.
4. *Sauer–Shelah on the subsample*: on the `n` points `S (K k)` two functions `ε/2`-apart at
   some coordinate have distinct level sets on the grid `−1 + jε/2`, so
   `m ≤ |{level sets}| ≤ ∑_{k ≤ d} C(n(M+1), k) ≤ (e n (M+1)/d)^d` with `M = ⌊4/ε⌋₊`
   (`sum_choose_Iic_le_exp_pow`, the form of the Sauer–Shelah bound without a factor `d^d`).
5. *Solving for `m`*: with `r = m^{1/(2d)}`, `log m = 2d log r ≤ 2d r`, so
   `n(M+1)/d ≤ 170 r/ε³` and `m ≤ (170e/ε³)^d r^d = (170e/ε³)^d m^{1/2}`, whence
   `m ≤ (170e/ε³)^{2d} ≤ (8/ε)^{6d}`.

Everything is stated in the top-level namespace, as in FoML.
-/

open scoped BigOperators
open Finset

universe u v

variable {ι : Type u} {𝒳 : Type v} {N : ℕ}

/-! ### Packing bounds covering -/

/-- A finite set of a pseudometric space is **`ε`-separated** if distinct points are at distance
at least `ε`. -/
@[blueprint "def:eps-separated"
  (statement := /-- A finite subset $t$ of a pseudometric space is \emph{$\eps$-separated} if
    $d(a,b)\ge\eps$ for all distinct $a,b\in t$. -/)]
def IsEpsSeparated {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (t : Finset X) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ε ≤ dist a b

/-- **A bound on `ε`-separated sets bounds the covering number**: a maximal `ε`-separated finite
subset of `A` is an `ε`-cover of `A` (every point of `A` is within `< ε` of it, else it could
be added), so if every `ε`-separated subset of `A` has at most `B` elements then
`N(ε, A) ≤ B`. -/
@[blueprint "lem:packing-covering"
  (statement := /-- Let $A$ be a totally bounded subset of a pseudometric space and $\eps>0$.
    If every $\eps$-separated finite subset of $A$ has at most $B$ elements, then
    $\mathcal N(\eps,A)\le B$. -/)
  (proof := /-- Take an $\eps$-separated subset $t\subseteq A$ of maximal cardinality
    $n_0\le B$. If some $q\in A$ had $d(q,y)\ge\eps$ for all $y\in t$, then $t\cup\{q\}$ would
    be $\eps$-separated with $n_0+1$ elements. Hence $A\subseteq\bigcup_{y\in t}B(y,\eps)$ and
    $\mathcal N(\eps,A)\le|t|\le B$. -/)]
theorem coveringNumber_le_of_forall_separated {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) {B : ℕ}
    (hsep : ∀ t : Finset X, ↑t ⊆ A → IsEpsSeparated ε t → t.card ≤ B) :
    coveringNumber hA ε ≤ B := by
  classical
  /-- Step 1: an `ε`-separated subset of `A` of maximal cardinality `n₀ ≤ B`. -/
  let P : ℕ → Prop := fun n => ∃ t : Finset X, ↑t ⊆ A ∧ IsEpsSeparated ε t ∧ t.card = n
  have hP0 : P 0 := ⟨∅, by simp, fun a ha => absurd ha (Finset.notMem_empty a), rfl⟩
  obtain ⟨t, htA, htsep, htcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hP0
  /-- Step 2: by maximality, `t` is an `ε`-cover of `A`. -/
  have hcover : A ⊆ ⋃ y ∈ t, Metric.ball y ε := by
    intro q hq
    by_contra hqn
    have hfar : ∀ y ∈ t, ε ≤ dist q y := by
      intro y hy
      by_contra hlt
      push Not at hlt
      exact hqn (Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr hlt⟩)
    have hqt : q ∉ t := fun hqt => by
      have := hfar q hqt
      rw [dist_self] at this
      linarith
    have hins : IsEpsSeparated ε (insert q t) := by
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hfar b hb
      · rw [dist_comm]; exact hfar a ha
      · exact htsep a ha b hb hab
    have hsub : ↑(insert q t) ⊆ A := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hq htA
    have hcard : (insert q t).card = Nat.findGreatest P B + 1 := by
      rw [Finset.card_insert_of_notMem hqt, htcard]
    have hle : Nat.findGreatest P B + 1 ≤ B := by
      have := hsep (insert q t) hsub hins
      omega
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨insert q t, hsub, hins, hcard⟩
  calc coveringNumber hA ε ≤ t.card := coveringNumber_le_card_of_cover hA hε t hcover
    _ = Nat.findGreatest P B := htcard
    _ ≤ B := Nat.findGreatest_le B

/-! ### The probabilistic method: a subsample escaping every bad set -/

/-- **Union bound / probabilistic method.**  Let `B q ⊆ α` (`q ∈ P`) be "bad" sets of size at
most `(1 − p)|α|`.  Among the `|α|^n` maps `K : Fin n → α` (i.i.d. uniform draws), a fixed `q`
has all `K k ∈ B q` for at most `|B q|^n ≤ (1 − p)^n |α|^n` of them; if `|P| (1 − p)^n < 1`,
some `K` escapes every bad set. -/
@[blueprint "lem:subsample-escape"
  (statement := /-- Let $\alpha$ be a nonempty finite set, $P$ a finite index set and
    $B_q\subseteq\alpha$ with $|B_q|\le(1-p)|\alpha|$ for $q\in P$. If
    $|P|(1-p)^n<1$, there is $K\colon[n]\to\alpha$ such that for every $q\in P$ some $K_k$ lies
    outside $B_q$. -/)
  (proof := /-- Double counting: $\sum_K|\{q\in P:K([n])\subseteq B_q\}|
    =\sum_{q\in P}|B_q|^n\le|P|(1-p)^n|\alpha|^n<|\alpha|^n$, so some $K$ has no such $q$. -/)]
theorem exists_subsample_escaping {α β : Type*} [Fintype α] (P : Finset β)
    (B : β → Finset α) {p : ℝ}
    (hB : ∀ q ∈ P, ((B q).card : ℝ) ≤ (1 - p) * Fintype.card α) (n : ℕ)
    (hn : (P.card : ℝ) * (1 - p) ^ n < 1) (hα : 0 < Fintype.card α) :
    ∃ K : Fin n → α, ∀ q ∈ P, ∃ k, K k ∉ B q := by
  classical
  by_contra h
  push Not at h
  /-- Step 1: if every `K` is caught by some `q`, the double count is at least `|α|^n`. -/
  have hlow : Fintype.card α ^ n ≤
      ∑ K : Fin n → α, (P.filter fun q => ∀ k, K k ∈ B q).card := by
    calc Fintype.card α ^ n = ∑ _K : Fin n → α, 1 := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ _ := by
          apply sum_le_sum
          intro K _
          obtain ⟨q, hq, hqK⟩ := h K
          exact Finset.card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hqK⟩⟩
  /-- Step 2: the double count equals `∑_q |B q|^n`. -/
  have hswap : ∑ K : Fin n → α, (P.filter fun q => ∀ k, K k ∈ B q).card =
      ∑ q ∈ P, (B q).card ^ n := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← card_filter]
    have : (univ.filter fun K : Fin n → α => ∀ k, K k ∈ B q) = Fintype.piFinset fun _ => B q := by
      ext K
      simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset_const]
  /-- Step 3: `∑_q |B q|^n ≤ |P| (1 − p)^n |α|^n < |α|^n`. -/
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  have hreal : ((∑ q ∈ P, (B q).card ^ n : ℕ) : ℝ) < ((Fintype.card α ^ n : ℕ) : ℝ) := by
    push_cast
    calc (∑ q ∈ P, ((B q).card : ℝ) ^ n)
        ≤ ∑ _q ∈ P, ((1 - p) * Fintype.card α) ^ n := by
          apply sum_le_sum
          intro q hq
          exact pow_le_pow_left₀ (by positivity) (hB q hq) n
      _ = (P.card * (1 - p) ^ n) * (Fintype.card α : ℝ) ^ n := by
          rw [sum_const, nsmul_eq_mul, mul_pow]
          ring
      _ < 1 * (Fintype.card α : ℝ) ^ n := by
          apply mul_lt_mul_of_pos_right hn
          positivity
      _ = _ := one_mul _
  have hlt := Nat.cast_lt.mp hreal
  rw [hswap] at hlow
  exact absurd hlt (not_lt.mpr hlow)

/-! ### Separated functions are separated on many coordinates -/

section Coordinates

variable (F : ι → 𝒳 → ℝ) (S : Fin N → 𝒳)

/-- If `‖F i − F j‖_{L²(P_N)} ≥ ε` and `|F i|, |F j| ≤ 1` on the sample, then the "bad"
coordinates `k` with `|F i (S k) − F j (S k)| < ε/2` number at most `(1 − ε²/8) N`. -/
@[blueprint "lem:separated-coordinates"
  (statement := /-- Let $|f(S_k)|,|g(S_k)|\le1$ for all $k$ and $\|f-g\|_{L_2(P_N)}\ge\eps$,
    $N\ge1$. Then $|\{k:|f(S_k)-g(S_k)|<\eps/2\}|\le(1-\eps^2/8)N$. -/)
  (proof := /-- $\eps^2N\le\sum_k(f(S_k)-g(S_k))^2\le4\,|\{k:|f-g|\ge\eps/2\}|
    +\tfrac{\eps^2}4|\{k:|f-g|<\eps/2\}|$, so the good coordinates number at least
    $\tfrac3{16}\eps^2N\ge\eps^2N/8$. -/)]
theorem card_filter_not_le_of_le_empiricalDist (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) {i j : ι}
    (hi : ∀ k, |F i (S k)| ≤ 1) (hj : ∀ k, |F j (S k)| ≤ 1)
    (hd : ε ≤ empiricalDist S (F i) (F j)) :
    (((univ.filter fun k => ¬ ε / 2 ≤ |F i (S k) - F j (S k)|).card : ℕ) : ℝ) ≤
      (1 - ε ^ 2 / 8) * N := by
  classical
  set bad := univ.filter fun k : Fin N => ¬ ε / 2 ≤ |F i (S k) - F j (S k)| with hbad
  set good := univ.filter fun k : Fin N => ε / 2 ≤ |F i (S k) - F j (S k)| with hgood
  have hcard : good.card + bad.card = N := by
    rw [hgood, hbad, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  /-- Step 1: `ε² N ≤ ∑_k (F i (S k) − F j (S k))²`. -/
  have hsum : ε ^ 2 * N ≤ ∑ k, (F i (S k) - F j (S k)) ^ 2 := by
    have h1 : ε ^ 2 ≤ (1 / N) * ∑ k, (F i (S k) - F j (S k)) ^ 2 := by
      have := hd
      rw [empiricalDist_def, empiricalNorm_def, Real.le_sqrt hε.le (by positivity)] at this
      simpa using this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hN'] at h1
    linarith
  /-- Step 2: split the sum into good and bad coordinates. -/
  have hsplit : ∑ k, (F i (S k) - F j (S k)) ^ 2 =
      ∑ k ∈ good, (F i (S k) - F j (S k)) ^ 2 + ∑ k ∈ bad, (F i (S k) - F j (S k)) ^ 2 :=
    (sum_filter_add_sum_filter_not univ _ _).symm
  have hgoodle : ∑ k ∈ good, (F i (S k) - F j (S k)) ^ 2 ≤ good.card * 4 := by
    have := sum_le_card_nsmul good (fun k => (F i (S k) - F j (S k)) ^ 2) 4 fun k _ => by
      have h1 := abs_sub (F i (S k)) (F j (S k))
      rw [← sq_abs]
      nlinarith [hi k, hj k, abs_nonneg (F i (S k) - F j (S k))]
    simpa [nsmul_eq_mul] using this
  have hbadle : ∑ k ∈ bad, (F i (S k) - F j (S k)) ^ 2 ≤ bad.card * (ε ^ 2 / 4) := by
    have := sum_le_card_nsmul bad (fun k => (F i (S k) - F j (S k)) ^ 2) (ε ^ 2 / 4)
      fun k hk => by
        rw [hbad, mem_filter] at hk
        push Not at hk
        rw [← sq_abs]
        nlinarith [hk.2, abs_nonneg (F i (S k) - F j (S k))]
    simpa [nsmul_eq_mul] using this
  /-- Step 3: solve for the number of bad coordinates. -/
  have hbadN : (bad.card : ℝ) ≤ N := by exact_mod_cast (by omega : bad.card ≤ N)
  have hgoodN : (good.card : ℝ) = N - bad.card := by
    have : (good.card : ℝ) + bad.card = N := by exact_mod_cast hcard
    linarith
  have hε2 : ε ^ 2 * bad.card ≤ ε ^ 2 * N := mul_le_mul_of_nonneg_left hbadN (by positivity)
  nlinarith

end Coordinates

/-! ### The Sauer–Shelah bound in the form `(en/d)^d` -/

/-- `∑_{k ≤ d} C(n, k) ≤ (e n/d)^d` for `1 ≤ d ≤ n` (the form of the Sauer–Shelah bound without
a factor `d^d`): `C(n, k) ≤ n^k/k! = (n/d)^k d^k/k! ≤ (n/d)^d d^k/k!` and
`∑_{k ≤ d} d^k/k! ≤ e^d`. -/
@[blueprint "lem:sauer-exp-form"
  (statement := /-- For $1\le d\le n$, $\sum_{k\le d}\binom nk\le(en/d)^d$. -/)]
theorem sum_choose_Iic_le_exp_pow {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((∑ k ∈ Iic d, n.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hnd : (1 : ℝ) ≤ n / d := by
    rw [le_div_iff₀ hd0, one_mul]
    exact_mod_cast hdn
  push_cast
  calc (∑ k ∈ Iic d, (n.choose k : ℝ))
      ≤ ∑ k ∈ Iic d, (n / d : ℝ) ^ d * ((d : ℝ) ^ k / k.factorial) := by
        apply sum_le_sum
        intro k hk
        rw [mem_Iic] at hk
        calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
          _ = (n / d : ℝ) ^ k * ((d : ℝ) ^ k / k.factorial) := by
              rw [div_pow]
              field_simp
          _ ≤ (n / d : ℝ) ^ d * ((d : ℝ) ^ k / k.factorial) := by
              gcongr
    _ = (n / d : ℝ) ^ d * ∑ k ∈ range (d + 1), (d : ℝ) ^ k / k.factorial := by
        rw [← mul_sum]
        congr 1
        apply sum_congr _ fun _ _ => rfl
        ext k
        simp
    _ ≤ (n / d : ℝ) ^ d * Real.exp d := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) (d + 1)
    _ = (Real.exp 1 * n / d) ^ d := by
        rw [← Real.exp_one_pow, ← mul_pow]
        congr 1
        ring

/-- The number of level sets of a class of pseudo-dimension at most `d` on the `N(M+1)` grid
points is at most `∑_{k ≤ d} C(N(M+1), k)` (Sauer–Shelah; the first steps of
`card_levelFamily_le`). -/
theorem card_levelFamily_le_sum_choose (F : ι → 𝒳 → ℝ) (S : Fin N → 𝒳) {d : ℕ}
    (hpd : PdimLE F d) (ε : ℝ) (M : ℕ) :
    (levelFamily F S ε M).card ≤ ∑ k ∈ Iic d, (N * (M + 1)).choose k := by
  classical
  calc (levelFamily F S ε M).card ≤ (levelFamily F S ε M).shatterer.card :=
        card_le_card_shatterer _
    _ ≤ ∑ k ∈ Iic (levelFamily F S ε M).vcDim,
          (Fintype.card (Fin N × Fin (M + 1))).choose k := card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic d, (N * (M + 1)).choose k := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact sum_le_sum_of_subset (Iic_subset_Iic.mpr (vcDim_levelFamily_le F S hpd ε M))

/-! ### Haussler's bound -/

section Haussler

variable (F : ι → 𝒳 → ℝ) (S : Fin N → 𝒳)

/-- `1 ≤ (8/ε)^e` for `0 < ε ≤ 1`. -/
private theorem one_le_eight_div_pow {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (e : ℕ) :
    1 ≤ (8 / ε) ^ e := by
  apply one_le_pow₀
  rw [le_div_iff₀ hε]
  linarith

/-- **The size of an `ε`-separated set in `L²(P_N)` is at most `(8/ε)^{6d}`** for a class of
pseudo-dimension at most `d ≥ 1` bounded by one on the sample (Pollard's subsampling argument;
`N`-free). -/
@[blueprint "lem:separated-card-pdim"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample $S_1,\dots,S_N$ and
    $\Pdim(F)\le d$, $d\ge1$, and let $0<\eps\le1$. Every $\eps$-separated finite subset of
    $F$ in $L_2(P_N)$ has at most $(8/\eps)^{6d}$ elements. -/)
  (proof := /-- Let $t$ be $\eps$-separated with $m=|t|\ge1$ (for $N=0$ all distances vanish
    and $m\le1$). Put $p=\eps^2/8$, $n=\lfloor2\log m/p\rfloor+d+1$, $M=\lfloor4/\eps\rfloor$.
    By Lemma~\ref{lem:separated-coordinates} each pair of distinct elements of $t$ is
    $\eps/2$-apart on all but at most $(1-p)N$ coordinates, and $m^2(1-p)^n\le e^{2\log m-pn}<1$,
    so Lemma~\ref{lem:subsample-escape} gives $K\colon[n]\to[N]$ with every pair
    $\eps/2$-apart at some $S_{K_k}$. Two such functions have distinct level sets on the grid
    $-1+j\eps/2$, $0\le j\le M$, over the $n$ points $S_{K_k}$; the level-set family has VC
    dimension at most $d$, so $m\le\sum_{k\le d}\binom{n(M+1)}k\le(en(M+1)/d)^d$
    (Lemma~\ref{lem:sauer-exp-form}). With $r=m^{1/(2d)}$, $\log m=2d\log r\le2dr$, hence
    $n\le34dr/\eps^2$, $M+1\le5/\eps$ and $m\le(170e/\eps^3)^dr^d=(170e/\eps^3)^d\sqrt m$;
    thus $m\le(170e/\eps^3)^{2d}\le(8/\eps)^{6d}$. -/)]
theorem card_le_of_isEpsSeparated {d : ℕ} (hd : 1 ≤ d) (hpd : PdimLE F d)
    (hF : ∀ i k, |F i (S k)| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (t : Finset (EmpiricalFunctionSpace F S)) (ht : IsEpsSeparated ε t) :
    (t.card : ℝ) ≤ (8 / ε) ^ (6 * d) := by
  classical
  have h8 : (1 : ℝ) ≤ (8 / ε) ^ (6 * d) := one_le_eight_div_pow hε hε1 _
  /-- Step 0: the degenerate cases `N = 0` (all distances vanish) and `t = ∅`. -/
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h1 : t.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have := ht a ha b hb hab
      change ε ≤ empiricalDist S (F a.index) (F b.index) at this
      simp [empiricalDist, empiricalNorm] at this
      linarith
    exact (by exact_mod_cast h1 : (t.card : ℝ) ≤ 1).trans h8
  rcases Nat.eq_zero_or_pos t.card with hm0 | hm1
  · rw [hm0]
    push_cast
    linarith
  have hmR : (1 : ℝ) ≤ t.card := by exact_mod_cast hm1
  have hm0' : (0 : ℝ) < t.card := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  /-- Step 1: the parameters `p = ε²/8`, `L = log m`, `n = ⌊2L/p⌋₊ + d + 1`, `M = ⌊4/ε⌋₊`. -/
  set p : ℝ := ε ^ 2 / 8 with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    rw [hp]
    nlinarith
  set L : ℝ := Real.log t.card with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hmR
  set n : ℕ := ⌊2 * L / p⌋₊ + d + 1 with hn
  set M : ℕ := ⌊2 / (ε / 2)⌋₊ with hM
  /-- Step 2: the probabilistic method gives a subsample `K` separating every pair. -/
  have hsub : ∃ K : Fin n → Fin N, ∀ q ∈ t.offDiag, ∃ k,
      ε / 2 ≤ |F q.1.index (S (K k)) - F q.2.index (S (K k))| := by
    have hexp : (t.card : ℝ) ^ 2 * (1 - p) ^ n < 1 := by
      have hmexp : (t.card : ℝ) ^ 2 = Real.exp (2 * L) := by
        rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, hL, Real.exp_log hm0', sq]
      have hpn : 2 * L < p * n := by
        have h1 : 2 * L / p < ⌊2 * L / p⌋₊ + 1 := Nat.lt_floor_add_one _
        have h2 : ((⌊2 * L / p⌋₊ : ℕ) : ℝ) + 1 ≤ n := by
          rw [hn]
          push_cast
          linarith
        rw [div_lt_iff₀ hp0] at h1
        nlinarith
      calc (t.card : ℝ) ^ 2 * (1 - p) ^ n ≤ (t.card : ℝ) ^ 2 * Real.exp (-p) ^ n := by
            gcongr
            linarith [Real.add_one_le_exp (-p)]
        _ = Real.exp (2 * L - p * n) := by
            rw [hmexp, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
        _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hoff : (t.offDiag.card : ℝ) ≤ (t.card : ℝ) ^ 2 := by
      rw [offDiag_card]
      calc ((t.card * t.card - t.card : ℕ) : ℝ) ≤ ((t.card * t.card : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le _ _
        _ = (t.card : ℝ) ^ 2 := by
            push_cast
            ring
    obtain ⟨K, hK⟩ := exists_subsample_escaping t.offDiag
      (fun q => univ.filter fun k => ¬ ε / 2 ≤ |F q.1.index (S k) - F q.2.index (S k)|)
      (fun q hq => by
        rw [mem_offDiag] at hq
        rw [Fintype.card_fin]
        exact card_filter_not_le_of_le_empiricalDist F S hN hε (hF _) (hF _)
          (ht _ hq.1 _ hq.2.1 hq.2.2))
      n (by
        calc (t.offDiag.card : ℝ) * (1 - p) ^ n ≤ (t.card : ℝ) ^ 2 * (1 - p) ^ n := by
              gcongr
          _ < 1 := hexp)
      (by simpa using hN)
    refine ⟨K, fun q hq => ?_⟩
    obtain ⟨k, hk⟩ := hK q hq
    refine ⟨k, ?_⟩
    simpa using hk
  obtain ⟨K, hK⟩ := hsub
  /-- Step 3: on the subsample, the level sets of the members of `t` are pairwise distinct, so
  `m ≤ ∑_{k ≤ d} C(n(M+1), k)` by Sauer–Shelah. -/
  have hinj : (t.card : ℝ) ≤ ((∑ k ∈ Iic d, (n * (M + 1)).choose k : ℕ) : ℝ) := by
    have h1 : t.card ≤ (levelFamily F (S ∘ K) (ε / 2) M).card := by
      refine card_le_card_of_injOn (fun q => levelSet F (S ∘ K) (ε / 2) M q.index)
        (fun q _ => levelSet_mem_levelFamily _ _ _ _ _) ?_
      intro q hq q' hq' heq
      by_contra hne
      obtain ⟨k, hk⟩ := hK (q, q') (mem_offDiag.mpr ⟨hq, hq', hne⟩)
      have hlt : |F q.index (S (K k)) - F q'.index (S (K k))| < ε / 2 := by
        refine abs_sub_lt_of_forall_level_iff (half_pos hε) (hF _ _) (hF _ _) fun j hj => ?_
        have hmem : ((k, ⟨j, Nat.lt_succ_of_le hj⟩) : Fin n × Fin (M + 1)) ∈
            levelSet F (S ∘ K) (ε / 2) M q.index ↔
            ((k, ⟨j, Nat.lt_succ_of_le hj⟩) : Fin n × Fin (M + 1)) ∈
              levelSet F (S ∘ K) (ε / 2) M q'.index := by
          simp only at heq
          rw [heq]
        rw [mem_levelSet, mem_levelSet] at hmem
        exact hmem
      exact absurd hk (not_le.mpr hlt)
    exact_mod_cast h1.trans (card_levelFamily_le_sum_choose F (S ∘ K) hpd (ε / 2) M)
  have hdn : d ≤ n * (M + 1) := by
    calc d ≤ n := by omega
      _ ≤ n * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
  have hsauer := sum_choose_Iic_le_exp_pow hd hdn
  /-- Step 4: the `2d`-th root `r = m^{1/(2d)}`: `r ≥ 1`, `r^{2d} = m`, `L ≤ 2 d r`. -/
  set r : ℝ := (t.card : ℝ) ^ ((1 : ℝ) / (2 * d)) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hmR (by positivity)
  have hr0 : 0 < r := by linarith
  have hrm : r ^ (2 * d) = t.card := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hm0'.le]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity : (2 * (d : ℝ)) ≠ 0), Real.rpow_one]
  have hLr : L ≤ 2 * d * r := by
    have h1 : L = 2 * d * Real.log r := by
      rw [hL, ← hrm, Real.log_pow]
      push_cast
      ring
    rw [h1]
    have := Real.log_le_sub_one_of_pos hr0
    nlinarith
  /-- Step 5: `n ≤ 34 d r/ε²` and `M + 1 ≤ 5/ε`. -/
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hnle : (n : ℝ) ≤ 34 * d * r / ε ^ 2 := by
    have hfl : (⌊2 * L / p⌋₊ : ℝ) ≤ 2 * L / p := Nat.floor_le (by positivity)
    have h1 : (n : ℝ) = ⌊2 * L / p⌋₊ + d + 1 := by
      rw [hn]
      push_cast
      ring
    have h2 : 2 * L / p = 16 * L / ε ^ 2 := by
      rw [hp]
      field_simp
      ring
    have hA : (⌊2 * L / p⌋₊ : ℝ) ≤ 32 * d * r / ε ^ 2 := by
      calc (⌊2 * L / p⌋₊ : ℝ) ≤ 2 * L / p := hfl
        _ = 16 * L / ε ^ 2 := h2
        _ ≤ 16 * (2 * d * r) / ε ^ 2 := by gcongr
        _ = 32 * d * r / ε ^ 2 := by ring
    have hB : (d : ℝ) + 1 ≤ 2 * d * r / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [h1]
    calc (⌊2 * L / p⌋₊ : ℝ) + d + 1 ≤ 32 * d * r / ε ^ 2 + 2 * d * r / ε ^ 2 := by linarith
      _ = 34 * d * r / ε ^ 2 := by ring
  have hM1 : (M : ℝ) + 1 ≤ 5 / ε := by
    have hfl : (M : ℝ) ≤ 2 / (ε / 2) := Nat.floor_le (by positivity)
    have h1 : 2 / (ε / 2) = 4 / ε := by
      field_simp
      ring
    have h2 : (1 : ℝ) ≤ 1 / ε := one_le_one_div hε hε1
    have h3 : (5 : ℝ) / ε = 4 / ε + 1 / ε := by ring
    linarith
  /-- Step 6: `m ≤ (170 e/ε³)^d r^d`, hence `r^d ≤ (170e/ε³)^d` and `m ≤ (170e/ε³)^{2d}`. -/
  set C : ℝ := 170 * Real.exp 1 / ε ^ 3 with hC
  have hC0 : 0 < C := by positivity
  have hbound : Real.exp 1 * ((n * (M + 1) : ℕ) : ℝ) / d ≤ C * r := by
    have h1 : ((n * (M + 1) : ℕ) : ℝ) ≤ (34 * d * r / ε ^ 2) * (5 / ε) := by
      push_cast
      exact mul_le_mul hnle hM1 (by positivity) (by positivity)
    calc Real.exp 1 * ((n * (M + 1) : ℕ) : ℝ) / d
        ≤ Real.exp 1 * ((34 * d * r / ε ^ 2) * (5 / ε)) / d := by gcongr
      _ = C * r := by
          rw [hC]
          field_simp
          norm_num
  have hmCr : (t.card : ℝ) ≤ C ^ d * r ^ d := by
    calc (t.card : ℝ) ≤ ((∑ k ∈ Iic d, (n * (M + 1)).choose k : ℕ) : ℝ) := hinj
      _ ≤ (Real.exp 1 * ((n * (M + 1) : ℕ) : ℝ) / d) ^ d := by
          exact hsauer
      _ ≤ (C * r) ^ d := pow_le_pow_left₀ (by positivity) hbound d
      _ = C ^ d * r ^ d := mul_pow _ _ _
  have hrd : r ^ d ≤ C ^ d := by
    have h1 : r ^ d * r ^ d ≤ C ^ d * r ^ d := by
      rw [← pow_add, ← two_mul, hrm]
      exact hmCr
    exact le_of_mul_le_mul_right h1 (pow_pos hr0 d)
  have hmC : (t.card : ℝ) ≤ C ^ (2 * d) := by
    rw [← hrm, mul_comm 2 d, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hrd 2
  /-- Step 7: `170 e ≤ 512 = 8³`, so `C^{2d} ≤ (8/ε)^{6d}`. -/
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hC8 : C ≤ (8 / ε) ^ 3 := by
    rw [hC, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
    linarith
  calc (t.card : ℝ) ≤ C ^ (2 * d) := hmC
    _ ≤ ((8 / ε) ^ 3) ^ (2 * d) := pow_le_pow_left₀ hC0.le hC8 _
    _ = (8 / ε) ^ (6 * d) := by
        rw [← pow_mul]
        congr 1
        ring

/-- **Haussler's `N`-free covering bound** (`lem:haussler-covering`): for a class `F` with
`|F i (S k)| ≤ 1` on the sample and pseudo-dimension at most `d ≥ 1`,
`N(ε, F, L²(P_N)) ≤ (8/ε)^{6d}` for every `0 < ε ≤ 1`, uniformly in `N` and in the sample. -/
@[blueprint "lem:haussler-covering"
  (statement := /-- Let $F$ be a class with $|F_i(S_k)|\le1$ on the sample $S_1,\dots,S_N$ and
    $\Pdim(F)\le d$, $d\ge1$. Then for every $0<\eps\le1$,
    $\mathcal N(\eps,F,L_2(P_N))\le(8/\eps)^{6d}$, with no dependence on $N$ or on the sample
    (Haussler's bound; the sharp form is $e(d+1)(2e/\eps)^d$ in $L_1(P_N)$). -/)
  (proof := /-- Lemma~\ref{lem:packing-covering} reduces the covering number to the size of an
    $\eps$-separated set, bounded by Lemma~\ref{lem:separated-card-pdim}. -/)]
theorem coveringNumber_le_of_pdimLE_haussler {d : ℕ} (hd : 1 ≤ d) (hpd : PdimLE F d)
    (hF : ∀ i k, |F i (S k)| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((coveringNumber (totallyBounded_of_pdimLE F S hpd hF) ε : ℕ) : ℝ) ≤ (8 / ε) ^ (6 * d) := by
  have hB : coveringNumber (totallyBounded_of_pdimLE F S hpd hF) ε ≤ ⌊(8 / ε) ^ (6 * d)⌋₊ := by
    apply coveringNumber_le_of_forall_separated _ hε
    intro t _ ht
    exact Nat.le_floor (card_le_of_isEpsSeparated F S hd hpd hF hε hε1 t ht)
  calc ((coveringNumber (totallyBounded_of_pdimLE F S hpd hF) ε : ℕ) : ℝ)
      ≤ (⌊(8 / ε) ^ (6 * d)⌋₊ : ℝ) := by exact_mod_cast hB
    _ ≤ (8 / ε) ^ (6 * d) := Nat.floor_le (by positivity)

end Haussler
