import Mathlib
import Architect
import FoML.Rademacher.Symmetrization
import FoML.Learning.Contraction

/-!
# One-sided Rademacher complexity: negation, reindexing and contraction (material for FoML)

General lemmas about the one-sided empirical Rademacher complexity
`empiricalRademacherComplexity_without_abs N f S = 2⁻ᴺ ∑_σ sup_i (1/N) ∑_k σ_k f_i(S_k)` of
FoML (lean-rademacher), independent of this project's definitions:

* `negSigns`, `sum_signs_neg`: the sign flip `σ ↦ −σ` is a bijection of `Signs N`;
* `empiricalRademacherComplexity_without_abs_neg`: the one-sided complexity of `−f` is that
  of `f`;
* `empiricalRademacherComplexity_without_abs_reindex_le`: the one-sided analogue of FoML's
  `empiricalRademacherComplexity_reindex_le` (a subclass has smaller complexity);
* `empiricalRademacherComplexity_without_abs_contraction`: the **one-sided contraction
  principle** for an *arbitrary* nonempty class bounded on the sample, generalizing FoML's
  finite-class theorem `empiricalRademacherComplexity_without_abs_contraction_finite` (the
  supremum over the class is approximated by a finite subclass of near-maximizers, one for
  each sign vector);
* `two_inv_pow_sum_iSup_eq`, `abs_rademacherAverage_le`,
  `abs_empiricalRademacherComplexity_without_abs_le`: the unnormalized Rademacher average
  `2⁻ᴺ ∑_σ sup_i ∑_k σ_k f_i(S_k)` and its bounds for a bounded class.

Everything is stated in the top-level namespace, as in FoML.
-/

open scoped BigOperators

section Signs

/-- The all-positive sign vector: `Signs N` is nonempty. -/
instance instNonemptySigns (N : ℕ) : Nonempty (Signs N) := ⟨fun _ => ⟨1, by simp⟩⟩

/-- Negating all signs is a bijection of `Signs N`. -/
def negSigns (N : ℕ) : Signs N ≃ Signs N :=
  Function.Involutive.toPerm (fun σ k => -(σ k)) fun σ => by
    funext k
    exact Subtype.ext (neg_neg _)

theorem negSigns_apply_coe {N : ℕ} (σ : Signs N) (k : Fin N) :
    ((negSigns N σ k : ℤ) : ℝ) = -((σ k : ℤ) : ℝ) := by
  rw [show ((negSigns N σ k : ℤ)) = -((σ k : ℤ)) from rfl, Int.cast_neg]

/-- A sum over the sign vectors is invariant under `σ ↦ −σ`. -/
theorem sum_signs_neg {N : ℕ} (F : Signs N → ℝ) :
    ∑ σ : Signs N, F (negSigns N σ) = ∑ σ : Signs N, F σ :=
  Fintype.sum_equiv (negSigns N) _ _ fun _ => rfl

end Signs

section Contraction

variable {ι 𝒳 : Type*}

/-- The one-sided empirical Rademacher complexity of the negated class. -/
theorem empiricalRademacherComplexity_without_abs_neg (N : ℕ) (f : ι → 𝒳 → ℝ)
    (S : Fin N → 𝒳) :
    empiricalRademacherComplexity_without_abs N (fun i x => -f i x) S =
      empiricalRademacherComplexity_without_abs N f S := by
  unfold empiricalRademacherComplexity_without_abs
  congr 1
  rw [← sum_signs_neg (fun σ => ⨆ i, (N : ℝ)⁻¹ * ∑ k : Fin N, (σ k : ℝ) * f i (S k))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine iSup_congr fun i => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [negSigns_apply_coe]
  ring

/-- A subclass (the image of a reindexing) has smaller one-sided empirical Rademacher
complexity, provided the class is bounded on the sample (the one-sided analogue of FoML's
`empiricalRademacherComplexity_reindex_le`). -/
theorem empiricalRademacherComplexity_without_abs_reindex_le {κ : Type*} [Nonempty ι]
    (N : ℕ) (F : κ → 𝒳 → ℝ) (e : ι → κ) (S : Fin N → 𝒳) {M : ℝ}
    (hF : ∀ j k, |F j (S k)| ≤ M) :
    empiricalRademacherComplexity_without_abs N (fun i => F (e i)) S ≤
      empiricalRademacherComplexity_without_abs N F S := by
  unfold empiricalRademacherComplexity_without_abs
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  have hbdd : BddAbove (Set.range fun j => (N : ℝ)⁻¹ * ∑ k : Fin N, (σ k : ℝ) * F j (S k)) := by
    refine ⟨(N : ℝ)⁻¹ * ∑ k : Fin N, M, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    calc (σ k : ℝ) * F j (S k) ≤ |(σ k : ℝ) * F j (S k)| := le_abs_self _
      _ = |F j (S k)| := by rw [abs_mul, Signs.apply_abs', one_mul]
      _ ≤ M := hF j k
  exact ciSup_le fun i => le_ciSup hbdd (e i)

/-- **One-sided contraction principle** for an arbitrary (nonempty) class bounded on the
sample: for observation-dependent `L`-Lipschitz maps `ψ x`,
`\hatRad⁺_N(ψ ∘ F) ≤ L \hatRad⁺_N(F)` (one-sided convention, constant `L`).  Deduced from FoML's
finite-class theorem `empiricalRademacherComplexity_without_abs_contraction_finite` by choosing
a near-maximizer for every sign vector. -/
@[blueprint "lem:tofoml-contraction"
  (statement := /-- Let $F=\{F_i:i\in\iota\}$ be a nonempty class of functions on $\calX$ with
    $|F_i(S_k)|\le M$ on the sample $S_1,\dots,S_N$, and let $\psi_x\colon\R\to\R$ be
    $L$-Lipschitz for every $x$ ($L\ge0$). Then, in the one-sided convention,
    $\hatRad_N(\{\psi\circ F_i\})\le L\,\hatRad_N(F)$, where
    $(\psi\circ F_i)(x)=\psi_x(F_i(x))$. This extends FoML's finite-class contraction
    principle (`empiricalRademacherComplexity\_without\_abs\_contraction\_finite`) to an
    arbitrary index set: for every sign vector $\sigma$ pick a near-maximizer $i_\sigma$ of
    $\sum_k\sigma_k\psi_{S_k}(F_i(S_k))$; the finite subclass $\{F_{i_\sigma}\}_\sigma$
    realizes the left-hand side up to $\varepsilon$ and its right-hand side is dominated by
    that of $F$. -/)]
theorem empiricalRademacherComplexity_without_abs_contraction [Nonempty ι] (N : ℕ)
    (F : ι → 𝒳 → ℝ) (ψ : 𝒳 → ℝ → ℝ) (S : Fin N → 𝒳) {L : ℝ} (hL : 0 ≤ L)
    (hψ : ∀ x u v, |ψ x u - ψ x v| ≤ L * |u - v|) {M : ℝ} (hF : ∀ i k, |F i (S k)| ≤ M) :
    empiricalRademacherComplexity_without_abs N (fun i x => ψ x (F i x)) S ≤
      L * empiricalRademacherComplexity_without_abs N F S := by
  classical
  -- the two families of signed sums
  set A : Signs N → ι → ℝ := fun σ i => (N : ℝ)⁻¹ * ∑ k : Fin N, (σ k : ℝ) * ψ (S k) (F i (S k))
    with hA
  set G : Signs N → ι → ℝ := fun σ i => (N : ℝ)⁻¹ * ∑ k : Fin N, (σ k : ℝ) * F i (S k) with hG
  have hGbdd : ∀ σ, BddAbove (Set.range (G σ)) := by
    intro σ
    refine ⟨(N : ℝ)⁻¹ * ∑ k : Fin N, M, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    calc (σ k : ℝ) * F i (S k) ≤ |(σ k : ℝ) * F i (S k)| := le_abs_self _
      _ = |F i (S k)| := by rw [abs_mul, Signs.apply_abs', one_mul]
      _ ≤ M := hF i k
  refine le_of_forall_pos_le_add fun ε hε => ?_
  /-- Near-maximizers: for every `σ` an index `iσ` with `⨆ i, A σ i ≤ A σ (iσ) + ε`. -/
  have hnear : ∀ σ : Signs N, ∃ i, (⨆ i, A σ i) ≤ A σ i + ε := by
    intro σ
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, A σ i) hε)
    exact ⟨i, by linarith⟩
  choose iσ hiσ using hnear
  let H : Finset ι := Finset.univ.image iσ
  haveI : Nonempty H :=
    ⟨⟨iσ (Classical.arbitrary _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  /-- FoML's finite-class contraction on the finite subclass `H`. -/
  have hfin := empiricalRademacherComplexity_without_abs_contraction_finite N
    (fun h : H => F h) ψ S hL hψ
  unfold empiricalRademacherComplexity_without_abs at hfin ⊢
  have hcard : (0 : ℝ) < (Fintype.card (Signs N) : ℝ) := by
    rw [Signs.card]; positivity
  calc (Fintype.card (Signs N) : ℝ)⁻¹ * ∑ σ : Signs N, ⨆ i, A σ i
      ≤ (Fintype.card (Signs N) : ℝ)⁻¹ * ∑ σ : Signs N, (A σ (iσ σ) + ε) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hiσ σ) (by positivity)
    _ = (Fintype.card (Signs N) : ℝ)⁻¹ * ∑ σ : Signs N, A σ (iσ σ) + ε := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
    _ ≤ (Fintype.card (Signs N) : ℝ)⁻¹ * ∑ σ : Signs N, (⨆ h : H, A σ h) + ε := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_)
          (by positivity)) le_rfl
        exact le_ciSup (f := fun h : H => A σ h) (Finite.bddAbove_range _)
          ⟨iσ σ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    _ ≤ L * ((Fintype.card (Signs N) : ℝ)⁻¹ * ∑ σ : Signs N, (⨆ h : H, G σ h)) + ε :=
        add_le_add hfin le_rfl
    _ ≤ L * ((Fintype.card (Signs N) : ℝ)⁻¹ * ∑ σ : Signs N, (⨆ i, G σ i)) + ε := by
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun σ _ => ?_) (by positivity)) hL) le_rfl
        exact ciSup_le fun h => le_ciSup (hGbdd σ) h.1

end Contraction

section RademacherAverage

variable {ι 𝒵 : Type*}

/-- The unnormalized Rademacher average `2⁻ᴺ ∑_σ sup_i ∑_k σ_k f_i(S_k)` is `N` times the
one-sided empirical Rademacher complexity. -/
theorem two_inv_pow_sum_iSup_eq (N : ℕ) (f : ι → 𝒵 → ℝ) (S : Fin N → 𝒵) :
    (2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (S k) =
      N * empiricalRademacherComplexity_without_abs N f S := by
  unfold empiricalRademacherComplexity_without_abs
  rw [Signs.card, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Real.mul_iSup_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · rw [mul_left_comm, ← mul_assoc (N : ℝ), mul_inv_cancel₀ (by positivity), one_mul]

/-- The signed sums `∑_k σ_k f_i(ω_k)` of a class bounded by `b` are bounded by `N b`. -/
theorem abs_sum_signs_mul_le {N : ℕ} (f : ι → 𝒵 → ℝ) {b : ℝ}
    (hf' : ∀ i z, |f i z| ≤ b) (σ : Signs N) (i : ι) (ω : Fin N → 𝒵) :
    |∑ k : Fin N, (σ k : ℝ) * f i (ω k)| ≤ N * b := by
  calc |∑ k : Fin N, (σ k : ℝ) * f i (ω k)| ≤ ∑ k : Fin N, |(σ k : ℝ) * f i (ω k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, Signs.apply_abs', one_mul]; exact hf' i (ω k)
    _ = N * b := by simp

/-- The unnormalized Rademacher average of a class bounded by `b` is bounded by `N b`. -/
theorem abs_rademacherAverage_le [Nonempty ι] {N : ℕ} (f : ι → 𝒵 → ℝ) {b : ℝ}
    (hf' : ∀ i z, |f i z| ≤ b) (ω : Fin N → 𝒵) :
    |(2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k)| ≤ N * b := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N)]
  calc (2 : ℝ)⁻¹ ^ N * |∑ σ : Signs N, ⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k)|
      ≤ (2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, |⨆ i, ∑ k : Fin N, (σ k : ℝ) * f i (ω k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ N * ∑ σ : Signs N, (N * b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
          abs_iSup_le fun i => abs_sum_signs_mul_le f hf' σ i ω) (by positivity)
    _ = N * b := by
        rw [Finset.sum_const, Finset.card_univ, Signs.card, nsmul_eq_mul, ← mul_assoc]
        push_cast
        rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-- The one-sided empirical Rademacher complexity of a class bounded by `b` is bounded by
`b`. -/
theorem abs_empiricalRademacherComplexity_without_abs_le [Nonempty ι] {N : ℕ} (f : ι → 𝒵 → ℝ)
    (S : Fin N → 𝒵) {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b) :
    |empiricalRademacherComplexity_without_abs N f S| ≤ b := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    unfold empiricalRademacherComplexity_without_abs
    simp [hb]
  · have h := abs_rademacherAverage_le f hf' S
    rw [two_inv_pow_sum_iSup_eq, abs_mul, Nat.abs_cast] at h
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact le_of_mul_le_mul_left h hNpos

end RademacherAverage
