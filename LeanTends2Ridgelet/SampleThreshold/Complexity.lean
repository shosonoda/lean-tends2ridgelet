import Mathlib
import Architect
import FoML.Generalization.Separable
import LeanTends2Ridgelet.Setting.Rademacher
import LeanTends2Ridgelet.Setting.Tanh
import LeanTends2Ridgelet.Setting.SampleThreshold
import LeanTends2Ridgelet.ToFoML.SauerShelahCovering
import LeanTends2Ridgelet.SampleThreshold.TanhHaussler

/-!
# Complexity of the class of `tanh` ridge functions (`lem:tanh-complexity`, `lem:psi-complexity`)

Section 5 of the paper: for the `tanh` feature `φ_{(w,b)}(x) = tanh(wᵀx − b)` on `ℝ^m`,

* `lem:tanh-complexity`: (a) the pseudo-dimension of `Φ = {φ_z}` is at most `m + 1`, and (b)
  there is an absolute constant `C_P` (`≤ 43`) with `\hatRad_N(Φ) ≤ C_P √((m+1)/N)` for every
  `N` and every sample (Haussler's covering bound and Dudley's entropy integral);
* `lem:psi-complexity`: the product class `Ψ = {φ_z φ_{z'}}` satisfies
  `\hatRad_N(Ψ) ≤ C'_P √((m+1)/N)` with `C'_P = min(4 C_P, 63)`.

**What is proved.**  Part (a) is `tanhFeature_pdimLE` (`ToFoML/PseudoDimension.lean`,
`ToMathlib/HalfspaceVC.lean`: the paper's linear-dependence argument for the affine class and
the composition with the strictly increasing `tanh`).  For part (b) and `lem:psi-complexity` we
prove the bounds **with a logarithmic factor**,
`\hatRad_N(Φ) ≤ 18 √((m+1) log(N+1)/N)` and `\hatRad_N(Ψ) ≤ 26 √((m+1) log(N+1)/N)`
(`lem:tanh-complexity-log`, `lem:psi-complexity-log`), through the Sauer–Shelah covering bound
`N(ε, Φ, L²(P_N)) ≤ (4N/ε)^{m+1}` and FoML's Dudley integral
(`ToFoML/SauerShelahCovering.lean`).  The paper's log-free statements are kept as the labelled
theorems, proved from **Haussler's `N`-free covering bound** (`ToFoML/HausslerCovering`, `TanhHaussler`)
`N(ε, F, L¹(P_N)) ≤ e(d+1)(2e/ε)^d` for a class of pseudo-dimension `d` (Anthony–Bartlett,
Theorem 18.4), whose proof (a probabilistic packing argument) is not formalized; the
Sauer–Shelah bound available here carries the factor `N` in the covering number, hence
`log(N+1)` in the rate.  The reduction is made precise by `tanh_featureRademacher_le_of_haussler`
and `tanh_productRademacher_le_of_haussler`: an `N`-free covering bound
`N(ε, Φ|_x, L²(P_N)) ≤ (A/ε)^{c(m+1)}` (`HausslerCovering m A c`, with absolute `A`, `c`) implies
the paper's log-free statements with explicit constants.  The expected bounds `\Rad_N ≤ C √(…)`
follow from the empirical ones by FoML's `rademacherComplexity_le_of_empirical_le_separable`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory

/-- The empirical Rademacher complexity of an empty sample vanishes. -/
theorem empiricalRademacherComplexity_zero {ι 𝒳 : Type*} [Nonempty ι] (f : ι → 𝒳 → ℝ)
    (S : Fin 0 → 𝒳) : empiricalRademacherComplexity 0 f S = 0 := by
  simp [empiricalRademacherComplexity]

/-! ### The bounds with a logarithmic factor (proved) -/

/-- **`lem:tanh-complexity` (b) with a logarithmic factor**: for every `m`, `N` and every
sample, `\hatRad_N(Φ) ≤ 18 √((m+1) log(N+1) / N)` (Sauer–Shelah covering bound
`N(ε, Φ, L²(P_N)) ≤ (4N/ε)^{m+1}` and Dudley's entropy integral). -/
@[blueprint "lem:tanh-complexity-log"
  (statement := /-- For every $m$, $N$ and every $x_1,\dots,x_N\in\R^m$,
    $\hatRad_N(\Phi)\le18\sqrt{(m+1)\log(N+1)/N}$. -/)
  (proof := /-- Lemma~\ref{lem:rademacher-pdim-log} with $d=m+1$
    (Lemma~\ref{lem:tanh-complexity-pdim}); for $N=0$ both sides vanish. Compared with
    Lemma~\ref{lem:tanh-complexity}(b), the factor $\sqrt{\log(N+1)}$ comes from the factor $N$
    in the Sauer--Shelah covering bound, which Haussler's bound removes. -/)]
theorem tanh_featureRademacher_le_log (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    featureRademacher (tanhFeature m) N x ≤ 18 * √(((m : ℝ) + 1) * Real.log (N + 1) / N) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [featureRademacher, empiricalRademacherComplexity_zero]
    positivity
  · have h := empiricalRademacherComplexity_le_of_pdimLE (tanhFeature m).φ x hN
      (fun z k => (tanhFeature m).abs_le_one z (x k)) (Nat.le_add_left 1 m) (tanhFeature_pdimLE m)
    push_cast at h
    exact h

/-- **`lem:psi-complexity` with a logarithmic factor**: `\hatRad_N(Ψ) ≤ 26 √((m+1) log(N+1)/N)`
(the paper's product-of-covers argument (b), with the Sauer–Shelah covering bound). -/
@[blueprint "lem:psi-complexity-log"
  (statement := /-- Assume (A3). For every $N$ and every $x_1,\dots,x_N$,
    $\hatRad_N(\Psi)\le26\sqrt{(m+1)\log(N+1)/N}$. -/)
  (proof := /-- Lemma~\ref{lem:rademacher-product-log} with $F=G=\Phi$ and $d=m+1$
    (Lemma~\ref{lem:tanh-complexity-pdim}); for $N=0$ both sides vanish. -/)]
theorem tanh_productRademacher_le_log (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    productRademacher (tanhFeature m) N x ≤ 26 * √(((m : ℝ) + 1) * Real.log (N + 1) / N) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [productRademacher, empiricalRademacherComplexity_zero]
    positivity
  · have h := empiricalRademacherComplexity_pairProduct_le_of_pdimLE (tanhFeature m).φ x
      (tanhFeature m).φ hN (fun z k => (tanhFeature m).abs_le_one z (x k))
      (fun z k => (tanhFeature m).abs_le_one z (x k)) (Nat.le_add_left 1 m)
      (tanhFeature_pdimLE m) (tanhFeature_pdimLE m)
    push_cast at h
    exact h

/-! ### Reduction of the log-free bounds to Haussler's covering bound -/

/-- **`lem:tanh-complexity` (b) from Haussler's covering bound**: under `HausslerCovering m A c`
(for all `m`), `\hatRad_N(Φ) ≤ (1 + 6√(log 2A) + 12√2) √c · √((m+1)/N)` for every `N` and
every sample.  This isolates the missing combinatorial input of the paper's statement. -/
@[blueprint "lem:tanh-complexity-of-haussler"
  (statement := /-- Assume $\mathrm{HC}(m,A,c)$ for all $m$, with $2A\ge1$, $c\ge1$. Then for
    every $m$, $N$ and $x_1,\dots,x_N\in\R^m$,
    $\hatRad_N(\Phi)\le\bigl(1+6\sqrt{\log(2A)}+12\sqrt2\bigr)\sqrt c\,\sqrt{(m+1)/N}$,
    i.e.\ Lemma~\ref{lem:tanh-complexity}(b) with
    $C_{\mathrm P}=(1+6\sqrt{\log(2A)}+12\sqrt2)\sqrt c$. -/)
  (proof := /-- Lemma~\ref{lem:rademacher-covering-logfree} with $d=c(m+1)$; for $N=0$ both
    sides vanish. -/)]
theorem tanh_featureRademacher_le_of_haussler {A : ℝ} {c : ℕ} (hA : 1 ≤ 2 * A) (hc : 1 ≤ c)
    (hH : ∀ m, HausslerCovering m A c) (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    featureRademacher (tanhFeature m) N x ≤
      (1 + 6 * √(Real.log (2 * A)) + 12 * √2) * √(c : ℝ) * √(((m : ℝ) + 1) / N) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [featureRademacher, empiricalRademacherComplexity_zero]
    positivity
  · have h := empiricalRademacherComplexity_le_sqrt_div_of_coveringNumber_le (tanhFeature m).φ x
      hN (fun z k => (tanhFeature m).abs_le_one z (x k)) (tanhFeature_totallyBounded m N x)
      (d := c * (m + 1)) (Nat.mul_pos hc (Nat.succ_pos m)) hA (hH m N x)
    have hcast : √(((c * (m + 1) : ℕ) : ℝ) / N) = √(c : ℝ) * √(((m : ℝ) + 1) / N) := by
      push_cast
      rw [mul_div_assoc, Real.sqrt_mul (by positivity)]
    rw [hcast, ← mul_assoc] at h
    exact h

/-- **`lem:psi-complexity` from Haussler's covering bound**: under `HausslerCovering m A c`,
`\hatRad_N(Ψ) ≤ (1 + 6√(log 4A) + 12√2) √(2c) · √((m+1)/N)` (product of covers,
`N(ε, Ψ) ≤ N(ε/2, Φ)² ≤ (2A/ε)^{2c(m+1)}`). -/
@[blueprint "lem:psi-complexity-of-haussler"
  (statement := /-- Assume $\mathrm{HC}(m,A,c)$ for all $m$, with $2A\ge1$, $c\ge1$. Then for
    every $m$, $N$ and $x_1,\dots,x_N\in\R^m$,
    $\hatRad_N(\Psi)\le\bigl(1+6\sqrt{\log(4A)}+12\sqrt2\bigr)\sqrt{2c}\,\sqrt{(m+1)/N}$. -/)
  (proof := /-- Lemma~\ref{lem:covering-product} gives
    $\mathcal N(\eps,\Psi,L_2(P_N))\le\mathcal N(\eps/2,\Phi,L_2(P_N))^2\le(2A/\eps)^{2c(m+1)}$,
    and Lemma~\ref{lem:rademacher-covering-logfree} applies with $d=2c(m+1)$. -/)]
theorem tanh_productRademacher_le_of_haussler {A : ℝ} {c : ℕ} (hA : 1 ≤ 2 * A) (hc : 1 ≤ c)
    (hH : ∀ m, HausslerCovering m A c) (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    productRademacher (tanhFeature m) N x ≤
      (1 + 6 * √(Real.log (4 * A)) + 12 * √2) * √((2 * c : ℕ) : ℝ) * √(((m : ℝ) + 1) / N) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [productRademacher, empiricalRademacherComplexity_zero]
    positivity
  · have hb : ∀ z k, |(tanhFeature m).φ z (x k)| ≤ 1 := fun z k =>
      (tanhFeature m).abs_le_one z (x k)
    have hFG : ∀ p k, |pairProduct (tanhFeature m).φ (tanhFeature m).φ p (x k)| ≤ 1 := fun p k => by
      rw [pairProduct_apply, abs_mul]
      exact mul_le_one₀ (hb _ _) (abs_nonneg _) (hb _ _)
    have htb := totallyBounded_pairProduct (tanhFeature m).φ (tanhFeature m).φ x hb hb
      (tanhFeature_totallyBounded m N x) (tanhFeature_totallyBounded m N x)
    have hcov : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ((coveringNumber htb ε : ℕ) : ℝ) ≤ (2 * A / ε) ^ (2 * c * (m + 1)) := by
      intro ε hε hε2
      have h1 := hH m N x (ε / 2) (half_pos hε) (by linarith)
      have h2 : 2 * A / ε = A / (ε / 2) := by
        field_simp
      calc ((coveringNumber htb ε : ℕ) : ℝ)
          ≤ ((coveringNumber (tanhFeature_totallyBounded m N x) (ε / 2) : ℕ) : ℝ) *
              ((coveringNumber (tanhFeature_totallyBounded m N x) (ε / 2) : ℕ) : ℝ) := by
            exact_mod_cast coveringNumber_pairProduct_le _ _ x hb hb _ _ hε
        _ ≤ (A / (ε / 2)) ^ (c * (m + 1)) * (A / (ε / 2)) ^ (c * (m + 1)) := by
            have hA0 : 0 < A := by linarith
            gcongr
        _ = (2 * A / ε) ^ (2 * c * (m + 1)) := by rw [h2]; ring
    have h := empiricalRademacherComplexity_le_sqrt_div_of_coveringNumber_le
      (pairProduct (tanhFeature m).φ (tanhFeature m).φ) x hN hFG htb (d := 2 * c * (m + 1))
      (Nat.mul_pos (Nat.mul_pos two_pos hc) (Nat.succ_pos m)) (by linarith) hcov
    have hcast : √(((2 * c * (m + 1) : ℕ) : ℝ) / N) =
        √((2 * c : ℕ) : ℝ) * √(((m : ℝ) + 1) / N) := by
      push_cast
      rw [mul_div_assoc, Real.sqrt_mul (by positivity)]
    have h4 : 2 * (2 * A) = 4 * A := by ring
    rw [hcast, ← mul_assoc, h4] at h
    exact h

/-! ### The paper's log-free bounds, from Haussler's covering bound -/

/-- **`lem:tanh-complexity` (b) with an explicit constant**:
`\hatRad_N(Φ) ≤ (1 + 6√(log 16) + 12√2)√6 · √((m+1)/N)` for every `m`, `N` and every sample
(`tanh_featureRademacher_le_of_haussler` with `A = 8`, `c = 6`). -/
@[blueprint "lem:tanh-complexity-explicit"
  (statement := /-- For every $m$, $N$ and $x_1,\dots,x_N\in\R^m$,
    $\hatRad_N(\Phi)\le\bigl(1+6\sqrt{\log16}+12\sqrt2\bigr)\sqrt6\,\sqrt{(m+1)/N}$;
    numerically the constant is at most $69$. -/)
  (proof := /-- Lemma~\ref{lem:tanh-complexity-of-haussler} with
    Lemma~\ref{lem:tanh-haussler}. -/)]
theorem tanh_featureRademacher_le_explicit (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    featureRademacher (tanhFeature m) N x ≤
      (1 + 6 * √(Real.log (2 * 8)) + 12 * √2) * √(6 : ℕ) * √(((m : ℝ) + 1) / N) :=
  tanh_featureRademacher_le_of_haussler (by norm_num) (by norm_num) tanh_hausslerCovering m N x

/-- **`lem:psi-complexity` with an explicit constant**:
`\hatRad_N(Ψ) ≤ (1 + 6√(log 32) + 12√2)√12 · √((m+1)/N)`
(`tanh_productRademacher_le_of_haussler` with `A = 8`, `c = 6`). -/
@[blueprint "lem:psi-complexity-explicit"
  (statement := /-- For every $m$, $N$ and $x_1,\dots,x_N\in\R^m$,
    $\hatRad_N(\Psi)\le\bigl(1+6\sqrt{\log32}+12\sqrt2\bigr)\sqrt{12}\,\sqrt{(m+1)/N}$;
    numerically the constant is at most $101$. -/)
  (proof := /-- Lemma~\ref{lem:psi-complexity-of-haussler} with
    Lemma~\ref{lem:tanh-haussler}. -/)]
theorem tanh_productRademacher_le_explicit (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    productRademacher (tanhFeature m) N x ≤
      (1 + 6 * √(Real.log (4 * 8)) + 12 * √2) * √((2 * 6 : ℕ) : ℝ) * √(((m : ℝ) + 1) / N) :=
  tanh_productRademacher_le_of_haussler (by norm_num) (by norm_num) tanh_hausslerCovering m N x

/-- **Lemma `lem:tanh-complexity` (b).**  There is an absolute constant `C_P` such that for every
dimension `m`, every `N` and every sample `x`, `\hatRad_N(Φ) ≤ C_P √((m+1)/N)` for the `tanh`
feature class. -/
@[blueprint "lem:tanh-complexity"
  (statement := /-- (a) The pseudo-dimension of the class $\Phi=\{\varphi_z:z\in Z\}$ of $\tanh$
    ridge functions $x\mapsto\tanh(w^\top x-b)$, $(w,b)\in\R^m\times\R$, is at most $m+1$.
    (b) There is an absolute constant $C_{\mathrm P}$ such that for every $N$ and every
    $x_1,\dots,x_N$, $\hatRad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$, hence
    $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$. A crude evaluation through Haussler's covering
    bound and Dudley's entropy integral gives $C_{\mathrm P}\le43$. -/)]
theorem tanh_featureRademacher_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)),
      featureRademacher (tanhFeature m) N x ≤ C * √(((m : ℝ) + 1) / N) :=
  ⟨(1 + 6 * √(Real.log (2 * 8)) + 12 * √2) * √(6 : ℕ), by positivity,
    fun m N x => tanh_featureRademacher_le_explicit m N x⟩

/-- **Lemma `lem:psi-complexity`.**  There is an absolute constant `C'_P` with
`\hatRad_N(Ψ) ≤ C'_P √((m+1)/N)` for the product class of the `tanh` feature. -/
@[blueprint "lem:psi-complexity"
  (statement := /-- Assume (A3). For every $N$ and every $x_1,\dots,x_N$,
    $\hatRad_N(\Psi)\le C'_{\mathrm P}\sqrt{(m+1)/N}$ with
    $C'_{\mathrm P}:=\min\{4C_{\mathrm P},63\}$. -/)]
theorem tanh_productRademacher_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)),
      productRademacher (tanhFeature m) N x ≤ C * √(((m : ℝ) + 1) / N) :=
  ⟨(1 + 6 * √(Real.log (4 * 8)) + 12 * √2) * √((2 * 6 : ℕ) : ℝ), by positivity,
    fun m N x => tanh_productRademacher_le_explicit m N x⟩


/-! ### Expected Rademacher complexities -/

/-- The `tanh` feature is continuous in the hidden parameter (used for the separable-class
bridge from empirical to expected Rademacher complexity). -/
theorem tanhFeature_continuous_param (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Continuous fun z : EuclideanSpace ℝ (Fin m) × ℝ => tanhFeature m z x := by
  simp only [tanhFeature_apply]
  exact Real.continuous_tanh.comp ((continuous_fst.inner continuous_const).sub continuous_snd)

/-- The bridge from a uniform empirical bound to the expected Rademacher complexity of the
`tanh` feature class (FoML's `rademacherComplexity_le_of_empirical_le_separable`). -/
theorem tanh_expectedFeatureRademacher_le_of_forall (m N : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) [IsProbabilityMeasure Q] {b : ℝ}
    (hb : ∀ x : Fin N → EuclideanSpace ℝ (Fin m), featureRademacher (tanhFeature m) N x ≤ b) :
    expectedFeatureRademacher (tanhFeature m) N Q ≤ b :=
  rademacherComplexity_le_of_empirical_le_separable (μ := Q) (tanhFeature m).φ Prod.fst
    (fun z => ((tanhFeature m).measurable_curry z).comp measurable_fst) zero_le_one
    (fun z x => (tanhFeature m).abs_le_one z x) (tanhFeature_continuous_param m) hb

/-- The bridge from a uniform empirical bound to the expected Rademacher complexity of the
product class of the `tanh` feature. -/
theorem tanh_expectedProductRademacher_le_of_forall (m N : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) [IsProbabilityMeasure Q] {b : ℝ}
    (hb : ∀ x : Fin N → EuclideanSpace ℝ (Fin m), productRademacher (tanhFeature m) N x ≤ b) :
    expectedProductRademacher (tanhFeature m) N Q ≤ b := by
  refine rademacherComplexity_le_of_empirical_le_separable (μ := Q) (productClass (tanhFeature m))
    Prod.fst (fun p => (((tanhFeature m).measurable_curry p.1).mul
      ((tanhFeature m).measurable_curry p.2)).comp measurable_fst) zero_le_one
    (fun p x => ?_) (fun x => ((tanhFeature_continuous_param m x).comp continuous_fst).mul
      ((tanhFeature_continuous_param m x).comp continuous_snd)) hb
  rw [productClass_apply, abs_mul]
  exact mul_le_one₀ ((tanhFeature m).abs_le_one _ _) (abs_nonneg _)
    ((tanhFeature m).abs_le_one _ _)

/-- **`lem:tanh-complexity` (b), expected form.**  The uniform empirical bound lifts to the
expected Rademacher complexity `\Rad_N(Φ) ≤ C_P √((m+1)/N)` for the inputs of an i.i.d. sample
from any `Q` (FoML's `rademacherComplexity_le_of_empirical_le_separable`). -/
@[blueprint "lem:tanh-complexity-expected"
  (statement := /-- Under Lemma~\ref{lem:tanh-complexity}, for every $Q\in\calP(\calX\times\R)$,
    $\Rad_N(\Phi)\le C_{\mathrm P}\sqrt{(m+1)/N}$. -/)]
theorem tanh_expectedFeatureRademacher_le (m N : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) [IsProbabilityMeasure Q] :
    ∃ C : ℝ, 0 ≤ C ∧ expectedFeatureRademacher (tanhFeature m) N Q ≤ C * √(((m : ℝ) + 1) / N) := by
  obtain ⟨C, hC0, hC⟩ := tanh_featureRademacher_le
  exact ⟨C, hC0, tanh_expectedFeatureRademacher_le_of_forall m N Q (hC m N)⟩

/-- **`lem:psi-complexity`, expected form**: `\Rad_N(Ψ) ≤ C'_P √((m+1)/N)`. -/
@[blueprint "lem:psi-complexity-expected"
  (statement := /-- Under Lemma~\ref{lem:psi-complexity}, for every $Q\in\calP(\calX\times\R)$,
    $\Rad_N(\Psi)\le C'_{\mathrm P}\sqrt{(m+1)/N}$. -/)]
theorem tanh_expectedProductRademacher_le (m N : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) [IsProbabilityMeasure Q] :
    ∃ C : ℝ, 0 ≤ C ∧
      expectedProductRademacher (tanhFeature m) N Q ≤ C * √(((m : ℝ) + 1) / N) := by
  obtain ⟨C, hC0, hC⟩ := tanh_productRademacher_le
  exact ⟨C, hC0, tanh_expectedProductRademacher_le_of_forall m N Q (hC m N)⟩

/-- **`lem:tanh-complexity-log`, expected form** (proved):
`\Rad_N(Φ) ≤ 18 √((m+1) log(N+1)/N)`. -/
@[blueprint "lem:tanh-complexity-log-expected"
  (statement := /-- For every $Q\in\calP(\calX\times\R)$,
    $\Rad_N(\Phi)\le18\sqrt{(m+1)\log(N+1)/N}$. -/)]
theorem tanh_expectedFeatureRademacher_le_log (m N : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) [IsProbabilityMeasure Q] :
    expectedFeatureRademacher (tanhFeature m) N Q ≤
      18 * √(((m : ℝ) + 1) * Real.log (N + 1) / N) :=
  tanh_expectedFeatureRademacher_le_of_forall m N Q (tanh_featureRademacher_le_log m N)

/-- **`lem:psi-complexity-log`, expected form** (proved):
`\Rad_N(Ψ) ≤ 26 √((m+1) log(N+1)/N)`. -/
@[blueprint "lem:psi-complexity-log-expected"
  (statement := /-- For every $Q\in\calP(\calX\times\R)$,
    $\Rad_N(\Psi)\le26\sqrt{(m+1)\log(N+1)/N}$. -/)]
theorem tanh_expectedProductRademacher_le_log (m N : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) [IsProbabilityMeasure Q] :
    expectedProductRademacher (tanhFeature m) N Q ≤
      26 * √(((m : ℝ) + 1) * Real.log (N + 1) / N) :=
  tanh_expectedProductRademacher_le_of_forall m N Q (tanh_productRademacher_le_log m N)


end LeanTends2Ridgelet
