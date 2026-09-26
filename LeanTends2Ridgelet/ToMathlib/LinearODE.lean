import Mathlib
import Architect

/-!
# Linear ODEs with constant coefficients and Grönwall-type decay

Elementary facts on the linear ODE `δ' = −A δ` for a continuous linear operator `A` on a
complete normed space, and on exponential decay:

* `eq_zero_of_hasDerivAt_neg_clm`: uniqueness (a solution vanishing at `0` vanishes identically,
  since `t ↦ e^{tA} δ_t` is constant);
* `hasDerivAt_neg_clm_add_closed_form`: the closed form `γ_t = γ_* + e^{−tA}(γ_0 − γ_*)` of the
  affine ODE `γ' = −A γ + b` with `A γ_* = b`;
* `norm_le_exp_mul_of_hasDerivAt_neg`: exponential decay `‖δ_t‖ ≤ e^{−σ t} ‖δ_0‖` under the
  coercivity `σ ‖δ‖² ≤ ⟪δ, A δ⟫` along the solution (inner product space);
* `le_exp_neg_mul_of_forall_mul_le`: a discrete Grönwall inequality,
  `Φ t (1 + K (t − s)) ≤ Φ s` for all `0 ≤ s ≤ t` implies `Φ t ≤ e^{−K t} Φ 0`.

This material belongs upstream (Mathlib, `Mathlib/Analysis/ODE` and
`Mathlib/Analysis/Normed/Algebra/Exponential`).
-/

open Filter Topology

/-! ### Linear ODEs: uniqueness, closed form, exponential decay -/

section LinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniqueness for the linear ODE `δ' = −A δ`: a solution vanishing at `0` vanishes
identically (proof: `t ↦ e^{tA} δ_t` is constant). -/
theorem eq_zero_of_hasDerivAt_neg_clm (A : E →L[ℝ] E) {δ : ℝ → E}
    (hδ : ∀ t, HasDerivAt δ (-(A (δ t))) t) (h0 : δ 0 = 0) (t : ℝ) : δ t = 0 := by
  have hg : ∀ t, HasDerivAt (fun t => NormedSpace.exp (t • A) (δ t)) 0 t := fun t => by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).clm_apply (hδ t)
    refine h1.congr_deriv ?_
    change NormedSpace.exp (t • A) (A (δ t)) + NormedSpace.exp (t • A) (-(A (δ t))) = 0
    rw [map_neg, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    fun t => (hg t).deriv
  have h0' : NormedSpace.exp (t • A) (δ t) = 0 := by
    rw [hconst t 0, h0, map_zero]
  have hball : ∀ B : E →L[ℝ] E, B ∈ Metric.eball (0 : E →L[ℝ] E)
      (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius := fun B => by
    simp [NormedSpace.expSeries_radius_eq_top]
  have hinv := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (Commute.neg_left (Commute.refl (t • A))) (hball _) (hball _)
  rw [neg_add_cancel, NormedSpace.exp_zero] at hinv
  calc δ t = (NormedSpace.exp (-(t • A)) * NormedSpace.exp (t • A)) (δ t) := by
        rw [← hinv]; rfl
    _ = NormedSpace.exp (-(t • A)) (NormedSpace.exp (t • A) (δ t)) := rfl
    _ = 0 := by rw [h0', map_zero]

/-- The closed form of the affine ODE `γ' = −A γ + b`: if `A γ_* = b` then
`γ_t = γ_* + e^{−tA}(γ_0 − γ_*)`. -/
theorem hasDerivAt_neg_clm_add_closed_form (A : E →L[ℝ] E) (b : E) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (-(A (γ t)) + b) t) {γs : E} (hs : A γs = b) (t : ℝ) :
    γ t = γs + NormedSpace.exp (-(t • A)) (γ 0 - γs) := by
  set δ : ℝ → E := fun t => γ t - (γs + NormedSpace.exp (t • (-A)) (γ 0 - γs)) with hδdef
  have hexp : ∀ t, HasDerivAt (fun t => NormedSpace.exp (t • (-A)) (γ 0 - γs))
      (-(A (NormedSpace.exp (t • (-A)) (γ 0 - γs)))) t := fun t => by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t).clm_apply
      (hasDerivAt_const t (γ 0 - γs))
    refine h.congr_deriv ?_
    change (-A) (NormedSpace.exp (t • (-A)) (γ 0 - γs)) + NormedSpace.exp (t • (-A)) 0 = _
    rw [map_zero, add_zero]
    rfl
  have hδ : ∀ t, HasDerivAt δ (-(A (δ t))) t := fun t => by
    refine ((hγ t).sub ((hasDerivAt_const t γs).add (hexp t))).congr_deriv ?_
    simp only [hδdef, map_sub, map_add, hs]
    abel
  have h0 : δ 0 = 0 := by
    change γ 0 - (γs + NormedSpace.exp ((0 : ℝ) • (-A)) (γ 0 - γs)) = 0
    rw [zero_smul, NormedSpace.exp_zero]
    change γ 0 - (γs + (γ 0 - γs)) = 0
    abel
  have := eq_zero_of_hasDerivAt_neg_clm A hδ h0 t
  rw [hδdef] at this
  simp only [sub_eq_zero] at this
  rw [this, smul_neg]

/-- Exponential decay for `δ' = −A δ` under the coercivity `σ ‖δ‖² ≤ ⟪δ, A δ⟫` along the
solution: `‖δ_t‖ ≤ e^{−σ t} ‖δ_0‖` for `t ≥ 0`. -/
theorem norm_le_exp_mul_of_hasDerivAt_neg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {δ : ℝ → F} {A : F → F} {σ : ℝ}
    (hδ : ∀ t, HasDerivAt δ (-(A (δ t))) t)
    (hA : ∀ t, σ * ‖δ t‖ ^ 2 ≤ inner ℝ (δ t) (A (δ t))) {t : ℝ} (ht : 0 ≤ t) :
    ‖δ t‖ ≤ Real.exp (-σ * t) * ‖δ 0‖ := by
  have hf : ∀ t, HasDerivAt (fun t => Real.exp (2 * σ * t) * ‖δ t‖ ^ 2)
      (Real.exp (2 * σ * t) * (2 * σ) * ‖δ t‖ ^ 2 +
        Real.exp (2 * σ * t) * (2 * inner ℝ (δ t) (-(A (δ t))))) t := fun t => by
    have h1 : HasDerivAt (fun t => Real.exp (2 * σ * t)) (Real.exp (2 * σ * t) * (2 * σ)) t := by
      have := ((hasDerivAt_id t).const_mul (2 * σ)).exp
      simpa using this
    exact h1.mul (hδ t).norm_sq
  have hanti : Antitone fun t => Real.exp (2 * σ * t) * ‖δ t‖ ^ 2 := by
    refine antitone_of_deriv_nonpos (fun t => (hf t).differentiableAt) fun t => ?_
    rw [(hf t).deriv, inner_neg_right]
    have := hA t
    have hpos : 0 < Real.exp (2 * σ * t) := Real.exp_pos _
    nlinarith
  have h := hanti ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have h2 : ‖δ t‖ ^ 2 ≤ (Real.exp (-σ * t) * ‖δ 0‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (2 * σ * t) * Real.exp ((2 : ℕ) * (-σ * t)) = 1 := by
      rw [← Real.exp_add]
      simp only [Nat.cast_ofNat]
      rw [show 2 * σ * t + 2 * (-σ * t) = 0 by ring, Real.exp_zero]
    have hpos : 0 < Real.exp (2 * σ * t) := Real.exp_pos _
    have hpos' : 0 < Real.exp ((2 : ℕ) * (-σ * t)) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h hpos'.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end LinearODE

/-! ### A discrete Grönwall inequality -/

/-- **A discrete Grönwall inequality.** If `Φ t (1 + K (t − s)) ≤ Φ s` for all `0 ≤ s ≤ t` and
`K ≥ 0`, then `Φ t ≤ e^{−K t} Φ 0` for `t ≥ 0`.  (Iterate on the partition `k t/n`,
`k = 0, …, n`, and let `n → ∞`.) -/
@[blueprint "lem:discrete-gronwall"
  (statement := /-- Let $K\ge0$ and $\Phi\colon[0,\infty)\to\R$ with
    $\Phi(t)\,(1+K(t-s))\le\Phi(s)$ for all $0\le s\le t$. Then $\Phi(t)\le e^{-Kt}\Phi(0)$ for all
    $t\ge0$. (Iterating on the partition $kt/n$ gives $\Phi(t)(1+Kt/n)^n\le\Phi(0)$; let
    $n\to\infty$.) -/)]
theorem le_exp_neg_mul_of_forall_mul_le {Φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s t, 0 ≤ s → s ≤ t → Φ t * (1 + K * (t - s)) ≤ Φ s) {t : ℝ} (ht : 0 ≤ t) :
    Φ t ≤ Real.exp (-(K * t)) * Φ 0 := by
  /-- Step 1: iterate on the partition `k t / n`: `Φ(k t/n) (1 + K t/n)^k ≤ Φ(0)`. -/
  have key : ∀ n : ℕ, ∀ k : ℕ, k ≤ n → 0 < n →
      Φ (k * (t / n)) * (1 + K * (t / n)) ^ k ≤ Φ 0 := by
    intro n k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk hn
      have hh : 0 ≤ t / n := by positivity
      have h1 := h (k * (t / n)) ((k + 1 : ℕ) * (t / n)) (by positivity)
        (by push_cast; nlinarith)
      have h2 : ((k + 1 : ℕ) : ℝ) * (t / n) - k * (t / n) = t / n := by push_cast; ring
      rw [h2] at h1
      have h3 : 0 ≤ (1 + K * (t / n)) ^ k := by positivity
      calc Φ ((k + 1 : ℕ) * (t / n)) * (1 + K * (t / n)) ^ (k + 1)
          = Φ ((k + 1 : ℕ) * (t / n)) * (1 + K * (t / n)) * (1 + K * (t / n)) ^ k := by ring
        _ ≤ Φ (k * (t / n)) * (1 + K * (t / n)) ^ k := by gcongr
        _ ≤ Φ 0 := ih (by omega) hn
  /-- Step 2: `Φ t ≤ Φ 0 / (1 + K t / n)^n` for every `n ≥ 1`. -/
  have hn : ∀ n : ℕ, 0 < n → Φ t ≤ Φ 0 / (1 + K * t / n) ^ n := by
    intro n hn
    have h1 := key n n le_rfl hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : (n : ℝ) * (t / n) = t := by field_simp
    rw [h2] at h1
    have h3 : 0 < (1 + K * t / n) ^ n := by positivity
    rw [le_div_iff₀ h3]
    have h4 : K * (t / n) = K * t / n := by ring
    rwa [h4] at h1
  /-- Step 3: let `n → ∞`, using `(1 + x/n)^n → e^x`. -/
  have hlim : Tendsto (fun n : ℕ => Φ 0 / (1 + K * t / n) ^ n) atTop
      (𝓝 (Φ 0 / Real.exp (K * t))) :=
    tendsto_const_nhds.div (Real.tendsto_one_add_div_pow_exp (K * t)) (Real.exp_pos _).ne'
  have hev : ∀ᶠ n : ℕ in atTop, Φ t ≤ Φ 0 / (1 + K * t / n) ^ n :=
    (eventually_gt_atTop 0).mono fun n hn' => hn n hn'
  have := ge_of_tendsto hlim hev
  rwa [Real.exp_neg, ← div_eq_inv_mul]
