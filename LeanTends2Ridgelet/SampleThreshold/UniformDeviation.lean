import Mathlib
import Architect
import FoML.Generalization.Confidence
import OperatorRidgelet.ToMathlib.IntegratedSampling
import LeanTends2Ridgelet.ToFoML.Contraction
import LeanTends2Ridgelet.ToFoML.McDiarmid
import LeanTends2Ridgelet.ToFoML.Symmetrization
import LeanTends2Ridgelet.Setting.Rademacher
import LeanTends2Ridgelet.Basic.Minimizer
import LeanTends2Ridgelet.Structure.GradientFlow

/-!
# Uniform deviation over `𝒫_B` (`lem:uniform-deviation`), and the deviations `G_N`, `H_N`

Section 5 of the paper.  For the class `𝒫_B = {ρ : ∫ |a| dρ ≤ B}` of particle measures and the
quadratic loss `ℓ(F, y) = ½ (F − y)²`, the uniform deviations
`G_± = sup_{ρ ∈ 𝒫_B} ±(L̃(ρ) − L_N(ρ))` and `G = sup_ρ |L_N(ρ) − L̃(ρ)|` satisfy

* `lem:uniform-deviation-rademacher`: `\hatRad_N({F_ρ : ρ ∈ 𝒫_B}) = B \hatRad_N(Φ)`;
* `lem:uniform-deviation-expectation`: `𝔼 G_± ≤ 2B(B + Ymax) \Rad_N(Φ)`;
* `lem:uniform-deviation`: with probability at least `1 − δ`,
  `G ≤ 2B(B + Ymax) \Rad_N(Φ) + ((B + Ymax)²/2) √(log(2/δ)/(2N))`.

The proof instantiates FoML (lean-rademacher) through the general material of `ToFoML/`:
the one-sided symmetrization `integral_iSup_integral_sub_mean_le` (from FoML's
`symmetrization_equation`, in the one-sided form needed for the constant `2B(B+Ymax)`), the
one-sided contraction principle for arbitrary classes
`empiricalRademacherComplexity_without_abs_contraction` (from FoML's finite-class theorem), and
McDiarmid's inequality `measure_sub_integral_ge_le_of_bounded_difference` (from FoML's
`mcdiarmid_inequality_pos_iid_of_const`).

FoML's symmetrization and McDiarmid need a *countable* class (measurability of the suprema).
The class `𝒫_B` is uncountable; following the paper's remark on measurability we prove that,
for a separable hidden-parameter space `Z` and a feature map continuous in `z`, the suprema
over `𝒫_B` equal the suprema over the countable subclass `𝒫_B⁰` of finitely supported measures
with rational amplitude `±q` and atoms in a countable dense subset of `Z`
(`exists_mem_PB0_discrepancy_le`, a Maurey-type sampling argument through
`integral_integral_norm_sq_sampleMean_le` of OperatorRidgelet).  Labels `|y| ≤ Ymax` are only
assumed `Q`-almost everywhere; the loss class used for the FoML machinery clips the label to
`[−Ymax, Ymax]`, which does not change `G_±` on a set of full measure.

The last section proves the uniform deviations of the fixed classes `{φ_z e}` (`lem:GN`) and
`Ψ = {φ_z φ_{z'}}` (`lem:HN`) directly from FoML's separable-class confidence bound.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace LeanTends2Ridgelet

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The class `𝒫_B` -/

section PB

variable {B : ℝ}

theorem PB.isProbabilityMeasure {ρ : Measure (ℝ × Z)} (h : ρ ∈ PB B) :
    IsProbabilityMeasure ρ := h.1

theorem PB.integrable_fst {ρ : Measure (ℝ × Z)} (h : ρ ∈ PB B) :
    Integrable (fun θ : ℝ × Z => θ.1) ρ := h.2.1

theorem PB.integral_abs_fst_le {ρ : Measure (ℝ × Z)} (h : ρ ∈ PB B) :
    ∫ θ, |θ.1| ∂ρ ≤ B := h.2.2

/-- The realization of `ρ ∈ 𝒫_B` is bounded by `B`. -/
@[blueprint "lem:PB-realization-bound"
  (statement := /-- For $\rho\in\calP_B$ and every $x\in\calX$, $|F_\rho(x)|\le B$. -/)]
theorem abs_realization_le_of_mem_PB (Φ : Feature X Z) {ρ : Measure (ℝ × Z)} (h : ρ ∈ PB B)
    (x : X) : |realization Φ ρ x| ≤ B :=
  (abs_realization_le Φ ρ h.2.1 x).trans h.2.2

/-- The realization of a point mass `δ_{(a, z)}` is `a φ_z`. -/
theorem realization_dirac (Φ : Feature X Z) (a : ℝ) (z : Z) (x : X) :
    realization Φ (Measure.dirac (a, z)) x = a * Φ z x :=
  integral_dirac' _ _
    (measurable_fst.mul ((Φ.measurable_swap x).comp measurable_snd)).stronglyMeasurable

/-- The point mass `δ_{(a, z)}` with `|a| ≤ B` belongs to `𝒫_B`. -/
@[blueprint "lem:dirac-mem-PB"
  (statement := /-- For $|a|\le B$ and $z\in Z$, $\delta_{(a,z)}\in\calP_B$. -/)]
theorem dirac_mem_PB {a : ℝ} (ha : |a| ≤ B) (z : Z) : Measure.dirac (a, z) ∈ PB B := by
  refine ⟨inferInstance, integrable_dirac' measurable_fst.stronglyMeasurable enorm_lt_top, ?_⟩
  rw [integral_dirac' _ _ measurable_fst.abs.stronglyMeasurable]
  exact ha

/-- `𝒫_B` is nonempty for `B ≥ 0` (it contains `δ_{(0, z)}`). -/
theorem PB.nonempty [Nonempty Z] (hB : 0 ≤ B) : Nonempty (PB (Z := Z) B) :=
  ⟨⟨_, dirac_mem_PB (a := 0) (by simpa using hB) (Classical.arbitrary Z)⟩⟩

end PB

/-! ### Step 1: the Rademacher complexity of `ℋ_B = {F_ρ : ρ ∈ 𝒫_B}` -/

section Reduction

variable {N : ℕ} (Φ : Feature X Z)

/-- The signed empirical mean `ψ_σ(z) = (1/N) ∑_k σ_k φ_z(x_k)` is bounded by one. -/
theorem abs_signed_feature_mean_le_one (x : Fin N → X) (σ : Signs N) (z : Z) :
    |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ z (x k)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  calc (N : ℝ)⁻¹ * |∑ k, (σ k : ℝ) * Φ z (x k)|
      ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
        rw [abs_mul, Signs.apply_abs', one_mul]
        exact Φ.abs_apply_le_one _ _
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN; simp
        · rw [inv_mul_cancel₀ (by positivity)]

/-- `z ↦ ψ_σ(z)` is measurable. -/
theorem measurable_signed_feature_mean (x : Fin N → X) (σ : Signs N) :
    Measurable fun z : Z => (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ z (x k) :=
  (Finset.measurable_sum _ fun k _ => (Φ.measurable_swap (x k)).const_mul _).const_mul _

/-- Fubini for a finite sum: `(1/N) ∑_k σ_k F_ρ(x_k) = ∫ a ψ_σ(z) ρ(da dz)`. -/
theorem signed_sum_realization_eq {ρ : Measure (ℝ × Z)}
    (hρ : Integrable (fun θ : ℝ × Z => θ.1) ρ) (x : Fin N → X) (σ : Signs N) :
    (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k) =
      ∫ θ, θ.1 * ((N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ θ.2 (x k)) ∂ρ := by
  have hint : ∀ k, Integrable (fun θ : ℝ × Z => (σ k : ℝ) * (θ.1 * Φ θ.2 (x k))) ρ :=
    fun k => (integrable_fst_mul_feature Φ ρ hρ (x k)).const_mul _
  calc (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)
      = (N : ℝ)⁻¹ * ∑ k, ∫ θ, (σ k : ℝ) * (θ.1 * Φ θ.2 (x k)) ∂ρ := by
        simp only [realization, integral_const_mul]
    _ = (N : ℝ)⁻¹ * ∫ θ, ∑ k, (σ k : ℝ) * (θ.1 * Φ θ.2 (x k)) ∂ρ := by
        rw [integral_finsetSum _ fun k _ => hint k]
    _ = ∫ θ, (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * (θ.1 * Φ θ.2 (x k)) ∂ρ := by
        rw [integral_const_mul]
    _ = ∫ θ, θ.1 * ((N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ θ.2 (x k)) ∂ρ := by
        refine integral_congr_ae (ae_of_all _ fun θ : ℝ × Z => ?_)
        dsimp only
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- **Step 1 of `lem:uniform-deviation`** (one-sided, for one sign vector): for `B ≥ 0`,
`sup_{ρ ∈ 𝒫_B} (1/N) ∑_k σ_k F_ρ(x_k) = B sup_z |ψ_σ(z)|`.  The upper bound is Fubini and
`∫ |a| dρ ≤ B`; the lower bound is attained by `ρ = δ_{(±B, z)}`. -/
@[blueprint "lem:uniform-deviation-rademacher-sign"
  (statement := /-- Let $B\ge0$, $x_1,\dots,x_N\in\calX$ and $\sigma\in\{\pm1\}^N$, and let
    $\psi_\sigma(z):=\frac1N\sum_i\sigma_i\varphi_z(x_i)$. Then
    $\sup_{\rho\in\calP_B}\frac1N\sum_i\sigma_iF_\rho(x_i)=B\sup_{z\in Z}|\psi_\sigma(z)|$
    (and the same with $\bigl|\frac1N\sum_i\sigma_iF_\rho(x_i)\bigr|$ on the left). -/)]
theorem iSup_PB_signed_sum_realization [Nonempty Z] {B : ℝ} (hB : 0 ≤ B) (x : Fin N → X)
    (σ : Signs N) :
    (⨆ ρ : PB (Z := Z) B, (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)) =
        B * ⨆ z, |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ z (x k)| ∧
      (⨆ ρ : PB (Z := Z) B, |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)|) =
        B * ⨆ z, |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ z (x k)| := by
  haveI := PB.nonempty (Z := Z) hB
  set ψ : Z → ℝ := fun z => (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * Φ z (x k) with hψ
  have hψ1 : ∀ z, |ψ z| ≤ 1 := abs_signed_feature_mean_le_one Φ x σ
  have hCbdd : BddAbove (Set.range fun z => |ψ z|) := ⟨1, by rintro _ ⟨z, rfl⟩; exact hψ1 z⟩
  set C : ℝ := ⨆ z, |ψ z| with hC
  have hC0 : 0 ≤ C := Real.iSup_nonneg fun z => abs_nonneg _
  have hψC : ∀ z, |ψ z| ≤ C := fun z => le_ciSup hCbdd z
  /-- Upper bound: `|(1/N) ∑ σ_k F_ρ(x_k)| = |∫ a ψ_σ(z) dρ| ≤ C ∫ |a| dρ ≤ B C`. -/
  have hfwd : ∀ ρ : PB (Z := Z) B,
      |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)| ≤ B * C := by
    intro ρ
    rw [signed_sum_realization_eq Φ ρ.2.2.1 x σ]
    have hint : Integrable (fun θ : ℝ × Z => |θ.1 * ψ θ.2|) ρ :=
      ρ.2.2.1.abs.mono' (measurable_fst.mul ((measurable_signed_feature_mean Φ x σ).comp
        measurable_snd)).abs.aestronglyMeasurable (ae_of_all _ fun θ : ℝ × Z => by
          simp only [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hψ1 _))
    calc |∫ θ : ℝ × Z, θ.1 * ψ θ.2 ∂ρ| ≤ ∫ θ : ℝ × Z, |θ.1 * ψ θ.2| ∂ρ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ : ℝ × Z, |θ.1| * C ∂ρ := integral_mono hint (ρ.2.2.1.abs.mul_const C)
          fun θ : ℝ × Z => by
          simp only [abs_mul]
          exact mul_le_mul_of_nonneg_left (hψC _) (abs_nonneg _)
      _ = (∫ θ : ℝ × Z, |θ.1| ∂ρ) * C := integral_mul_const _ _
      _ ≤ B * C := mul_le_mul_of_nonneg_right ρ.2.2.2 hC0
  have hfwd' : ∀ ρ : PB (Z := Z) B,
      (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k) ≤ B * C :=
    fun ρ => (le_abs_self _).trans (hfwd ρ)
  /-- Lower bound: `ρ = δ_{(B s, z)}` with `s = sign ψ_σ(z)` gives the value `B |ψ_σ(z)|`. -/
  have hwit : ∀ z, ∃ ρ : PB (Z := Z) B,
      (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k) = B * |ψ z| := by
    intro z
    set s : ℝ := if 0 ≤ ψ z then 1 else -1 with hs
    have hs1 : |s| = 1 := by rw [hs]; split_ifs <;> simp
    have hsψ : s * ψ z = |ψ z| := by
      rw [hs]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    refine ⟨⟨_, dirac_mem_PB (a := B * s) (by rw [abs_mul, hs1, mul_one, abs_of_nonneg hB]) z⟩,
      ?_⟩
    simp only [realization_dirac]
    rw [← hsψ]
    simp only [hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hbdd : BddAbove (Set.range fun ρ : PB (Z := Z) B =>
      (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)) :=
    ⟨B * C, by rintro _ ⟨ρ, rfl⟩; exact hfwd' ρ⟩
  have hbdd' : BddAbove (Set.range fun ρ : PB (Z := Z) B =>
      |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)|) :=
    ⟨B * C, by rintro _ ⟨ρ, rfl⟩; exact hfwd ρ⟩
  have hle : B * C ≤ ⨆ ρ : PB (Z := Z) B, (N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k) := by
    rw [hC, Real.mul_iSup_of_nonneg hB]
    refine ciSup_le fun z => ?_
    obtain ⟨ρ, hρ⟩ := hwit z
    exact hρ ▸ le_ciSup hbdd ρ
  have hle' : B * C ≤
      ⨆ ρ : PB (Z := Z) B, |(N : ℝ)⁻¹ * ∑ k, (σ k : ℝ) * realization Φ ρ (x k)| := by
    rw [hC, Real.mul_iSup_of_nonneg hB]
    refine ciSup_le fun z => ?_
    obtain ⟨ρ, hρ⟩ := hwit z
    refine le_trans (le_of_eq ?_) (le_ciSup hbdd' ρ)
    rw [hρ, abs_of_nonneg (mul_nonneg hB (abs_nonneg _))]
  exact ⟨le_antisymm (ciSup_le hfwd') hle, le_antisymm (ciSup_le hfwd) hle'⟩

/-- **`lem:uniform-deviation` (i), the Rademacher complexity of `ℋ_B`.** For `B ≥ 0`, the
one-sided empirical Rademacher complexity of `{F_ρ : ρ ∈ 𝒫_B}` on `x` is `B \hatRad_N(Φ)`.  No
symmetry of the feature class is needed: `𝒫_B` contains `δ_{(±B, z)}`, so `ℋ_B = −ℋ_B`. -/
@[blueprint "lem:uniform-deviation-rademacher"
  (statement := /-- Let $B\ge0$ and $x_1,\dots,x_N\in\calX$. Then, in the one-sided
    convention of the paper, $\hatRad_N(\calH_B)=B\,\hatRad_N(\Phi)$ for
    $\calH_B=\{F_\rho:\rho\in\calP_B\}$, where $\hatRad_N(\Phi)=\E_\sigma\sup_z|\psi_\sigma(z)|$
    is `featureRademacher`. -/)]
theorem empiricalRademacherOneSided_PB_eq [Nonempty Z] {B : ℝ} (hB : 0 ≤ B) (x : Fin N → X) :
    empiricalRademacherComplexity_without_abs N (fun ρ : PB (Z := Z) B => realization Φ ρ) x =
      B * featureRademacher Φ N x := by
  unfold empiricalRademacherComplexity_without_abs featureRademacher
    empiricalRademacherComplexity
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => (iSup_PB_signed_sum_realization Φ hB x σ).1

/-- The same identity in the absolute convention: `\hatRad_N(ℋ_B) = B \hatRad_N(Φ)`. -/
@[blueprint "lem:uniform-deviation-rademacher-abs"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:uniform-deviation-rademacher}, also
    in the absolute convention $\hatRad_N(\calH_B)=B\,\hatRad_N(\Phi)$. -/)]
theorem empiricalRademacher_PB_eq [Nonempty Z] {B : ℝ} (hB : 0 ≤ B) (x : Fin N → X) :
    empiricalRademacherComplexity N (fun ρ : PB (Z := Z) B => realization Φ ρ) x =
      B * featureRademacher Φ N x := by
  unfold featureRademacher empiricalRademacherComplexity
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => (iSup_PB_signed_sum_realization Φ hB x σ).2

/-- For a feature class closed under negation (`φ_{z'} = −φ_z`, as for `tanh`), the absolute
and the one-sided conventions of `\hatRad_N(Φ)` agree (FoML's
`empiricalRademacherComplexity_eq_without_abs_of_neg_closed`). -/
@[blueprint "lem:feature-rademacher-symmetric"
  (statement := /-- If for every $z\in Z$ there is $z'\in Z$ with $\varphi_{z'}=-\varphi_z$ (for
    $\tanh$, $z'=-z$), then $\hatRad_N(\Phi)$ coincides with the one-sided complexity
    $\E_\sigma\sup_z\frac1N\sum_i\sigma_i\varphi_z(x_i)$ of the paper. -/)]
theorem featureRademacher_eq_oneSided [Nonempty Z]
    (hsym : ∀ z : Z, ∃ z' : Z, ∀ x, Φ z' x = -Φ z x) (x : Fin N → X) :
    featureRademacher Φ N x = empiricalRademacherComplexity_without_abs N Φ.φ x :=
  empiricalRademacherComplexity_eq_without_abs_of_neg_closed N Φ.φ x 1 zero_le_one
    (fun z k => Φ.abs_le_one z (x k)) fun z => by
      obtain ⟨z', hz'⟩ := hsym z
      exact ⟨z', funext fun y => hz' y⟩

end Reduction

/-! ### The clipped quadratic loss class -/

section Loss

theorem clip_eq_self {Y y : ℝ} (h : |y| ≤ Y) : clip Y y = y := by
  unfold clip
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clip_le {Y : ℝ} (hY : 0 ≤ Y) (y : ℝ) : |clip Y y| ≤ Y := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem abs_clip_sub_clip_le (Y u v : ℝ) : |clip Y u - clip Y v| ≤ |u - v| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem continuous_clip (Y : ℝ) : Continuous (clip Y) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem measurable_clip (Y : ℝ) : Measurable (clip Y) := (continuous_clip Y).measurable

variable (Φ : Feature X Z)

theorem measurable_lossClass (Ymax : ℝ) (ρ : Measure (ℝ × Z)) [SFinite ρ] :
    Measurable (lossClass Φ Ymax ρ) :=
  ((((measurable_realization Φ ρ).comp measurable_fst).sub
    ((measurable_clip Ymax).comp measurable_snd)).pow_const 2).const_mul _

theorem lossClass_nonneg (Ymax : ℝ) (ρ : Measure (ℝ × Z)) (p : X × ℝ) :
    0 ≤ lossClass Φ Ymax ρ p := by
  unfold lossClass; positivity

theorem lossClass_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B)
    (p : X × ℝ) : lossClass Φ Ymax ρ p ≤ (B + Ymax) ^ 2 / 2 := by
  unfold lossClass
  have h1 := abs_realization_le_of_mem_PB Φ hρ p.1
  have h2 := abs_clip_le hY p.2
  have h3 : |realization Φ ρ p.1 - clip Ymax p.2| ≤ B + Ymax :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  have h4 : (realization Φ ρ p.1 - clip Ymax p.2) ^ 2 ≤ (B + Ymax) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  linarith

theorem abs_lossClass_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B)
    (p : X × ℝ) : |lossClass Φ Ymax ρ p| ≤ (B + Ymax) ^ 2 / 2 := by
  rw [abs_of_nonneg (lossClass_nonneg Φ Ymax ρ p)]
  exact lossClass_le Φ hY hρ p

/-- The loss is `(B + Ymax)`-Lipschitz in the realization: for `ρ, ρ' ∈ 𝒫_B`,
`|ℓ̃_ρ(p) − ℓ̃_{ρ'}(p)| ≤ (B + Ymax) |F_ρ(x) − F_{ρ'}(x)|`. -/
theorem abs_lossClass_sub_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) {ρ ρ' : Measure (ℝ × Z)}
    (hρ : ρ ∈ PB B) (hρ' : ρ' ∈ PB B) (p : X × ℝ) :
    |lossClass Φ Ymax ρ p - lossClass Φ Ymax ρ' p| ≤
      (B + Ymax) * |realization Φ ρ p.1 - realization Φ ρ' p.1| := by
  unfold lossClass
  have h1 := abs_realization_le_of_mem_PB Φ hρ p.1
  have h2 := abs_realization_le_of_mem_PB Φ hρ' p.1
  have h3 := abs_clip_le hY p.2
  set u := realization Φ ρ p.1
  set v := realization Φ ρ' p.1
  set y := clip Ymax p.2
  have hid : (1 / 2) * (u - y) ^ 2 - (1 / 2) * (v - y) ^ 2 = (u - v) * ((u + v - 2 * y) / 2) := by
    ring
  rw [hid, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc |u + v - 2 * y| ≤ |u| + |v| + 2 * |y| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
        rw [abs_mul, abs_two]
    _ ≤ B + B + 2 * Ymax := by linarith
    _ = (B + Ymax) * 2 := by ring

/-- Under `|Y| ≤ Ymax` `Q`-a.e., the risk with labels is the `Q`-mean of the clipped loss. -/
theorem tildeRisk_eq_integral_lossClass {Ymax : ℝ} (Q : Measure (X × ℝ))
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (ρ : Measure (ℝ × Z)) :
    tildeRisk Φ Q ρ = ∫ p, lossClass Φ Ymax ρ p ∂Q := by
  unfold tildeRisk lossClass
  rw [← integral_const_mul]
  refine integral_congr_ae (hY.mono fun p hp => ?_)
  dsimp only
  rw [clip_eq_self hp]

/-- On a sample with `|y_k| ≤ Ymax`, the empirical risk is the sample mean of the clipped
loss. -/
theorem sampleRisk_eq_sum_lossClass {Ymax : ℝ} {N : ℕ} (ω : Fin N → X × ℝ)
    (hω : ∀ k, |(ω k).2| ≤ Ymax) (ρ : Measure (ℝ × Z)) :
    sampleRisk Φ ω ρ = (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) := by
  unfold sampleRisk empiricalRisk lossClass
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [clip_eq_self (hω k)]
  ring

/-- On the full-measure set of samples with `|y_k| ≤ Ymax`, the deviations of the paper are
the clipped ones. -/
theorem uniformDevPlus_eq_cdevPlus {Ymax : ℝ} (Q : Measure (X × ℝ))
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (B : ℝ) {N : ℕ} (ω : Fin N → X × ℝ)
    (hω : ∀ k, |(ω k).2| ≤ Ymax) : uniformDevPlus Φ Q B ω = cdevPlus Φ Q B Ymax ω := by
  unfold uniformDevPlus cdevPlus
  refine iSup_congr fun ρ => ?_
  rw [tildeRisk_eq_integral_lossClass Φ Q hY, sampleRisk_eq_sum_lossClass Φ ω hω]

theorem uniformDevMinus_eq_cdevMinus {Ymax : ℝ} (Q : Measure (X × ℝ))
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (B : ℝ) {N : ℕ} (ω : Fin N → X × ℝ)
    (hω : ∀ k, |(ω k).2| ≤ Ymax) : uniformDevMinus Φ Q B ω = cdevMinus Φ Q B Ymax ω := by
  unfold uniformDevMinus cdevMinus
  refine iSup_congr fun ρ => ?_
  rw [tildeRisk_eq_integral_lossClass Φ Q hY, sampleRisk_eq_sum_lossClass Φ ω hω]

theorem uniformDev_eq_cdev {Ymax : ℝ} (Q : Measure (X × ℝ))
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (B : ℝ) {N : ℕ} (ω : Fin N → X × ℝ)
    (hω : ∀ k, |(ω k).2| ≤ Ymax) : uniformDev Φ Q B ω = cdev Φ Q B Ymax ω := by
  unfold uniformDev cdev
  refine iSup_congr fun ρ => ?_
  rw [tildeRisk_eq_integral_lossClass Φ Q hY, sampleRisk_eq_sum_lossClass Φ ω hω]

end Loss

/-! ### The countable subclass `𝒫_B⁰` and its density -/

section Countable

variable (Φ : Feature X Z)

theorem abs_ampSign (a : ℝ) : |ampSign a| = 1 := by
  unfold ampSign; split_ifs <;> simp

theorem abs_mul_ampSign (a : ℝ) : |a| * ampSign a = a := by
  unfold ampSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem measurable_ampSign : Measurable ampSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The realization of the empirical particle measure. -/
theorem realization_particleMeasure {M : ℕ} (θ : Fin M → ℝ × Z) (x : X) :
    realization Φ (particleMeasure θ) x = (1 / M) * ∑ j, (θ j).1 * Φ (θ j).2 x := by
  unfold realization
  exact integral_particleMeasure
    (measurable_fst.mul ((Φ.measurable_swap x).comp measurable_snd)).stronglyMeasurable θ

/-- A particle measure with `M ≥ 1` particles of amplitude at most `B` belongs to `𝒫_B`. -/
theorem particleMeasure_mem_PB {B : ℝ} {M : ℕ} (hM : M ≠ 0) (θ : Fin M → ℝ × Z)
    (hθ : ∀ j, |(θ j).1| ≤ B) : particleMeasure θ ∈ PB B := by
  refine ⟨⟨?_⟩, integrable_particleMeasure measurable_fst.stronglyMeasurable θ, ?_⟩
  · rw [particleMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hM) (ENNReal.natCast_ne_top M)
  · rw [integral_particleMeasure measurable_fst.abs.stronglyMeasurable]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    calc (1 / M : ℝ) * ∑ j, |(θ j).1| ≤ (1 / M : ℝ) * ∑ _j : Fin M, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hθ j) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

theorem PB0_subset_PB (B : ℝ) (Z₀ : Set Z) : PB0 B Z₀ ⊆ PB B := Set.inter_subset_right

/-- `𝒫_B⁰` is countable. -/
@[blueprint "lem:PB0-countable"
  (statement := /-- $\calP_B^0$ is countable. -/)]
theorem PB0_countable (B : ℝ) {Z₀ : Set Z} (hZ₀ : Z₀.Countable) : (PB0 B Z₀).Countable := by
  haveI := hZ₀.to_subtype
  exact (Set.countable_range _).mono Set.inter_subset_left

/-- `𝒫_B⁰` is nonempty for `B ≥ 0` and `Z₀ ≠ ∅`. -/
theorem PB0_nonempty {B : ℝ} (hB : 0 ≤ B) {Z₀ : Set Z} (hZ₀ : Z₀.Nonempty) :
    (PB0 B Z₀).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hZ₀
  refine ⟨_, ⟨⟨1, (0 : ℚ), fun _ => true, fun _ => ⟨z₀, hz₀⟩⟩, rfl⟩, ?_⟩
  exact particleMeasure_mem_PB one_ne_zero _ fun j => by simp [hB]

/-! #### The reweighted law `ρ̃ = (|a|/B') ρ` -/

/-- `F_ρ = 0` when `∫ |a| dρ = 0`. -/
theorem realization_eq_zero_of_integral_abs_fst_eq_zero {ρ : Measure (ℝ × Z)}
    (hρ : Integrable (fun θ : ℝ × Z => θ.1) ρ) (h0 : ∫ θ, |θ.1| ∂ρ = 0) (x : X) :
    realization Φ ρ x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun θ => abs_nonneg _) hρ.abs).mp h0
  unfold realization
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with θ hθ
  simp only [Pi.zero_apply, abs_eq_zero] at hθ
  simp [hθ]

theorem integral_tilted (ρ : Measure (ℝ × Z)) {B' : ℝ} (hB' : 0 < B') (g : ℝ × Z → ℝ) :
    ∫ θ, g θ ∂(tilted ρ B') = ∫ θ, (|θ.1| / B') * g θ ∂ρ := by
  unfold tilted
  rw [integral_withDensity_eq_integral_smul (measurable_fst.abs.div_const B').real_toNNReal]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]

theorem isProbabilityMeasure_tilted {ρ : Measure (ℝ × Z)}
    (hρ : Integrable (fun θ : ℝ × Z => θ.1) ρ) (hB' : 0 < ∫ θ, |θ.1| ∂ρ) :
    IsProbabilityMeasure (tilted ρ (∫ θ, |θ.1| ∂ρ)) := by
  constructor
  unfold tilted
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun θ : ℝ × Z => |θ.1| / ∫ θ, |θ.1| ∂ρ) ρ := hρ.abs.div_const _
  rw [show (fun θ : ℝ × Z => ((|θ.1| / ∫ θ, |θ.1| ∂ρ).toNNReal : ℝ≥0∞)) =
      fun θ => ENNReal.ofReal (|θ.1| / ∫ θ, |θ.1| ∂ρ) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => by positivity),
    integral_div, div_self hB'.ne', ENNReal.ofReal_one]

/-- The key identity `B' ∫ sign(a) φ_z(x) ρ̃(da dz) = F_ρ(x)`. -/
theorem realization_eq_mul_integral_tilted {ρ : Measure (ℝ × Z)}
    (hB' : 0 < ∫ θ, |θ.1| ∂ρ) (x : X) :
    (∫ θ, |θ.1| ∂ρ) * ∫ θ, ampSign θ.1 * Φ θ.2 x ∂(tilted ρ (∫ θ, |θ.1| ∂ρ)) =
      realization Φ ρ x := by
  set B' := ∫ θ, |θ.1| ∂ρ
  rw [integral_tilted _ hB', ← integral_const_mul]
  unfold realization
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [show B' * (|θ.1| / B' * (ampSign θ.1 * Φ θ.2 x)) = (|θ.1| * ampSign θ.1) * Φ θ.2 x by
    field_simp, abs_mul_ampSign]

/-! #### The auxiliary probability measure `(Q + ∑_k δ_{(x_k, 0)})/(N+1)` -/

theorem integral_auxMeasure (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {N : ℕ}
    (x : Fin N → X) {g : X × ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ p, |g p| ≤ C) :
    ∫ p, g p ∂auxMeasure Q x = ((N : ℝ) + 1)⁻¹ * (∫ p, g p ∂Q + ∑ k, g (x k, 0)) := by
  unfold auxMeasure
  rw [integral_smul_measure, integral_add_measure (integrable_of_measurable_of_abs_le hg hgC)
    (integrable_finsetSum_measure.mpr fun k _ =>
      integrable_dirac' hg.stronglyMeasurable enorm_lt_top),
    integral_finsetSum_measure fun k _ => integrable_dirac' hg.stronglyMeasurable enorm_lt_top]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add_one]
  simp only [integral_dirac' _ _ hg.stronglyMeasurable, smul_eq_mul]

/-- From a bound on the `auxMeasure`-mean of a nonnegative function, bounds on its `Q`-mean and
on its values at the sample points. -/
theorem le_of_integral_auxMeasure_le (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {N : ℕ}
    (x : Fin N → X) {g : X × ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ p, |g p| ≤ C)
    (hg0 : ∀ p, 0 ≤ g p) {c : ℝ} (h : ∫ p, g p ∂auxMeasure Q x ≤ c) :
    ∫ p, g p ∂Q ≤ ((N : ℝ) + 1) * c ∧ ∀ k, g (x k, 0) ≤ ((N : ℝ) + 1) * c := by
  rw [integral_auxMeasure Q x hg hgC] at h
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h' : ∫ p, g p ∂Q + ∑ k, g (x k, 0) ≤ ((N : ℝ) + 1) * c := by
    rwa [inv_mul_le_iff₀ hN] at h
  have hQ0 : 0 ≤ ∫ p, g p ∂Q := integral_nonneg hg0
  have hsum0 : ∀ k, 0 ≤ g (x k, 0) := fun k => hg0 _
  refine ⟨?_, fun k => ?_⟩
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hsum0 k]
  · have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hsum0 j) (Finset.mem_univ k)
    linarith

/-! #### The Monte Carlo (Maurey) step -/

/-- The value at `y` of the network with particles `(B' sign(a_j), z_j)`. -/
theorem realization_particleMeasure_ampSign {M : ℕ} (B' : ℝ) (ω : Fin M → ℝ × Z) (y : X) :
    realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) y =
      (B' / M) * ∑ j, ampSign (ω j).1 * Φ (ω j).2 y := by
  rw [realization_particleMeasure, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem abs_realization_particleMeasure_ampSign_le {M : ℕ} {B' : ℝ} (hB' : 0 ≤ B')
    (ω : Fin M → ℝ × Z) (y : X) :
    |realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) y| ≤ B' := by
  rw [realization_particleMeasure_ampSign, abs_mul, abs_of_nonneg (by positivity)]
  calc (B' / M) * |∑ j, ampSign (ω j).1 * Φ (ω j).2 y|
      ≤ (B' / M) * ∑ _j : Fin M, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
        rw [abs_mul, abs_ampSign, one_mul]
        exact Φ.abs_apply_le_one _ _
    _ ≤ B' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rcases Nat.eq_zero_or_pos M with hM | hM
        · subst hM; simp [hB']
        · rw [div_mul_cancel₀ _ (by positivity)]

/-- **Monte Carlo approximation** of `F_ρ`, `ρ ∈ 𝒫_B` with `B' = ∫ |a| dρ > 0`, by a network
with `M` particles of amplitude `±B'`: sampling the hidden parameters from `ρ̃ = (|a|/B') ρ`,
the expected squared error under `auxMeasure Q x` is at most `B'²/M`
(`integral_integral_norm_sq_sampleMean_le`), so some sample has error at most `ε` in `L¹(Q)` and
at every sample point. -/
theorem exists_particleMeasure_close (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {B : ℝ}
    {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) (hpos : 0 < ∫ θ, |θ.1| ∂ρ) {N : ℕ} (x : Fin N → X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : M ≠ 0) (ω : Fin M → ℝ × Z),
      (∫ p, |realization Φ ρ p.1 - realization Φ
        (particleMeasure fun j => ((∫ θ, |θ.1| ∂ρ) * ampSign (ω j).1, (ω j).2)) p.1| ∂Q ≤ ε) ∧
      ∀ k, |realization Φ ρ (x k) - realization Φ
        (particleMeasure fun j => ((∫ θ, |θ.1| ∂ρ) * ampSign (ω j).1, (ω j).2)) (x k)| ≤ ε := by
  haveI := hρ.1
  set B' := ∫ θ, |θ.1| ∂ρ with hB'
  set ρt := tilted ρ B' with hρt
  haveI : IsProbabilityMeasure ρt := isProbabilityMeasure_tilted hρ.2.1 hpos
  /-- Step 1: the number of particles `M` with `B'²/M ≤ ε₃ := ε²/(N+1)`. -/
  set ε₃ : ℝ := ε ^ 2 / ((N : ℝ) + 1) with hε₃
  have hε₃pos : 0 < ε₃ := by positivity
  set M : ℕ := ⌈B' ^ 2 / ε₃⌉₊ + 1 with hM
  have hMne : M ≠ 0 := Nat.succ_ne_zero _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hMne
  have hMbound : B' ^ 2 / M ≤ ε₃ := by
    rw [div_le_iff₀ hMpos]
    calc B' ^ 2 = ε₃ * (B' ^ 2 / ε₃) := by field_simp
      _ ≤ ε₃ * M := by
          refine mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans ?_) hε₃pos.le
          rw [hM]; push_cast; linarith
  /-- Step 2: the sampled atoms `Ψ(p, θ) = sign(a) φ_z(x)` and the key identity
  `B' ∫ Ψ(p, ·) dρ̃ = F_ρ(x)`. -/
  set Ψ : X × ℝ → ℝ × Z → ℝ := fun p θ => ampSign θ.1 * Φ θ.2 p.1 with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) :=
    (measurable_ampSign.comp (measurable_fst.comp measurable_snd)).mul
      (Φ.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)))
  have hΨb : ∀ p θ, |Ψ p θ| ≤ 1 := fun p θ => by
    simp only [hΨ]
    rw [abs_mul, abs_ampSign, one_mul]
    exact Φ.abs_apply_le_one _ _
  have hkey : ∀ p : X × ℝ, B' * ∫ θ, Ψ p θ ∂ρt = realization Φ ρ p.1 := fun p =>
    realization_eq_mul_integral_tilted Φ hpos p.1
  have hΨL2 : MemLp (Function.uncurry Ψ) 2 ((auxMeasure Q x).prod ρt) :=
    MemLp.of_bound hΨm.aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hΨb q.1 q.2)
  have hΨs : ∀ p, MemLp (Ψ p) 2 ρt := fun p =>
    MemLp.of_bound ((measurable_ampSign.comp measurable_fst).mul
      ((Φ.measurable_swap p.1).comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hΨb p θ)
  /-- Step 3: the Monte Carlo bound of OperatorRidgelet. -/
  have hMaurey := integral_integral_norm_sq_sampleMean_le ρt (auxMeasure Q x) hΨL2 hΨs B'
    (Nat.pos_of_ne_zero hMne)
  have hRHS : ∫ θ, (∫ p, ‖Ψ p θ‖ ^ 2 ∂auxMeasure Q x) ∂ρt ≤ 1 := by
    have hin : ∀ θ, ∫ p, ‖Ψ p θ‖ ^ 2 ∂auxMeasure Q x ≤ 1 := fun θ => by
      have h := norm_integral_le_of_norm_le_const (μ := auxMeasure Q x)
        (f := fun p => ‖Ψ p θ‖ ^ 2) (C := 1) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs,
            ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hΨb p θ))
      rw [probReal_univ, mul_one] at h
      exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h)
    have h := norm_integral_le_of_norm_le_const (μ := ρt)
      (f := fun θ => ∫ p, ‖Ψ p θ‖ ^ 2 ∂auxMeasure Q x) (C := 1) (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun p => by positivity)]
        exact hin θ)
    rw [probReal_univ, mul_one] at h
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h)
  /-- Step 4: the sampled network `F_θ` and the Monte Carlo error `E(ω)`. -/
  set Fθ : (Fin M → ℝ × Z) → X → ℝ :=
    fun ω y => (B' / M) * ∑ j, ampSign (ω j).1 * Φ (ω j).2 y with hFθ
  have hFθ_eq : ∀ ω y, realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) y
      = Fθ ω y := fun ω y => realization_particleMeasure_ampSign Φ B' ω y
  have hFθb : ∀ ω y, |Fθ ω y| ≤ B' := fun ω y =>
    hFθ_eq ω y ▸ abs_realization_particleMeasure_ampSign_le Φ hpos.le ω y
  have hFρb : ∀ y, |realization Φ ρ y| ≤ B' := fun y => abs_realization_le Φ ρ hρ.2.1 y
  set g : (Fin M → ℝ × Z) × (X × ℝ) → ℝ :=
    fun q => |Fθ q.1 q.2.1 - realization Φ ρ q.2.1| ^ 2 with hg
  have hgm : Measurable g := by
    refine ((Measurable.sub ?_ ((measurable_realization Φ ρ).comp
      (measurable_fst.comp measurable_snd))).abs).pow_const 2
    refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_) _
    · exact measurable_ampSign.comp (measurable_fst.comp ((measurable_pi_apply j).comp
        measurable_fst))
    · exact Φ.measurable.comp ((measurable_snd.comp ((measurable_pi_apply j).comp
        measurable_fst)).prodMk (measurable_fst.comp measurable_snd))
  have hgb : ∀ q, |g q| ≤ (2 * B') ^ 2 := fun q => by
    simp only [hg]
    rw [abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [hFθb q.1 q.2.1, hFρb q.2.1]
  have hg0 : ∀ q, 0 ≤ g q := fun q => by positivity
  set E : (Fin M → ℝ × Z) → ℝ := fun ω => ∫ p, g (ω, p) ∂auxMeasure Q x with hE
  have hE_eq : ∀ ω, (∫ p, ‖(B' / M : ℝ) • ∑ j, Ψ p (ω j) - B' • ∫ θ, Ψ p θ ∂ρt‖ ^ 2
      ∂auxMeasure Q x) = E ω := by
    intro ω
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [smul_eq_mul]
    rw [hkey p]
    simp only [Real.norm_eq_abs, hg, hFθ, hΨ]
  have hEint : ∫ ω, E ω ∂(Measure.pi fun _ : Fin M => ρt) ≤ B' ^ 2 / M := by
    calc ∫ ω, E ω ∂(Measure.pi fun _ : Fin M => ρt)
        = ∫ ω, (∫ p, ‖(B' / M : ℝ) • ∑ j, Ψ p (ω j) - B' • ∫ θ, Ψ p θ ∂ρt‖ ^ 2
            ∂auxMeasure Q x) ∂(Measure.pi fun _ : Fin M => ρt) := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          exact (hE_eq ω).symm
      _ ≤ B' ^ 2 / M * ∫ θ, (∫ p, ‖Ψ p θ‖ ^ 2 ∂auxMeasure Q x) ∂ρt := hMaurey
      _ ≤ B' ^ 2 / M * 1 := mul_le_mul_of_nonneg_left hRHS (by positivity)
      _ = B' ^ 2 / M := mul_one _
  have hEm : Measurable E := hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hEb : ∀ ω, |E ω| ≤ (2 * B') ^ 2 := fun ω => by
    have h := norm_integral_le_of_norm_le_const (μ := auxMeasure Q x) (f := fun p => g (ω, p))
      (C := (2 * B') ^ 2) (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgb _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  /-- Step 5: a sample with error at most the mean. -/
  obtain ⟨ω, hω⟩ := exists_le_integral
    (integrable_of_measurable_of_abs_le (μ := Measure.pi fun _ : Fin M => ρt) hEm hEb)
  have hEω : E ω ≤ ε₃ := hω.trans (hEint.trans hMbound)
  have hgωm : Measurable fun p : X × ℝ => g (ω, p) :=
    hgm.comp ((measurable_const : Measurable fun _ : X × ℝ => ω).prodMk measurable_id)
  obtain ⟨h1, h2⟩ := le_of_integral_auxMeasure_le Q x (g := fun p => g (ω, p)) hgωm
    (fun p => hgb _) (fun p => hg0 _) hEω
  have hε₃' : ((N : ℝ) + 1) * ε₃ = ε ^ 2 := by rw [hε₃]; field_simp
  rw [hε₃'] at h1 h2
  refine ⟨M, hMne, ω, ?_, fun k => ?_⟩
  · /-- `L¹(Q)`-error by Jensen: `(∫ |F_ρ − F_θ| dQ)² ≤ ∫ |F_ρ − F_θ|² dQ ≤ ε²`. -/
    simp_rw [hFθ_eq]
    have hFθm : Measurable fun p : X × ℝ => Fθ ω p.1 := by
      simp only [hFθ]
      exact (Finset.measurable_sum _ fun j _ =>
        ((Φ.measurable_curry (ω j).2).comp measurable_fst).const_mul _).const_mul _
    have hmeas : Measurable fun p : X × ℝ => |realization Φ ρ p.1 - Fθ ω p.1| :=
      (((measurable_realization Φ ρ).comp measurable_fst).sub hFθm).abs
    have hJ := norm_integral_sq_le_integral_norm_sq Q
      (f := fun p : X × ℝ => |realization Φ ρ p.1 - Fθ ω p.1|)
      (MemLp.of_bound hmeas.aestronglyMeasurable (2 * B') (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (realization Φ ρ p.1) (Fθ ω p.1), hFθb ω p.1, hFρb p.1]))
    have hJ' : (∫ p, |realization Φ ρ p.1 - Fθ ω p.1| ∂Q) ^ 2 ≤ ε ^ 2 := by
      have h0 : 0 ≤ ∫ p, |realization Φ ρ p.1 - Fθ ω p.1| ∂Q :=
        integral_nonneg fun p => abs_nonneg _
      have hJ2 : (∫ p, |realization Φ ρ p.1 - Fθ ω p.1| ∂Q) ^ 2 ≤
          ∫ p, |realization Φ ρ p.1 - Fθ ω p.1| ^ 2 ∂Q := by
        simp only [Real.norm_eq_abs, abs_abs] at hJ
        rwa [abs_of_nonneg h0] at hJ
      have hJ3 : ∫ p, |realization Φ ρ p.1 - Fθ ω p.1| ^ 2 ∂Q = ∫ p, g (ω, p) ∂Q :=
        integral_congr_ae (ae_of_all _ fun p => by simp only [hg, abs_sub_comm])
      rw [hJ3] at hJ2
      exact hJ2.trans h1
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hJ' hε.le)
  · rw [hFθ_eq]
    have := h2 k
    simp only [hg] at this
    rw [abs_sub_comm] at this
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (by simpa using this) hε.le)

/-! #### Moving the atoms to a countable dense set -/

/-- Bounded measurable functions of the input are `Q`-integrable. -/
theorem integrable_abs_realization_sub (Q : Measure (X × ℝ)) [IsFiniteMeasure Q]
    (ρ₁ ρ₂ : Measure (ℝ × Z)) [SFinite ρ₁] [SFinite ρ₂] {C₁ C₂ : ℝ}
    (h₁ : ∀ y, |realization Φ ρ₁ y| ≤ C₁) (h₂ : ∀ y, |realization Φ ρ₂ y| ≤ C₂) :
    Integrable (fun p : X × ℝ => |realization Φ ρ₁ p.1 - realization Φ ρ₂ p.1|) Q :=
  integrable_of_measurable_of_abs_le
    ((((measurable_realization Φ ρ₁).comp measurable_fst).sub
      ((measurable_realization Φ ρ₂).comp measurable_fst)).abs) (C := C₁ + C₂) fun p => by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (h₁ _) (h₂ _))

variable [TopologicalSpace Z] [FirstCountableTopology Z]

/-- The `L¹(Q)`-distance `z' ↦ ∫ |φ_{z}(x) − φ_{z'}(x)| Q(dx dy)` is continuous in `z'` when the
feature is continuous in the hidden parameter (dominated convergence). -/
theorem continuous_integral_abs_feature_sub (hcont : ∀ x, Continuous fun z => Φ z x)
    (Q : Measure (X × ℝ)) [IsFiniteMeasure Q] (z₁ : Z) :
    Continuous fun z' => ∫ p, |Φ z₁ p.1 - Φ z' p.1| ∂Q :=
  continuous_of_dominated (bound := fun _ => 2)
    (fun z' => (((Φ.measurable_curry z₁).comp measurable_fst).sub
      ((Φ.measurable_curry z').comp measurable_fst)).abs.aestronglyMeasurable)
    (fun z' => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (Φ z₁ p.1) (Φ z' p.1), Φ.abs_apply_le_one z₁ p.1,
        Φ.abs_apply_le_one z' p.1])
    (integrable_const 2)
    (ae_of_all _ fun p => (continuous_const.sub (hcont p.1)).abs)

/-- **Atoms to the dense set, amplitude to `ℚ`.**  A network with `M` particles of amplitude
`±B'` is approximated, in `L¹(Q)` and at the sample points, by an element of `𝒫_B⁰`. -/
theorem exists_mem_PB0_of_particleMeasure (hcont : ∀ x, Continuous fun z => Φ z x)
    {Z₀ : Set Z} (hZ₀ : Dense Z₀) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {B B' : ℝ}
    (hB' : 0 < B') (hB'B : B' ≤ B) {M : ℕ} (hM : M ≠ 0) (a : Fin M → ℝ) (z : Fin M → Z)
    {N : ℕ} (x : Fin N → X) {η : ℝ} (hη : 0 < η) :
    ∃ ρ' ∈ PB0 B Z₀,
      (∫ p, |realization Φ (particleMeasure fun j => (B' * ampSign (a j), z j)) p.1 -
        realization Φ ρ' p.1| ∂Q ≤ η * (1 + B')) ∧
      ∀ k, |realization Φ (particleMeasure fun j => (B' * ampSign (a j), z j)) (x k) -
        realization Φ ρ' (x k)| ≤ η * (1 + B') := by
  classical
  /-- A rational amplitude `q ∈ (B' − η, B')`. -/
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (B' - η) < B' from
    max_lt hB' (by linarith))
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hqη : |B' - q| ≤ η := by
    rw [abs_le]
    constructor <;> linarith [le_max_right 0 (B' - η)]
  /-- Atoms `z'_j ∈ Z₀` close to `z_j` in `L¹(Q)` and at the sample points. -/
  have hU : ∀ j, ∃ z' ∈ Z₀, (∫ p, |Φ (z j) p.1 - Φ z' p.1| ∂Q < η) ∧
      ∀ k, |Φ (z j) (x k) - Φ z' (x k)| < η := by
    intro j
    have hopen : IsOpen ({z' | ∫ p, |Φ (z j) p.1 - Φ z' p.1| ∂Q < η} ∩
        ⋂ k, {z' | |Φ (z j) (x k) - Φ z' (x k)| < η}) :=
      (isOpen_lt (continuous_integral_abs_feature_sub Φ hcont Q (z j)) continuous_const).inter
        (isOpen_iInter_of_finite fun k =>
          isOpen_lt ((continuous_const.sub (hcont (x k))).abs) continuous_const)
    have hmem : z j ∈ {z' | ∫ p, |Φ (z j) p.1 - Φ z' p.1| ∂Q < η} ∩
        ⋂ k, {z' | |Φ (z j) (x k) - Φ z' (x k)| < η} :=
      ⟨by simp [hη], Set.mem_iInter.mpr fun k => by simp [hη]⟩
    obtain ⟨z', hz'₀, hz'⟩ := hZ₀.exists_mem_open hopen ⟨z j, hmem⟩
    exact ⟨z', hz'₀, hz'.1, fun k => Set.mem_iInter.mp hz'.2 k⟩
  choose z' hz'₀ hz'Q hz'x using hU
  have hsb : ∀ j, (if decide (0 ≤ a j) then (1 : ℝ) else -1) = ampSign (a j) := fun j => by
    simp [ampSign]
  set ρ' : Measure (ℝ × Z) :=
    particleMeasure fun j => ((q : ℝ) * (if decide (0 ≤ a j) then 1 else -1), z' j) with hρ'
  have hmem' : ρ' ∈ PB0 B Z₀ :=
    ⟨⟨⟨M, q, fun j => decide (0 ≤ a j), fun j => ⟨z' j, hz'₀ j⟩⟩, rfl⟩,
      particleMeasure_mem_PB hM _ fun j => by
        rw [hsb j, abs_mul, abs_ampSign, mul_one, abs_of_pos hq0]
        exact hq2.le.trans hB'B⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  haveI : IsProbabilityMeasure ρ' := hmem'.2.1
  have hFb : ∀ y, |realization Φ (particleMeasure fun j => (B' * ampSign (a j), z j)) y| ≤ B' :=
    fun y => abs_realization_particleMeasure_ampSign_le Φ hB'.le (fun j => (a j, z j)) y
  /-- The pointwise bound
  `|F_{ρ''}(y) − F_{ρ'}(y)| ≤ (1/M) ∑_j (η + B' |φ_{z_j}(y) − φ_{z'_j}(y)|)`. -/
  set D : X → ℝ := fun y => (1 / M) * ∑ j, (η + B' * |Φ (z j) y - Φ (z' j) y|) with hD
  have hDle : ∀ y, |realization Φ (particleMeasure fun j => (B' * ampSign (a j), z j)) y -
      realization Φ ρ' y| ≤ D y := by
    intro y
    simp only [hρ', realization_particleMeasure, hsb, hD]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    have hid : B' * ampSign (a j) * Φ (z j) y - q * ampSign (a j) * Φ (z' j) y =
        ampSign (a j) * ((B' - q) * Φ (z j) y + q * (Φ (z j) y - Φ (z' j) y)) := by ring
    rw [hid, abs_mul, abs_ampSign, one_mul]
    calc |(B' - q) * Φ (z j) y + q * (Φ (z j) y - Φ (z' j) y)|
        ≤ |(B' - q) * Φ (z j) y| + |q * (Φ (z j) y - Φ (z' j) y)| := abs_add_le _ _
      _ = |B' - q| * |Φ (z j) y| + q * |Φ (z j) y - Φ (z' j) y| := by
          rw [abs_mul, abs_mul, abs_of_pos hq0]
      _ ≤ η * 1 + B' * |Φ (z j) y - Φ (z' j) y| :=
          add_le_add (mul_le_mul hqη (Φ.abs_apply_le_one _ _) (abs_nonneg _) hη.le)
            (mul_le_mul_of_nonneg_right hq2.le (abs_nonneg _))
      _ = η + B' * |Φ (z j) y - Φ (z' j) y| := by ring
  have hsum : (1 / M : ℝ) * ∑ _j : Fin M, (η + B' * η) = η * (1 + B') := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hintabs : ∀ j, Integrable (fun p : X × ℝ => |Φ (z j) p.1 - Φ (z' j) p.1|) Q := fun j =>
    integrable_of_measurable_of_abs_le ((((Φ.measurable_curry (z j)).comp measurable_fst).sub
      ((Φ.measurable_curry (z' j)).comp measurable_fst)).abs) (C := 2) fun p => by
      rw [abs_abs]
      linarith [abs_sub (Φ (z j) p.1) (Φ (z' j) p.1), Φ.abs_apply_le_one (z j) p.1,
        Φ.abs_apply_le_one (z' j) p.1]
  refine ⟨ρ', hmem', ?_, fun k => ?_⟩
  · have hint_D : ∫ p, D p.1 ∂Q =
        (1 / M : ℝ) * ∑ j, (η + B' * ∫ p, |Φ (z j) p.1 - Φ (z' j) p.1| ∂Q) := by
      simp only [hD]
      rw [integral_const_mul, integral_finsetSum
        (f := fun j (p : X × ℝ) => η + B' * |Φ (z j) p.1 - Φ (z' j) p.1|) _ fun j _ =>
        (integrable_const η).add ((hintabs j).const_mul B')]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_add (integrable_const _) ((hintabs j).const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    calc ∫ p, |realization Φ (particleMeasure fun j => (B' * ampSign (a j), z j)) p.1 -
          realization Φ ρ' p.1| ∂Q
        ≤ ∫ p, D p.1 ∂Q := by
          refine integral_mono (integrable_abs_realization_sub Φ Q _ _ hFb
            (abs_realization_le_of_mem_PB Φ hmem'.2)) ?_ fun p => hDle p.1
          simp only [hD]
          exact (integrable_finsetSum
            (f := fun j (p : X × ℝ) => η + B' * |Φ (z j) p.1 - Φ (z' j) p.1|) _ fun j _ =>
            (integrable_const η).add ((hintabs j).const_mul B')).const_mul _
      _ = (1 / M : ℝ) * ∑ j, (η + B' * ∫ p, |Φ (z j) p.1 - Φ (z' j) p.1| ∂Q) := hint_D
      _ ≤ (1 / M : ℝ) * ∑ _j : Fin M, (η + B' * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz'Q j).le hB'.le)) (by positivity)
      _ = η * (1 + B') := hsum
  · calc |realization Φ (particleMeasure fun j => (B' * ampSign (a j), z j)) (x k) -
          realization Φ ρ' (x k)|
        ≤ D (x k) := hDle _
      _ ≤ (1 / M : ℝ) * ∑ _j : Fin M, (η + B' * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz'x j k).le hB'.le)) (by positivity)
      _ = η * (1 + B') := hsum

/-- **Density of `𝒫_B⁰` in `𝒫_B`.**  For a separable `Z`, a feature continuous in `z`, and
`Z₀` countable dense: every `ρ ∈ 𝒫_B` is approximated by some `ρ' ∈ 𝒫_B⁰` within `ε` in
`L¹(Q)` and at finitely many sample points. -/
@[blueprint "lem:PB0-dense"
  (statement := /-- Let $Z$ be first countable, $Z_0\subseteq Z$ dense, $\varphi$ continuous in
    $z$, $Q\in\calP(\calX\times\R)$, $B\ge0$ and $x_1,\dots,x_N\in\calX$. For every
    $\rho\in\calP_B$ and $\varepsilon>0$ there is $\rho'\in\calP_B^0$ with
    $\int|F_\rho-F_{\rho'}|\dd Q\le\varepsilon$ and
    $|F_\rho(x_k)-F_{\rho'}(x_k)|\le\varepsilon$ for all $k$. The proof samples $M$ particles
    from $\rho$ reweighted by $|a|$ (Monte Carlo, expected squared error $\le B^2/M$), then moves
    the atoms into $Z_0$ and the amplitude into $\Q$. -/)]
theorem exists_mem_PB0_close [Nonempty Z] (hcont : ∀ x, Continuous fun z => Φ z x)
    {Z₀ : Set Z} (hZ₀ : Dense Z₀) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {B : ℝ}
    (hB : 0 ≤ B) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) {N : ℕ} (x : Fin N → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ' ∈ PB0 B Z₀, (∫ p, |realization Φ ρ p.1 - realization Φ ρ' p.1| ∂Q ≤ ε) ∧
      ∀ k, |realization Φ ρ (x k) - realization Φ ρ' (x k)| ≤ ε := by
  haveI := hρ.1
  set B' := ∫ θ, |θ.1| ∂ρ with hB'
  have hB'0 : 0 ≤ B' := integral_nonneg fun θ => abs_nonneg _
  rcases hB'0.eq_or_lt with h0 | hpos
  · /-- `B' = 0`: `F_ρ = 0`, approximated by `δ_{(0, z₀)}`. -/
    obtain ⟨z₀, hz₀⟩ := hZ₀.nonempty
    have hF0 : ∀ y, realization Φ ρ y = 0 :=
      realization_eq_zero_of_integral_abs_fst_eq_zero Φ hρ.2.1 h0.symm
    refine ⟨_, ⟨⟨⟨1, (0 : ℚ), fun _ => true, fun _ => ⟨z₀, hz₀⟩⟩, rfl⟩,
      particleMeasure_mem_PB one_ne_zero _ fun j => by simp [hB]⟩, ?_, fun k => ?_⟩
    · simp [hF0, realization_particleMeasure, hε.le]
    · simp [hF0, realization_particleMeasure, hε.le]
  · /-- `B' > 0`: Monte Carlo approximation, then atoms to `Z₀` and amplitude to `ℚ`. -/
    obtain ⟨M, hM, ω, h1, h2⟩ := exists_particleMeasure_close Φ Q hρ hpos x (half_pos hε)
    set η := ε / (2 * (1 + B')) with hη
    have hηpos : 0 < η := by positivity
    have hη' : η * (1 + B') = ε / 2 := by rw [hη]; field_simp
    obtain ⟨ρ', hρ', h3, h4⟩ := exists_mem_PB0_of_particleMeasure Φ hcont hZ₀ Q hpos hρ.2.2 hM
      (fun j => (ω j).1) (fun j => (ω j).2) x hηpos
    rw [hη'] at h3 h4
    haveI : IsProbabilityMeasure ρ' := hρ'.2.1
    refine ⟨ρ', hρ', ?_, fun k => ?_⟩
    · calc ∫ p, |realization Φ ρ p.1 - realization Φ ρ' p.1| ∂Q
          ≤ ∫ p, (|realization Φ ρ p.1 -
              realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) p.1| +
            |realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) p.1 -
              realization Φ ρ' p.1|) ∂Q := by
            refine integral_mono (integrable_abs_realization_sub Φ Q _ _
              (abs_realization_le Φ ρ hρ.2.1) (abs_realization_le_of_mem_PB Φ hρ'.2))
              ((integrable_abs_realization_sub Φ Q _ _ (abs_realization_le Φ ρ hρ.2.1)
                (abs_realization_particleMeasure_ampSign_le Φ hpos.le ω)).add
              (integrable_abs_realization_sub Φ Q _ _
                (abs_realization_particleMeasure_ampSign_le Φ hpos.le ω)
                (abs_realization_le_of_mem_PB Φ hρ'.2))) fun p => abs_sub_le _ _ _
        _ = ∫ p, |realization Φ ρ p.1 -
              realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) p.1| ∂Q +
            ∫ p, |realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) p.1 -
              realization Φ ρ' p.1| ∂Q :=
            integral_add (integrable_abs_realization_sub Φ Q _ _ (abs_realization_le Φ ρ hρ.2.1)
                (abs_realization_particleMeasure_ampSign_le Φ hpos.le ω))
              (integrable_abs_realization_sub Φ Q _ _
                (abs_realization_particleMeasure_ampSign_le Φ hpos.le ω)
                (abs_realization_le_of_mem_PB Φ hρ'.2))
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 h3
        _ = ε := by ring
    · calc |realization Φ ρ (x k) - realization Φ ρ' (x k)|
          ≤ |realization Φ ρ (x k) -
              realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) (x k)| +
            |realization Φ (particleMeasure fun j => (B' * ampSign (ω j).1, (ω j).2)) (x k) -
              realization Φ ρ' (x k)| := abs_sub_le _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (h2 k) (h4 k)
        _ = ε := by ring

/-! #### Suprema over `𝒫_B` as suprema over a dense sequence -/

theorem exists_mem_PB0_discrepancy_le [Nonempty Z] (hcont : ∀ x, Continuous fun z => Φ z x)
    {Z₀ : Set Z} (hZ₀ : Dense Z₀) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {B : ℝ}
    (hB : 0 ≤ B) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) {N : ℕ} (x : Fin N → X) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ' ∈ PB0 B Z₀, discrepancy Φ Q x ρ ρ' ≤ ε := by
  obtain ⟨ρ', h, h1, h2⟩ := exists_mem_PB0_close Φ hcont hZ₀ Q hB hρ x
    (ε := ε / ((N : ℝ) + 1)) (by positivity)
  refine ⟨ρ', h, ?_⟩
  unfold discrepancy
  calc _ ≤ ε / ((N : ℝ) + 1) + ∑ _k : Fin N, ε / ((N : ℝ) + 1) :=
        add_le_add h1 (Finset.sum_le_sum fun k _ => h2 k)
    _ = ((N : ℝ) + 1) * (ε / ((N : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity)]

omit [TopologicalSpace Z] [FirstCountableTopology Z] in
/-- A functional on `𝒫_B` that is Lipschitz for the discrepancy has the same supremum over `𝒫_B`
and over a sequence that is dense for the discrepancy. -/
theorem iSup_PB_eq_iSup_of_discrepancy {B : ℝ} [Nonempty (PB (Z := Z) B)]
    (Q : Measure (X × ℝ)) {N : ℕ} (x : Fin N → X) {D : ℕ → Measure (ℝ × Z)}
    (hD : ∀ n, D n ∈ PB B)
    (hdense : ∀ ρ ∈ PB B, ∀ ε > 0, ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε)
    (T : Measure (ℝ × Z) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ ρ ∈ PB B, ∀ ρ' ∈ PB B, T ρ ≤ T ρ' + K * discrepancy Φ Q x ρ ρ')
    (hbdd : BddAbove (Set.range fun ρ : PB (Z := Z) B => T ρ)) :
    (⨆ ρ : PB (Z := Z) B, T ρ) = ⨆ n, T (D n) := by
  have hbdd' : BddAbove (Set.range fun n => T (D n)) := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨⟨D n, hD n⟩, rfl⟩⟩
  refine le_antisymm (ciSup_le fun ρ => le_of_forall_pos_le_add fun ε hε => ?_)
    (ciSup_le fun n => le_ciSup hbdd ⟨D n, hD n⟩)
  obtain ⟨n, hn⟩ := hdense ρ ρ.2 (ε / (K + 1)) (by positivity)
  calc T ρ ≤ T (D n) + K * discrepancy Φ Q x ρ (D n) := hT ρ ρ.2 (D n) (hD n)
    _ ≤ T (D n) + K * (ε / (K + 1)) := by gcongr
    _ ≤ (⨆ n, T (D n)) + ε := by
        refine add_le_add (le_ciSup hbdd' n) ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)]
        nlinarith

end Countable

/-! ### The deviation functionals on `𝒫_B`: bounds, Lipschitz property, countable suprema -/

section DevFun

variable (Φ : Feature X Z)

/-- The clipped loss is `Q`-integrable for `ρ ∈ 𝒫_B`. -/
theorem integrable_lossClass {B Ymax : ℝ} (hY : 0 ≤ Ymax) (Q : Measure (X × ℝ))
    [IsFiniteMeasure Q] {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) :
    Integrable (lossClass Φ Ymax ρ) Q := by
  haveI := hρ.1
  exact integrable_of_measurable_of_abs_le (measurable_lossClass Φ Ymax ρ)
    (abs_lossClass_le Φ hY hρ)

theorem integral_lossClass_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) (Q : Measure (X × ℝ))
    [IsProbabilityMeasure Q] {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) :
    0 ≤ ∫ p, lossClass Φ Ymax ρ p ∂Q ∧ ∫ p, lossClass Φ Ymax ρ p ∂Q ≤ (B + Ymax) ^ 2 / 2 := by
  refine ⟨integral_nonneg fun p => lossClass_nonneg Φ Ymax ρ p, ?_⟩
  calc ∫ p, lossClass Φ Ymax ρ p ∂Q ≤ ∫ _p, (B + Ymax) ^ 2 / 2 ∂Q :=
        integral_mono (integrable_lossClass Φ hY Q hρ) (integrable_const _) fun p =>
          lossClass_le Φ hY hρ p
    _ = (B + Ymax) ^ 2 / 2 := by rw [integral_const, probReal_univ, one_smul]

theorem mean_lossClass_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) {N : ℕ} (ω : Fin N → X × ℝ)
    {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) :
    0 ≤ (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) ∧
      (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) ≤ (B + Ymax) ^ 2 / 2 := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => lossClass_nonneg Φ Ymax ρ _),
    ?_⟩
  calc (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)
      ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (B + Ymax) ^ 2 / 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => lossClass_le Φ hY hρ _)
          (by positivity)
    _ ≤ (B + Ymax) ^ 2 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (by
          rcases Nat.eq_zero_or_pos N with hN | hN
          · subst hN; simp
          · rw [inv_mul_cancel₀ (by positivity)])

/-- The one-sided deviation functional `T_ω(ρ) = Q ℓ̃_ρ − (1/N) ∑_k ℓ̃_ρ(ω_k)` is bounded by
`(B + Ymax)²/2`. -/
theorem abs_devFun_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]
    {N : ℕ} (ω : Fin N → X × ℝ) {ρ : Measure (ℝ × Z)} (hρ : ρ ∈ PB B) :
    |∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)| ≤
      (B + Ymax) ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := integral_lossClass_le Φ hY Q hρ
  obtain ⟨h3, h4⟩ := mean_lossClass_le Φ hY ω hρ
  rw [abs_le]
  constructor <;> linarith

/-- The deviation functional is `(B + Ymax)`-Lipschitz for the discrepancy. -/
theorem abs_devFun_sub_le {B Ymax : ℝ} (hY : 0 ≤ Ymax) (Q : Measure (X × ℝ))
    [IsProbabilityMeasure Q] {N : ℕ} (ω : Fin N → X × ℝ) {ρ ρ' : Measure (ℝ × Z)}
    (hρ : ρ ∈ PB B) (hρ' : ρ' ∈ PB B) :
    |(∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)) -
        (∫ p, lossClass Φ Ymax ρ' p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ' (ω k))| ≤
      (B + Ymax) * discrepancy Φ Q (fun k => (ω k).1) ρ ρ' := by
  haveI := hρ.1
  haveI := hρ'.1
  have hB : 0 ≤ B := (integral_nonneg fun θ => abs_nonneg _).trans hρ.2.2
  have hBY : 0 ≤ B + Ymax := by linarith
  have hid : (∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)) -
      (∫ p, lossClass Φ Ymax ρ' p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ' (ω k)) =
      (∫ p, lossClass Φ Ymax ρ p ∂Q - ∫ p, lossClass Φ Ymax ρ' p ∂Q) -
        (N : ℝ)⁻¹ * ∑ k, (lossClass Φ Ymax ρ (ω k) - lossClass Φ Ymax ρ' (ω k)) := by
    rw [Finset.sum_sub_distrib, mul_sub]; ring
  rw [hid]
  have hFint := integrable_abs_realization_sub Φ Q ρ ρ' (abs_realization_le_of_mem_PB Φ hρ)
    (abs_realization_le_of_mem_PB Φ hρ')
  have h1 : |∫ p, lossClass Φ Ymax ρ p ∂Q - ∫ p, lossClass Φ Ymax ρ' p ∂Q| ≤
      (B + Ymax) * ∫ p, |realization Φ ρ p.1 - realization Φ ρ' p.1| ∂Q := by
    rw [← integral_sub (integrable_lossClass Φ hY Q hρ) (integrable_lossClass Φ hY Q hρ'),
      ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono
      ((integrable_lossClass Φ hY Q hρ).sub (integrable_lossClass Φ hY Q hρ')).abs
      (hFint.const_mul _) fun p => abs_lossClass_sub_le Φ hY hρ hρ' p)
  have h2 : |(N : ℝ)⁻¹ * ∑ k, (lossClass Φ Ymax ρ (ω k) - lossClass Φ Ymax ρ' (ω k))| ≤
      (B + Ymax) * ∑ k, |realization Φ ρ (ω k).1 - realization Φ ρ' (ω k).1| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    calc (N : ℝ)⁻¹ * |∑ k, (lossClass Φ Ymax ρ (ω k) - lossClass Φ Ymax ρ' (ω k))|
        ≤ (N : ℝ)⁻¹ * ∑ k, (B + Ymax) * |realization Φ ρ (ω k).1 - realization Φ ρ' (ω k).1| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => abs_lossClass_sub_le Φ hY hρ hρ' _)) (by positivity)
      _ ≤ 1 * ∑ k, (B + Ymax) * |realization Φ ρ (ω k).1 - realization Φ ρ' (ω k).1| :=
          mul_le_mul_of_nonneg_right (Nat.cast_inv_le_one N)
            (Finset.sum_nonneg fun k _ => by positivity)
      _ = (B + Ymax) * ∑ k, |realization Φ ρ (ω k).1 - realization Φ ρ' (ω k).1| := by
          rw [one_mul, Finset.mul_sum]
  calc _ ≤ |∫ p, lossClass Φ Ymax ρ p ∂Q - ∫ p, lossClass Φ Ymax ρ' p ∂Q| +
        |(N : ℝ)⁻¹ * ∑ k, (lossClass Φ Ymax ρ (ω k) - lossClass Φ Ymax ρ' (ω k))| :=
        abs_sub _ _
    _ ≤ _ := add_le_add h1 h2
    _ = (B + Ymax) * discrepancy Φ Q (fun k => (ω k).1) ρ ρ' := by
        unfold discrepancy; ring

variable [Nonempty Z] (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q] {B Ymax : ℝ}
  {D : ℕ → Measure (ℝ × Z)}

/-- The clipped deviation `G̃₊` as a countable supremum. -/
theorem cdevPlus_eq_iSup (hB : 0 ≤ B) (hY : 0 ≤ Ymax) (hD : ∀ n, D n ∈ PB B)
    (hdense : ∀ {N : ℕ} (x : Fin N → X), ∀ ρ ∈ PB B, ∀ ε > 0,
      ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε) {N : ℕ} (ω : Fin N → X × ℝ) :
    cdevPlus Φ Q B Ymax ω = ⨆ n, (∫ p, lossClass Φ Ymax (D n) p ∂Q -
      (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax (D n) (ω k)) := by
  haveI := PB.nonempty (Z := Z) hB
  unfold cdevPlus
  refine iSup_PB_eq_iSup_of_discrepancy Φ Q (fun k => (ω k).1) hD (hdense _)
    (fun ρ => ∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k))
    (K := B + Ymax) (by linarith) (fun ρ hρ ρ' hρ' => ?_) ⟨(B + Ymax) ^ 2 / 2, ?_⟩
  · have := abs_le.mp (abs_devFun_sub_le Φ hY Q ω hρ hρ')
    linarith [this.2]
  · rintro _ ⟨ρ, rfl⟩
    exact (le_abs_self _).trans (abs_devFun_le Φ hY Q ω ρ.2)

/-- The clipped deviation `G̃₋` as a countable supremum. -/
theorem cdevMinus_eq_iSup (hB : 0 ≤ B) (hY : 0 ≤ Ymax) (hD : ∀ n, D n ∈ PB B)
    (hdense : ∀ {N : ℕ} (x : Fin N → X), ∀ ρ ∈ PB B, ∀ ε > 0,
      ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε) {N : ℕ} (ω : Fin N → X × ℝ) :
    cdevMinus Φ Q B Ymax ω = ⨆ n, ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax (D n) (ω k) -
      ∫ p, lossClass Φ Ymax (D n) p ∂Q) := by
  haveI := PB.nonempty (Z := Z) hB
  unfold cdevMinus
  refine iSup_PB_eq_iSup_of_discrepancy Φ Q (fun k => (ω k).1) hD (hdense _)
    (fun ρ => (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q)
    (K := B + Ymax) (by linarith) (fun ρ hρ ρ' hρ' => ?_) ⟨(B + Ymax) ^ 2 / 2, ?_⟩
  · have := abs_le.mp (abs_devFun_sub_le Φ hY Q ω hρ hρ')
    linarith [this.1]
  · rintro _ ⟨ρ, rfl⟩
    have := abs_le.mp (abs_devFun_le Φ hY Q ω ρ.2)
    linarith [this.1]

/-- The clipped deviation `G̃` as a countable supremum. -/
theorem cdev_eq_iSup (hB : 0 ≤ B) (hY : 0 ≤ Ymax) (hD : ∀ n, D n ∈ PB B)
    (hdense : ∀ {N : ℕ} (x : Fin N → X), ∀ ρ ∈ PB B, ∀ ε > 0,
      ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε) {N : ℕ} (ω : Fin N → X × ℝ) :
    cdev Φ Q B Ymax ω = ⨆ n, |(N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax (D n) (ω k) -
      ∫ p, lossClass Φ Ymax (D n) p ∂Q| := by
  haveI := PB.nonempty (Z := Z) hB
  unfold cdev
  refine iSup_PB_eq_iSup_of_discrepancy Φ Q (fun k => (ω k).1) hD (hdense _)
    (fun ρ => |(N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q|)
    (K := B + Ymax) (by linarith) (fun ρ hρ ρ' hρ' => ?_) ⟨(B + Ymax) ^ 2 / 2, ?_⟩
  · have h := abs_devFun_sub_le Φ hY Q ω hρ hρ'
    have h' : |((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q) -
        ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ' (ω k) - ∫ p, lossClass Φ Ymax ρ' p ∂Q)| ≤
        (B + Ymax) * discrepancy Φ Q (fun k => (ω k).1) ρ ρ' := by
      rw [show ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q) -
          ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ' (ω k) - ∫ p, lossClass Φ Ymax ρ' p ∂Q) =
          -((∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)) -
            (∫ p, lossClass Φ Ymax ρ' p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ' (ω k)))
          by ring, abs_neg]
      exact h
    have h'' := abs_sub_abs_le_abs_sub
      ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q)
      ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ' (ω k) - ∫ p, lossClass Φ Ymax ρ' p ∂Q)
    linarith
  · rintro _ ⟨ρ, rfl⟩
    exact (abs_sub_comm _ _).trans_le (abs_devFun_le Φ hY Q ω ρ.2)

/-- Measurability of the clipped deviations, through their countable representation. -/
theorem measurable_cdevPlus (hB : 0 ≤ B) (hY : 0 ≤ Ymax) (hD : ∀ n, D n ∈ PB B)
    (hdense : ∀ {N : ℕ} (x : Fin N → X), ∀ ρ ∈ PB B, ∀ ε > 0,
      ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε) (N : ℕ) :
    Measurable (cdevPlus Φ Q B Ymax : (Fin N → X × ℝ) → ℝ) := by
  have h : (cdevPlus Φ Q B Ymax : (Fin N → X × ℝ) → ℝ) = fun ω => ⨆ n,
      (∫ p, lossClass Φ Ymax (D n) p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax (D n) (ω k)) :=
    funext (cdevPlus_eq_iSup Φ Q hB hY hD hdense)
  rw [h]
  refine Measurable.iSup fun n => measurable_const.sub
    (Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _)
  haveI := (hD n).1
  exact (measurable_lossClass Φ Ymax (D n)).comp (measurable_pi_apply k)

theorem measurable_cdevMinus (hB : 0 ≤ B) (hY : 0 ≤ Ymax) (hD : ∀ n, D n ∈ PB B)
    (hdense : ∀ {N : ℕ} (x : Fin N → X), ∀ ρ ∈ PB B, ∀ ε > 0,
      ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε) (N : ℕ) :
    Measurable (cdevMinus Φ Q B Ymax : (Fin N → X × ℝ) → ℝ) := by
  have h : (cdevMinus Φ Q B Ymax : (Fin N → X × ℝ) → ℝ) = fun ω => ⨆ n,
      ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax (D n) (ω k) - ∫ p, lossClass Φ Ymax (D n) p ∂Q) :=
    funext (cdevMinus_eq_iSup Φ Q hB hY hD hdense)
  rw [h]
  refine Measurable.iSup fun n => Measurable.sub
    (Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _) measurable_const
  haveI := (hD n).1
  exact (measurable_lossClass Φ Ymax (D n)).comp (measurable_pi_apply k)

variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]

/-- `ω ↦ \hatRad_N(Φ)(x)` is integrable for the sample law (FoML's `denseRestriction`). -/
theorem integrable_featureRademacher (hcont : ∀ x, Continuous fun z => Φ z x) (N : ℕ) :
    Integrable (fun ω : Fin N → X × ℝ => featureRademacher Φ N fun k => (ω k).1)
      (sampleLaw N Q) := by
  have h : (fun ω : Fin N → X × ℝ => featureRademacher Φ N fun k => (ω k).1) =
      fun ω => empiricalRademacherComplexity N (denseRestriction Φ.φ) (Prod.fst ∘ ω) :=
    funext fun ω => empiricalRademacherComplexity_denseRestriction N hcont _
  rw [h]
  exact integrable_empiricalRademacherComplexity_comp (μ := Q) (X := Prod.fst)
    (fun i => (Φ.measurable_curry _).comp measurable_fst) zero_le_one fun i x => Φ.abs_le_one _ _

variable [FirstCountableTopology Z]

/-- A sequence in `𝒫_B` that is dense for the discrepancy (an enumeration of `𝒫_B⁰`). -/
theorem exists_denseSeq_PB (hcont : ∀ x, Continuous fun z => Φ z x) (hB : 0 ≤ B) :
    ∃ D : ℕ → Measure (ℝ × Z), (∀ n, D n ∈ PB B) ∧
      ∀ {N : ℕ} (x : Fin N → X), ∀ ρ ∈ PB B, ∀ ε > 0, ∃ n, discrepancy Φ Q x ρ (D n) ≤ ε := by
  obtain ⟨Z₀, hZ₀c, hZ₀d⟩ := TopologicalSpace.exists_countable_dense Z
  obtain ⟨D, hD⟩ := (PB0_countable (Z := Z) B hZ₀c).exists_eq_range (PB0_nonempty hB hZ₀d.nonempty)
  refine ⟨D, fun n => (hD ▸ Set.mem_range_self n : D n ∈ PB0 B Z₀).2, ?_⟩
  intro N x ρ hρ ε hε
  obtain ⟨ρ', hρ', h⟩ := exists_mem_PB0_discrepancy_le Φ hcont hZ₀d Q hB hρ x hε
  rw [hD] at hρ'
  obtain ⟨n, rfl⟩ := hρ'
  exact ⟨n, h⟩

end DevFun

/-! ### The expectation bound (ii) -/

section Main

variable (Φ : Feature X Z)

omit [MeasurableSpace X] in
/-- The loss `t ↦ ½ (clip_B(t) − y)²` is `(B + Ymax)`-Lipschitz on `ℝ` for `|y| ≤ Ymax`. -/
theorem abs_clipLoss_sub_le {B Ymax : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Ymax) (p : X × ℝ)
    (u v : ℝ) :
    |(1 / 2) * (clip B u - clip Ymax p.2) ^ 2 - (1 / 2) * (clip B v - clip Ymax p.2) ^ 2| ≤
      (B + Ymax) * |u - v| := by
  have ha := abs_clip_le hB u
  have hb := abs_clip_le hB v
  have hy := abs_clip_le hY p.2
  have hid : (1 / 2) * (clip B u - clip Ymax p.2) ^ 2 - (1 / 2) * (clip B v - clip Ymax p.2) ^ 2 =
      (clip B u - clip B v) * ((clip B u + clip B v - 2 * clip Ymax p.2) / 2) := by ring
  rw [hid, abs_mul]
  calc |clip B u - clip B v| * |(clip B u + clip B v - 2 * clip Ymax p.2) / 2|
      ≤ |u - v| * (B + Ymax) := by
        refine mul_le_mul (abs_clip_sub_clip_le B u v) ?_ (abs_nonneg _) (abs_nonneg _)
        rw [abs_div, abs_two, div_le_iff₀ two_pos]
        calc |clip B u + clip B v - 2 * clip Ymax p.2|
            ≤ |clip B u| + |clip B v| + 2 * |clip Ymax p.2| := by
              refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
              rw [abs_mul, abs_two]
          _ ≤ (B + Ymax) * 2 := by linarith
    _ = (B + Ymax) * |u - v| := mul_comm _ _

omit [MeasurableSpace X] in
/-- Replacing one sample point changes the sample mean of a `[0, b]`-valued function by at most
`b/N`. -/
theorem abs_mean_sub_mean_update_le {N : ℕ} {g : X × ℝ → ℝ} {b : ℝ} (h0 : ∀ p, 0 ≤ g p)
    (hb : ∀ p, g p ≤ b) (i : Fin N) (ω : Fin N → X × ℝ) (p : X × ℝ) :
    |(N : ℝ)⁻¹ * ∑ k, g (ω k) - (N : ℝ)⁻¹ * ∑ k, g (Function.update ω i p k)| ≤ b / N := by
  rw [← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk, sub_self])
      (fun h => absurd (Finset.mem_univ i) h),
    Function.update_self, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_le]
  constructor <;> linarith [h0 (ω i), hb (ω i), h0 p, hb p]

variable [Nonempty Z] {B Ymax : ℝ}

/-- **Contraction and Step 1 for the countable class**: for a sequence `D` in `𝒫_B`,
`\hatRad⁺_N({ℓ̃_{D n}}) ≤ (B + Ymax) B \hatRad_N(Φ)`. -/
theorem empiricalRademacherOneSided_lossClass_le (hB : 0 ≤ B) (hY : 0 ≤ Ymax)
    {D : ℕ → Measure (ℝ × Z)} (hD : ∀ n, D n ∈ PB B) {N : ℕ} (ω : Fin N → X × ℝ) :
    empiricalRademacherComplexity_without_abs N (fun n => lossClass Φ Ymax (D n)) ω ≤
      (B + Ymax) * (B * featureRademacher Φ N fun k => (ω k).1) := by
  have hBY : 0 ≤ B + Ymax := by linarith
  set ψ : X × ℝ → ℝ → ℝ := fun p t => (1 / 2) * (clip B t - clip Ymax p.2) ^ 2 with hψ
  set F : ℕ → X × ℝ → ℝ := fun n p => realization Φ (D n) p.1 with hF
  have hψL : ∀ (p : X × ℝ) u v, |ψ p u - ψ p v| ≤ (B + Ymax) * |u - v| := fun p u v =>
    abs_clipLoss_sub_le hB hY p u v
  /-- The loss is the Lipschitz map `ψ` applied to the realizations (clipping is inactive on
  `[−B, B]`). -/
  have hfeq : (fun n p => ψ p (F n p)) = fun n => lossClass Φ Ymax (D n) := by
    funext n p
    simp only [hψ, hF, lossClass]
    rw [clip_eq_self (abs_realization_le_of_mem_PB Φ (hD n) p.1)]
  haveI := PB.nonempty (Z := Z) hB
  calc empiricalRademacherComplexity_without_abs N (fun n => lossClass Φ Ymax (D n)) ω
      = empiricalRademacherComplexity_without_abs N (fun n p => ψ p (F n p)) ω := by rw [hfeq]
    _ ≤ (B + Ymax) * empiricalRademacherComplexity_without_abs N F ω :=
        empiricalRademacherComplexity_without_abs_contraction N F ψ ω hBY hψL (M := B)
          fun n k => abs_realization_le_of_mem_PB Φ (hD n) _
    _ = (B + Ymax) * empiricalRademacherComplexity_without_abs N
          (fun n => realization Φ (D n)) (fun k => (ω k).1) := rfl
    _ ≤ (B + Ymax) * empiricalRademacherComplexity_without_abs N
          (fun ρ : PB (Z := Z) B => realization Φ ρ) (fun k => (ω k).1) := by
        refine mul_le_mul_of_nonneg_left ?_ hBY
        exact empiricalRademacherComplexity_without_abs_reindex_le N
          (fun ρ : PB (Z := Z) B => realization Φ ρ) (fun n => ⟨D n, hD n⟩) _ (M := B)
          fun ρ k => abs_realization_le_of_mem_PB Φ ρ.2 _
    _ = (B + Ymax) * (B * featureRademacher Φ N fun k => (ω k).1) := by
        rw [empiricalRademacherOneSided_PB_eq Φ hB]

variable (Q : Measure (X × ℝ)) [IsProbabilityMeasure Q]

/-- Almost every sample has all labels in `[−Ymax, Ymax]`. -/
theorem ae_sample_labels_le (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (N : ℕ) :
    ∀ᵐ ω ∂sampleLaw N Q, ∀ k, |(ω k).2| ≤ Ymax :=
  ae_all_iff.mpr fun k => by
    have hm : (sampleLaw N Q).map (fun ω : Fin N → X × ℝ => ω k) = Q :=
      pi_map_eval (Ω := fun _ : Fin N => X × ℝ) (μ := fun _ : Fin N => Q) k
    refine ae_of_ae_map (p := fun q : X × ℝ => |q.2| ≤ Ymax)
      (show Measurable fun ω : Fin N → X × ℝ => ω k from measurable_pi_apply k).aemeasurable ?_
    rw [hm]
    exact hY

/-- **Bounded differences** of `G̃₊`: replacing one sample point changes it by at most
`(B + Ymax)²/(2N)`. -/
theorem abs_cdevPlus_sub_update_le (hB : 0 ≤ B) (hY : 0 ≤ Ymax) {N : ℕ} (i : Fin N)
    (ω : Fin N → X × ℝ) (p : X × ℝ) :
    |cdevPlus Φ Q B Ymax ω - cdevPlus Φ Q B Ymax (Function.update ω i p)| ≤
      (B + Ymax) ^ 2 / 2 / N := by
  haveI := PB.nonempty (Z := Z) hB
  unfold cdevPlus
  refine abs_ciSup_sub_ciSup_le ⟨(B + Ymax) ^ 2 / 2, ?_⟩ ⟨(B + Ymax) ^ 2 / 2, ?_⟩ fun ρ => ?_
  · rintro _ ⟨ρ, rfl⟩; exact (le_abs_self _).trans (abs_devFun_le Φ hY Q ω ρ.2)
  · rintro _ ⟨ρ, rfl⟩; exact (le_abs_self _).trans (abs_devFun_le Φ hY Q _ ρ.2)
  · rw [show (∫ q, lossClass Φ Ymax ρ q ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)) -
        (∫ q, lossClass Φ Ymax ρ q ∂Q -
          (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (Function.update ω i p k)) =
        -((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) -
          (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (Function.update ω i p k)) by ring, abs_neg]
    exact abs_mean_sub_mean_update_le (lossClass_nonneg Φ Ymax ρ) (lossClass_le Φ hY ρ.2) i ω p

/-- **Bounded differences** of `G̃₋`. -/
theorem abs_cdevMinus_sub_update_le (hB : 0 ≤ B) (hY : 0 ≤ Ymax) {N : ℕ} (i : Fin N)
    (ω : Fin N → X × ℝ) (p : X × ℝ) :
    |cdevMinus Φ Q B Ymax ω - cdevMinus Φ Q B Ymax (Function.update ω i p)| ≤
      (B + Ymax) ^ 2 / 2 / N := by
  haveI := PB.nonempty (Z := Z) hB
  unfold cdevMinus
  refine abs_ciSup_sub_ciSup_le ⟨(B + Ymax) ^ 2 / 2, ?_⟩ ⟨(B + Ymax) ^ 2 / 2, ?_⟩ fun ρ => ?_
  · rintro _ ⟨ρ, rfl⟩
    exact (abs_sub_comm _ _).symm.trans_le (abs_devFun_le Φ hY Q ω ρ.2) |>.trans' (le_abs_self _)
  · rintro _ ⟨ρ, rfl⟩
    exact (abs_sub_comm _ _).symm.trans_le (abs_devFun_le Φ hY Q _ ρ.2) |>.trans' (le_abs_self _)
  · rw [show ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ q, lossClass Φ Ymax ρ q ∂Q) -
        ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (Function.update ω i p k) -
          ∫ q, lossClass Φ Ymax ρ q ∂Q) =
        (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) -
          (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (Function.update ω i p k) by ring]
    exact abs_mean_sub_mean_update_le (lossClass_nonneg Φ Ymax ρ) (lossClass_le Φ hY ρ.2) i ω p

/-- `G̃ ≤ max(G̃₊, G̃₋)`. -/
theorem cdev_le_max (hB : 0 ≤ B) (hY : 0 ≤ Ymax) {N : ℕ} (ω : Fin N → X × ℝ) :
    cdev Φ Q B Ymax ω ≤ max (cdevPlus Φ Q B Ymax ω) (cdevMinus Φ Q B Ymax ω) := by
  haveI := PB.nonempty (Z := Z) hB
  unfold cdev cdevPlus cdevMinus
  have hbdd : BddAbove (Set.range fun ρ : PB (Z := Z) B =>
      ∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)) :=
    ⟨(B + Ymax) ^ 2 / 2, by
      rintro _ ⟨ρ, rfl⟩; exact (le_abs_self _).trans (abs_devFun_le Φ hY Q ω ρ.2)⟩
  have hbdd' : BddAbove (Set.range fun ρ : PB (Z := Z) B =>
      (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q) :=
    ⟨(B + Ymax) ^ 2 / 2, by
      rintro _ ⟨ρ, rfl⟩
      exact (abs_sub_comm _ _).symm.trans_le (abs_devFun_le Φ hY Q ω ρ.2)
        |>.trans' (le_abs_self _)⟩
  refine ciSup_le fun ρ => ?_
  rw [abs_le]
  constructor
  · have := le_ciSup hbdd ρ
    linarith [le_max_left (⨆ ρ : PB (Z := Z) B,
      (∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)))
      (⨆ ρ : PB (Z := Z) B,
      ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q))]
  · have := le_ciSup hbdd' ρ
    linarith [le_max_right (⨆ ρ : PB (Z := Z) B,
      (∫ p, lossClass Φ Ymax ρ p ∂Q - (N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k)))
      (⨆ ρ : PB (Z := Z) B,
      ((N : ℝ)⁻¹ * ∑ k, lossClass Φ Ymax ρ (ω k) - ∫ p, lossClass Φ Ymax ρ p ∂Q))]

variable [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]

/-- **`lem:uniform-deviation` (ii), clipped form**: `𝔼 G̃₊ ≤ 2B(B + Ymax) \Rad_N(Φ)`. -/
theorem integral_cdevPlus_le (hcont : ∀ x, Continuous fun z => Φ z x) (hB : 0 ≤ B)
    (hY : 0 ≤ Ymax) {N : ℕ} (hN : 0 < N) :
    ∫ ω, cdevPlus Φ Q B Ymax ω ∂sampleLaw N Q ≤
      2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q := by
  obtain ⟨D, hD, hdense⟩ := exists_denseSeq_PB Φ Q hcont hB
  have hBY : 0 ≤ B + Ymax := by linarith
  set f : ℕ → X × ℝ → ℝ := fun n => lossClass Φ Ymax (D n) with hf
  have hfm : ∀ n, Measurable (f n) := fun n => by
    haveI := (hD n).1; exact measurable_lossClass Φ Ymax (D n)
  have hfb : ∀ n p, |f n p| ≤ (B + Ymax) ^ 2 / 2 := fun n p => abs_lossClass_le Φ hY (hD n) p
  /-- Step 3 (symmetrization): `𝔼 G̃₊ ≤ 2 𝔼 \hatRad⁺_N({ℓ̃_{D n}})`. -/
  have h1 : ∫ ω, cdevPlus Φ Q B Ymax ω ∂sampleLaw N Q ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂sampleLaw N Q := by
    have := integral_iSup_integral_sub_mean_le (μ := Q) hN f hfm hfb
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) this
    exact cdevPlus_eq_iSup Φ Q hB hY hD hdense ω
  /-- Steps 1–2 (reduction and contraction), integrated. -/
  have hint1 : Integrable (fun ω : Fin N → X × ℝ =>
      empiricalRademacherComplexity_without_abs N f ω) (sampleLaw N Q) :=
    integrable_of_measurable_of_abs_le
      (measurable_empiricalRademacherComplexity_without_abs_comp f hfm)
      fun ω => abs_empiricalRademacherComplexity_without_abs_le f ω (by positivity) hfb
  calc ∫ ω, cdevPlus Φ Q B Ymax ω ∂sampleLaw N Q
      ≤ 2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂sampleLaw N Q := h1
    _ ≤ 2 * ∫ ω, (B + Ymax) * (B * featureRademacher Φ N fun k => (ω k).1) ∂sampleLaw N Q :=
        mul_le_mul_of_nonneg_left (integral_mono hint1
          (((integrable_featureRademacher Φ Q hcont N).const_mul B).const_mul (B + Ymax))
          fun ω => empiricalRademacherOneSided_lossClass_le Φ hB hY hD ω) two_pos.le
    _ = 2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q := by
        rw [integral_const_mul, integral_const_mul, expectedFeatureRademacher_eq]
        ring

/-- **`lem:uniform-deviation` (ii), clipped form**: `𝔼 G̃₋ ≤ 2B(B + Ymax) \Rad_N(Φ)`. -/
theorem integral_cdevMinus_le (hcont : ∀ x, Continuous fun z => Φ z x) (hB : 0 ≤ B)
    (hY : 0 ≤ Ymax) {N : ℕ} (hN : 0 < N) :
    ∫ ω, cdevMinus Φ Q B Ymax ω ∂sampleLaw N Q ≤
      2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q := by
  obtain ⟨D, hD, hdense⟩ := exists_denseSeq_PB Φ Q hcont hB
  have hBY : 0 ≤ B + Ymax := by linarith
  set f : ℕ → X × ℝ → ℝ := fun n => lossClass Φ Ymax (D n) with hf
  have hfm : ∀ n, Measurable (f n) := fun n => by
    haveI := (hD n).1; exact measurable_lossClass Φ Ymax (D n)
  have hfb : ∀ n p, |f n p| ≤ (B + Ymax) ^ 2 / 2 := fun n p => abs_lossClass_le Φ hY (hD n) p
  have h1 : ∫ ω, cdevMinus Φ Q B Ymax ω ∂sampleLaw N Q ≤
      2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂sampleLaw N Q := by
    have := integral_iSup_mean_sub_integral_le (μ := Q) hN f hfm hfb
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) this
    exact cdevMinus_eq_iSup Φ Q hB hY hD hdense ω
  have hint1 : Integrable (fun ω : Fin N → X × ℝ =>
      empiricalRademacherComplexity_without_abs N f ω) (sampleLaw N Q) :=
    integrable_of_measurable_of_abs_le
      (measurable_empiricalRademacherComplexity_without_abs_comp f hfm)
      fun ω => abs_empiricalRademacherComplexity_without_abs_le f ω (by positivity) hfb
  calc ∫ ω, cdevMinus Φ Q B Ymax ω ∂sampleLaw N Q
      ≤ 2 * ∫ ω, empiricalRademacherComplexity_without_abs N f ω ∂sampleLaw N Q := h1
    _ ≤ 2 * ∫ ω, (B + Ymax) * (B * featureRademacher Φ N fun k => (ω k).1) ∂sampleLaw N Q :=
        mul_le_mul_of_nonneg_left (integral_mono hint1
          (((integrable_featureRademacher Φ Q hcont N).const_mul B).const_mul (B + Ymax))
          fun ω => empiricalRademacherOneSided_lossClass_le Φ hB hY hD ω) two_pos.le
    _ = 2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q := by
        rw [integral_const_mul, integral_const_mul, expectedFeatureRademacher_eq]
        ring

/-- **`lem:uniform-deviation` (ii)**: `𝔼 G₊ ≤ 2B(B + Ymax) \Rad_N(Φ)` and
`𝔼 G₋ ≤ 2B(B + Ymax) \Rad_N(Φ)`. -/
@[blueprint "lem:uniform-deviation-expectation"
  (statement := /-- Let $Z$ be separable and first countable, $\varphi$ continuous in $z$,
    $Q\in\calP(\calX\times\R)$ with $|Y|\le\Ymax$ a.s., $B\ge0$, $\Ymax\ge0$ and $N\ge1$.
    Then $\E\,G_\pm\le2B(B+\Ymax)\,\Rad_N(\Phi)$. -/)]
theorem integral_uniformDevPlus_le (hcont : ∀ x, Continuous fun z => Φ z x)
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (hB : 0 ≤ B) (hYm : 0 ≤ Ymax) {N : ℕ} (hN : 0 < N) :
    ∫ ω, uniformDevPlus Φ Q B ω ∂sampleLaw N Q ≤
        2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q ∧
      ∫ ω, uniformDevMinus Φ Q B ω ∂sampleLaw N Q ≤
        2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q := by
  have hE := ae_sample_labels_le Q hY N
  constructor
  · rw [integral_congr_ae (hE.mono fun ω hω => uniformDevPlus_eq_cdevPlus Φ Q hY B ω hω)]
    exact integral_cdevPlus_le Φ Q hcont hB hYm hN
  · rw [integral_congr_ae (hE.mono fun ω hω => uniformDevMinus_eq_cdevMinus Φ Q hY B ω hω)]
    exact integral_cdevMinus_le Φ Q hcont hB hYm hN

/-! ### `lem:uniform-deviation` (iii) -/

/-- **Lemma `lem:uniform-deviation` (iii): uniform deviation over `𝒫_B`.**  For `δ ∈ (0,1)`,
with probability at least `1 − δ` over the sample,
`G ≤ 2B(B + Ymax) \Rad_N(Φ) + ((B + Ymax)²/2) √(log(2/δ)/(2N))`. -/
@[blueprint "lem:uniform-deviation"
  (statement := /-- Let $Z$ be separable and first countable, $\varphi$ continuous in $z$,
    $Q\in\calP(\calX\times\R)$ with $|Y|\le\Ymax$ a.s., $B>0$, $\Ymax\ge0$ and $N\ge1$.
    Let $G:=\sup_{\rho\in\calP_B}|L_N(\rho)-\tilde L(\rho)|$. Then for every
    $\delta\in(0,1)$, with probability at least $1-\delta$ over the i.i.d.\ sample of size $N$
    from $Q$,
    \[
      G\le2B(B+\Ymax)\,\Rad_N(\Phi)+\frac{(B+\Ymax)^2}{2}\sqrt{\frac{\log(2/\delta)}{2N}} .
    \]
    The proof is symmetrization (one-sided), the contraction principle, the identity
    $\hatRad_N(\calH_B)=B\hatRad_N(\Phi)$, McDiarmid's inequality for $G_\pm$ with bounded
    differences $(B+\Ymax)^2/(2N)$ and a union bound; the suprema over $\calP_B$ are computed
    on the countable dense subclass $\calP_B^0$. -/)]
theorem uniformDev_tail_bound [Nonempty X] (hcont : ∀ x, Continuous fun z => Φ z x)
    (hY : ∀ᵐ p ∂Q, |p.2| ≤ Ymax) (hYm : 0 ≤ Ymax) (hB : 0 < B) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω | uniformDev Φ Q B ω ≤
      2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q +
        (B + Ymax) ^ 2 / 2 * √(Real.log (2 / δ) / (2 * N))} := by
  obtain ⟨D, hD, hdense⟩ := exists_denseSeq_PB Φ Q hcont hB.le
  set b : ℝ := (B + Ymax) ^ 2 / 2 with hb
  have hbpos : 0 < b := by positivity
  set ε : ℝ := b * √(Real.log (2 / δ) / (2 * N)) with hε
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hε0 : 0 ≤ ε := by positivity
  set R : ℝ := 2 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q with hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  /-- Step 4 (concentration): McDiarmid for a measurable function with bounded differences
  `b/N`, at the level `ε`, gives failure probability `δ/2`. -/
  have hmc : ∀ (G : (Fin N → X × ℝ) → ℝ), Measurable G →
      (∀ (i : Fin N) (ω : Fin N → X × ℝ) (p : X × ℝ),
        |G ω - G (Function.update ω i p)| ≤ b / N) →
      (sampleLaw N Q).real {ω | G ω - ∫ ω', G ω' ∂sampleLaw N Q ≥ ε} ≤ δ / 2 := by
    intro G hG hdiff
    have h := measure_sub_integral_ge_le_of_bounded_difference (μ := Q) hG (c := b / N)
      (by positivity) hdiff hε0 hN
    rw [measureReal_def]
    refine h.trans (le_of_eq ?_)
    have hsq : ε ^ 2 = b ^ 2 * (Real.log (2 / δ) / (2 * N)) := by
      rw [hε, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : -2 * ε ^ 2 / (N * (b / N) ^ 2) = -Real.log (2 / δ) := by
      rw [hsq]
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hplus := hmc _ (measurable_cdevPlus Φ Q hB.le hYm hD hdense N)
    (abs_cdevPlus_sub_update_le Φ Q hB.le hYm)
  have hminus := hmc _ (measurable_cdevMinus Φ Q hB.le hYm hD hdense N)
    (abs_cdevMinus_sub_update_le Φ Q hB.le hYm)
  have hEplus := integral_cdevPlus_le Φ Q hcont hB.le hYm hN
  have hEminus := integral_cdevMinus_le Φ Q hcont hB.le hYm hN
  /-- The union bound and the complement. -/
  set A : Set (Fin N → X × ℝ) :=
    {ω | cdevPlus Φ Q B Ymax ω - ∫ ω', cdevPlus Φ Q B Ymax ω' ∂sampleLaw N Q ≥ ε} with hA
  set A' : Set (Fin N → X × ℝ) :=
    {ω | cdevMinus Φ Q B Ymax ω - ∫ ω', cdevMinus Φ Q B Ymax ω' ∂sampleLaw N Q ≥ ε} with hA'
  have hunion : (sampleLaw N Q).real (A ∪ A') ≤ δ :=
    (measureReal_union_le A A').trans (by linarith)
  have hcompl : 1 - δ ≤ (sampleLaw N Q).real (A ∪ A')ᶜ := by
    have := measureReal_union_le (μ := sampleLaw N Q) (A ∪ A') (A ∪ A')ᶜ
    rw [Set.union_compl_self, probReal_univ] at this
    linarith
  /-- The good event: all labels in `[−Ymax, Ymax]`, where `G = G̃`. -/
  have hE := ae_sample_labels_le Q hY N
  have hsub : (A ∪ A')ᶜ ∩ {ω | ∀ k, |(ω k).2| ≤ Ymax} ⊆
      {ω | uniformDev Φ Q B ω ≤ R + ε} := by
    rintro ω ⟨hω, hωY⟩
    simp only [hA, hA', Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_le]
      at hω
    rw [Set.mem_setOf_eq, uniformDev_eq_cdev Φ Q hY B ω hωY]
    refine (cdev_le_max Φ Q hB.le hYm ω).trans (max_le ?_ ?_)
    · linarith [hω.1, hEplus]
    · linarith [hω.2, hEminus]
  have hnull : (sampleLaw N Q) {ω | ∀ k, |(ω k).2| ≤ Ymax}ᶜ = 0 := by
    rw [ae_iff] at hE
    exact hE
  calc 1 - δ ≤ (sampleLaw N Q).real (A ∪ A')ᶜ := hcompl
    _ = (sampleLaw N Q).real ((A ∪ A')ᶜ ∩ {ω | ∀ k, |(ω k).2| ≤ Ymax}) := by
        rw [measureReal_def, measureReal_def, measure_inter_conull hnull]
    _ ≤ (sampleLaw N Q).real {ω | uniformDev Φ Q B ω ≤ R + ε} := measureReal_mono hsub

end Main

/-! ### The uniform deviations `G_N` and `H_N` of the fixed classes (`lem:GN`, `lem:HN`) -/

section Fixed

variable (Φ : Feature X Z) [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]
  [FirstCountableTopology Z] [Nonempty Z] [Nonempty X] (Q : Measure (X × ℝ))
  [IsProbabilityMeasure Q]

omit [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty Z] [Nonempty X] [IsProbabilityMeasure Q] in
/-- `H_N` is FoML's uniform deviation of the product class on the inputs. -/
theorem productDev_eq {N : ℕ} (ω : Fin N → X × ℝ) :
    productDev Φ Q ω = uniformDeviation N (productClass Φ) Q Prod.fst (fun k => (ω k).1) := rfl

/-- The confidence radius `√(2 log(1/δ)/N)` is at most `√(2 log(2/δ)/N)`. -/
theorem sqrt_two_mul_log_one_div_le {δ : ℝ} (hδ0 : 0 < δ) (N : ℕ) :
    √(2 * Real.log (1 / δ) / N) ≤ √(2 * Real.log (2 / δ) / N) := by
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    (Nat.cast_nonneg N))
  exact Real.log_le_log (by positivity) (by
    rw [div_le_div_iff_of_pos_right hδ0]; norm_num)

/-- **Lemma `lem:HN` (high-probability bound on `H_N`).**  With probability at least
`1 − δ₂`, `H_N ≤ 2 \Rad_N(Ψ) + √(2 log(2/δ₂)/N)` (FoML's separable-class confidence bound
for the product class, which is bounded by one and continuous in `(z, z')`). -/
@[blueprint "lem:HN"
  (statement := /-- Assume (A3) and an i.i.d.\ sample of size $N\ge1$ (only the $x_i$ are
    used). For every $\delta_2\in(0,1)$, with probability at least $1-\delta_2$,
    $H_N\le2\,\Rad_N(\Psi)+\sqrt{2\log(2/\delta_2)/N}$. (FoML's bound has the sharper radius
    $\sqrt{2\log(1/\delta_2)/N}$, obtained without a union bound.) -/)]
theorem productDev_tail_bound (hcont : ∀ x, Continuous fun z => Φ z x) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω | productDev Φ Q ω ≤
      2 * expectedProductRademacher Φ N Q + √(2 * Real.log (2 / δ) / N)} := by
  have hmeas : ∀ p : Z × Z, Measurable (productClass Φ p) := fun p =>
    (Φ.measurable_curry p.1).mul (Φ.measurable_curry p.2)
  have hbound : ∀ (p : Z × Z) (x : X), |productClass Φ p x| ≤ 1 := fun p x => by
    rw [productClass_apply, abs_mul]
    exact mul_le_one₀ (Φ.abs_apply_le_one _ _) (abs_nonneg _) (Φ.abs_apply_le_one _ _)
  have hcont' : ∀ x, Continuous fun p : Z × Z => productClass Φ p x := fun x =>
    ((hcont x).comp continuous_fst).mul ((hcont x).comp continuous_snd)
  have h := uniform_deviation_tail_bound_separable_of_rademacher_le_delta (μ := Q) hN
    (productClass Φ) hmeas Prod.fst measurable_fst (b := 1) one_pos hbound hcont'
    (C := expectedProductRademacher Φ N Q) le_rfl hδ0 hδ1.le
  set s : Set (Fin N → X × ℝ) := {S | 2 * expectedProductRademacher Φ N Q +
    deterministicConfidenceRadius 1 δ N ≤
      uniformDeviation N (productClass Φ) Q Prod.fst (Prod.fst ∘ S)} with hs
  have h' : (sampleLaw N Q).real s ≤ δ := h
  have hcompl : 1 - δ ≤ (sampleLaw N Q).real sᶜ := by
    have := measureReal_union_le (μ := sampleLaw N Q) s sᶜ
    rw [Set.union_compl_self, probReal_univ] at this
    linarith
  have hradius : deterministicConfidenceRadius 1 δ N ≤ √(2 * Real.log (2 / δ) / N) := by
    unfold deterministicConfidenceRadius confidenceRadius
    rw [one_mul]
    exact sqrt_two_mul_log_one_div_le hδ0 N
  refine hcompl.trans (measureReal_mono fun ω hω => ?_)
  simp only [hs, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
  rw [Set.mem_setOf_eq, productDev_eq]
  exact le_trans hω.le (add_le_add le_rfl hradius)

omit [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty Z] [Nonempty X] [IsProbabilityMeasure Q] in
/-- `G_N` is FoML's uniform deviation of the class `{φ_z e}`. -/
theorem residualDev_eq (e : X × ℝ → ℝ) {N : ℕ} (ω : Fin N → X × ℝ) :
    residualDev Φ Q e ω = uniformDeviation N (residualClass Φ e) Q id (id ∘ ω) := rfl

omit [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [FirstCountableTopology Z]
  [Nonempty X] in
/-- **Contraction for `{φ_z e}`**: `\hatRad_N({φ_z e}) ≤ E_* \hatRad_N(Φ)` for `|e| ≤ E_*`
(the one-sided contraction with the maps `t ↦ e(x_i) t`, applied to the sign-symmetrized
classes). -/
@[blueprint "lem:residual-class-contraction"
  (statement := /-- For $|e|\le E_*$ and every sample $(x_i,y_i)_{i=1}^N$,
    $\hatRad_N(\{\varphi_ze\})\le E_*\,\hatRad_N(\Phi)$, by the contraction lemma with the
    $E_*$-Lipschitz maps $t\mapsto e(x_i,y_i)t$. -/)]
theorem empiricalRademacher_residualClass_le {e : X × ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ p, |e p| ≤ E) (N : ℕ) (S : Fin N → X × ℝ) :
    empiricalRademacherComplexity N (residualClass Φ e) S ≤
      E * empiricalRademacherComplexity N Φ.φ (Prod.fst ∘ S) := by
  set Φ' : Z → X × ℝ → ℝ := fun z p => Φ z p.1 with hΦ'
  have h1 : empiricalRademacherComplexity N (residualClass Φ e) S =
      empiricalRademacherComplexity_without_abs N (signSymmetrization (residualClass Φ e)) S :=
    empiricalRademacherComplexity_eq_without_abs_signSymmetrization N _ S E hE fun z k => by
      simp only [residualClass]
      rw [abs_mul]
      exact (mul_le_mul (Φ.abs_apply_le_one _ _) (he _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul E)
  have h2 : empiricalRademacherComplexity N Φ' S =
      empiricalRademacherComplexity_without_abs N (signSymmetrization Φ') S :=
    empiricalRademacherComplexity_eq_without_abs_signSymmetrization N Φ' S 1 zero_le_one
      fun z k => Φ.abs_apply_le_one _ _
  have h3 : empiricalRademacherComplexity N Φ' S =
      empiricalRademacherComplexity N Φ.φ (Prod.fst ∘ S) :=
    empiricalRademacherComplexity_comp N Φ.φ Prod.fst S
  set ψ : X × ℝ → ℝ → ℝ := fun p t => e p * t with hψ
  have hψL : ∀ (p : X × ℝ) u v, |ψ p u - ψ p v| ≤ E * |u - v| := fun p u v => by
    simp only [hψ]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (he p) (abs_nonneg _)
  have hfeq : (fun i p => ψ p (signSymmetrization Φ' i p)) =
      signSymmetrization (residualClass Φ e) := by
    funext i p
    simp only [hψ, signSymmetrization, residualClass, hΦ']
    split_ifs <;> ring
  have h4 := empiricalRademacherComplexity_without_abs_contraction N (signSymmetrization Φ') ψ S
    hE hψL (M := 1) fun i k => by
      simp only [signSymmetrization, hΦ']
      split_ifs <;> simp [Φ.abs_apply_le_one]
  rw [h1, ← hfeq, ← h3, h2]
  exact h4

omit [FirstCountableTopology Z] [Nonempty X] in
/-- `\Rad_N({φ_z e}) ≤ E_* \Rad_N(Φ)`. -/
theorem rademacher_residualClass_le (hcont : ∀ x, Continuous fun z => Φ z x) {e : X × ℝ → ℝ}
    (hem : Measurable e) {E : ℝ} (hE : 0 ≤ E) (he : ∀ p, |e p| ≤ E) (N : ℕ) :
    rademacherComplexity N (residualClass Φ e) Q id ≤ E * expectedFeatureRademacher Φ N Q := by
  have hcontE : ∀ p, Continuous fun z => residualClass Φ e z p := fun p =>
    (hcont p.1).mul continuous_const
  have hint1 : Integrable (fun ω : Fin N → X × ℝ =>
      empiricalRademacherComplexity N (residualClass Φ e) (id ∘ ω)) (Measure.pi fun _ => Q) := by
    have h : (fun ω : Fin N → X × ℝ =>
        empiricalRademacherComplexity N (residualClass Φ e) (id ∘ ω)) =
        fun ω => empiricalRademacherComplexity N (denseRestriction (residualClass Φ e))
          (id ∘ ω) :=
      funext fun ω => empiricalRademacherComplexity_denseRestriction N hcontE _
    rw [h]
    exact integrable_empiricalRademacherComplexity_comp (μ := Q) (X := id)
      (fun i => (((Φ.measurable_curry _).comp measurable_fst).mul hem).comp measurable_id) hE
      fun i p => by
        simp only [denseRestriction_apply, residualClass]
        rw [abs_mul]
        exact (mul_le_mul (Φ.abs_apply_le_one _ _) (he _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul E)
  unfold rademacherComplexity
  refine (integral_mono hint1 ((integrable_featureRademacher Φ Q hcont N).const_mul E)
    fun ω => empiricalRademacher_residualClass_le Φ hE he N ω).trans (le_of_eq ?_)
  rw [integral_const_mul]
  rfl

/-- **Lemma `lem:GN` (high-probability bound on `G_N`).**  For a measurable `e` with
`|e| ≤ E_*` (in the paper `e(x, y) = y − f(x)`), with probability at least `1 − δ₁`,
`G_N ≤ 2 E_* \Rad_N(Φ) + E_* √(2 log(2/δ₁)/N)`. -/
@[blueprint "lem:GN"
  (statement := /-- Assume (A3), an i.i.d.\ sample of size $N\ge1$ and a measurable
    $e\colon\calX\times\R\to\R$ with $|e|\le E_*$, $E_*>0$ (in the paper $e(x,y)=y-f(x)$). For
    every $\delta_1\in(0,1)$, with probability at least $1-\delta_1$,
    $G_N\le2E_*\,\Rad_N(\Phi)+E_*\sqrt{2\log(2/\delta_1)/N}$. -/)]
theorem residualDev_tail_bound (hcont : ∀ x, Continuous fun z => Φ z x) {e : X × ℝ → ℝ}
    (hem : Measurable e) {E : ℝ} (hE : 0 < E) (he : ∀ p, |e p| ≤ E) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω | residualDev Φ Q e ω ≤
      2 * E * expectedFeatureRademacher Φ N Q + E * √(2 * Real.log (2 / δ) / N)} := by
  have hmeas : ∀ z, Measurable (residualClass Φ e z) := fun z =>
    ((Φ.measurable_curry z).comp measurable_fst).mul hem
  have hbound : ∀ (z : Z) (p : X × ℝ), |residualClass Φ e z p| ≤ E := fun z p => by
    simp only [residualClass]
    rw [abs_mul]
    exact (mul_le_mul (Φ.abs_apply_le_one _ _) (he _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul E)
  have hcont' : ∀ p, Continuous fun z => residualClass Φ e z p := fun p =>
    (hcont p.1).mul continuous_const
  have h := uniform_deviation_tail_bound_separable_of_rademacher_le_delta (μ := Q) hN
    (residualClass Φ e) hmeas id measurable_id (b := E) hE hbound hcont'
    (C := E * expectedFeatureRademacher Φ N Q)
    (rademacher_residualClass_le Φ Q hcont hem hE.le he N)
    hδ0 hδ1.le
  set s : Set (Fin N → X × ℝ) := {S | 2 * (E * expectedFeatureRademacher Φ N Q) +
    deterministicConfidenceRadius E δ N ≤
      uniformDeviation N (residualClass Φ e) Q id (id ∘ S)} with hs
  have h' : (sampleLaw N Q).real s ≤ δ := h
  have hcompl : 1 - δ ≤ (sampleLaw N Q).real sᶜ := by
    have := measureReal_union_le (μ := sampleLaw N Q) s sᶜ
    rw [Set.union_compl_self, probReal_univ] at this
    linarith
  have hradius : deterministicConfidenceRadius E δ N ≤ E * √(2 * Real.log (2 / δ) / N) := by
    unfold deterministicConfidenceRadius confidenceRadius
    exact mul_le_mul_of_nonneg_left (sqrt_two_mul_log_one_div_le hδ0 N) hE.le
  refine hcompl.trans (measureReal_mono fun ω hω => ?_)
  simp only [hs, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
  rw [Set.mem_setOf_eq, residualDev_eq]
  refine le_trans hω.le ?_
  rw [← mul_assoc]
  exact add_le_add le_rfl hradius

/-- **`lem:GN` for the residual `e(x, y) = y − f(x)`**, bounded by `E_*` only `Q`-almost
everywhere: the deviation of the unclipped residual agrees with that of the clipped one on a
set of full measure. -/
@[blueprint "lem:GN-residual"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:GN}, with $e(x,y)=y-f(x)$ for a
    measurable $f$ and $|Y-f(X)|\le E_*$ almost surely, the same bound holds for
    $G_N=\sup_z|(P_N-P)(\varphi_ze)|$. -/)]
theorem residualDev_tail_bound_ae (hcont : ∀ x, Continuous fun z => Φ z x) {f : X → ℝ}
    (hf : Measurable f) {E : ℝ} (hE : 0 < E) (hae : ∀ᵐ p ∂Q, |p.2 - f p.1| ≤ E) {N : ℕ}
    (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (sampleLaw N Q).real {ω | residualDev Φ Q (fun p => p.2 - f p.1) ω ≤
      2 * E * expectedFeatureRademacher Φ N Q + E * √(2 * Real.log (2 / δ) / N)} := by
  set e : X × ℝ → ℝ := fun p => p.2 - f p.1 with he_def
  set et : X × ℝ → ℝ := fun p => clip E (e p) with het_def
  have hem : Measurable et := (measurable_clip E).comp (measurable_snd.sub (hf.comp measurable_fst))
  have hetb : ∀ p, |et p| ≤ E := fun p => abs_clip_le hE.le _
  have h := residualDev_tail_bound Φ Q hcont hem hE hetb hN hδ0 hδ1
  /-- On the samples with `|e(x_k, y_k)| ≤ E_*` the two deviations agree. -/
  have hgood : ∀ᵐ ω ∂sampleLaw N Q, ∀ k, |e (ω k)| ≤ E :=
    ae_all_iff.mpr fun k => by
      have hm : (sampleLaw N Q).map (fun ω : Fin N → X × ℝ => ω k) = Q :=
        pi_map_eval (Ω := fun _ : Fin N => X × ℝ) (μ := fun _ : Fin N => Q) k
      refine ae_of_ae_map (p := fun q : X × ℝ => |e q| ≤ E)
        (show Measurable fun ω : Fin N → X × ℝ => ω k from measurable_pi_apply k).aemeasurable ?_
      rw [hm]
      exact hae
  have hint : ∀ z, ∫ p, Φ z p.1 * e p ∂Q = ∫ p, Φ z p.1 * et p ∂Q := fun z =>
    integral_congr_ae (hae.mono fun p hp => by
      simp only [het_def]
      rw [clip_eq_self (show |e p| ≤ E from hp)])
  have heq : ∀ ω : Fin N → X × ℝ, (∀ k, |e (ω k)| ≤ E) →
      residualDev Φ Q e ω = residualDev Φ Q et ω := by
    intro ω hω
    unfold residualDev
    refine iSup_congr fun z => ?_
    have hsum : ∑ k, Φ z (ω k).1 * e (ω k) = ∑ k, Φ z (ω k).1 * et (ω k) :=
      Finset.sum_congr rfl fun k _ => by
        simp only [het_def]
        rw [clip_eq_self (hω k)]
    rw [hint z, hsum]
  have hnull : (sampleLaw N Q) {ω | ∀ k, |e (ω k)| ≤ E}ᶜ = 0 := by
    rw [ae_iff] at hgood
    exact hgood
  calc 1 - δ ≤ (sampleLaw N Q).real {ω | residualDev Φ Q et ω ≤
        2 * E * expectedFeatureRademacher Φ N Q + E * √(2 * Real.log (2 / δ) / N)} := h
    _ = (sampleLaw N Q).real ({ω | residualDev Φ Q et ω ≤
        2 * E * expectedFeatureRademacher Φ N Q + E * √(2 * Real.log (2 / δ) / N)} ∩
          {ω | ∀ k, |e (ω k)| ≤ E}) := by
        rw [measureReal_def, measureReal_def, measure_inter_conull hnull]
    _ ≤ _ := by
        refine measureReal_mono fun ω hω => ?_
        rw [Set.mem_setOf_eq, heq ω hω.2]
        exact hω.1

end Fixed

end LeanTends2Ridgelet
