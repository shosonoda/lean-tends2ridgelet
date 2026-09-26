import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Dynamics
import LeanTends2Ridgelet.Dynamics.EntropySandwich
import LeanTends2Ridgelet.Dynamics.LSI
import LeanTends2Ridgelet.ToMathlib.KLProduct
import LeanTends2Ridgelet.ToMathlib.LogSobolev.KLForm
import LeanTends2Ridgelet.ToMathlib.LinearODE

/-!
# Exponential convergence of the mean-field Langevin dynamics

Theorem `thm:mfld-convergence` of the paper (Section 4), for an MFLD flow `(ρ_t)_{t ≥ 0}`
(`IsMFLDFlow`, the paper's Hypothesis W) whose proximal Gibbs measures satisfy a uniform
log-Sobolev inequality in KL form (`SatisfiesLSIKLParam`), and the minimizer `ρ*`:

* `ℱ(ρ_t) − ℱ(ρ*) ≤ e^{−2αβt} (ℱ(ρ_0) − ℱ(ρ*))` (`freeEnergy_sub_le_exp_mul_of_isMFLDFlow`),
* `KL(ρ_t‖ρ*) ≤ β⁻¹ e^{−2αβt} (ℱ(ρ_0) − ℱ(ρ*))` (`klDiv_le_exp_mul_of_isMFLDFlow`),
* `‖F_{ρ_t} − F_{ρ*}‖² ≤ 2 e^{−2αβt} (ℱ(ρ_0) − ℱ(ρ*))`
  (`norm_realizationLp_sub_sq_le_of_isMFLDFlow`).

The proof is the paper's: the energy identity, the entropy sandwich `lem:entropy-sandwich` and
the LSI give `Φ(t) := ℱ(ρ_t) − ℱ(ρ*)` the integral inequality `Φ(t) ≤ Φ(s) − 2αβ ∫_s^t Φ`, and
Grönwall's inequality gives the exponential decay.  Grönwall is proved in an elementary
discrete form (`le_exp_neg_mul_of_forall_mul_le`, `ToMathlib/LinearODE`): since `Φ` is
nonincreasing, the inequality
gives `Φ(t)(1 + K(t − s)) ≤ Φ(s)`, hence `Φ(t) ≤ Φ(0)/(1 + Kt/n)^n → e^{−Kt} Φ(0)`; no regularity
of `Φ` beyond the integrated energy identity is needed.

The `W₂` bound `eq:mfld-w2` of the theorem (Talagrand's inequality) is not formalized: Mathlib
has no Wasserstein distance.

Also here:

* the passage from the LSI to its KL form (L1), `SatisfiesLSI.satisfiesLSIKL`, proved in
  `ToMathlib/LogSobolev/KLForm` (approximation of `√(dρ/dμ)` by compactly supported `C¹`
  functions, on a finite-dimensional space) and restated here, and its version on `Θ`
  (`SatisfiesLSIParam.satisfiesLSIKLParam`), derived from it through the invariance of the KL
  divergence under the identification of `Θ` with its Euclidean version
  (`klDiv_map_measurableEquiv` of `ToMathlib/KLProduct`);
* the well-posedness and energy identity theorem (`thm:mfld-wellposed` + `thm:energy-identity`)
  under (A9), stated with `sorry` (`exists_isMFLDFlow`): the McKean–Vlasov SDE has a flow of laws
  which is an MFLD flow;
* the unconditional convergence `cor:mfld-unconditional`, combining the above with the uniform
  LSI of `cor:uniform-lsi` (`mfld_unconditional`; the `C¹` analysis maps required by
  `cor:uniform-lsi` come from the smooth bounded feature of (A9),
  `Feature.SmoothBounded.contDiff_analysis_Lp`; it inherits the `sorry`s of the well-posedness
  theorem and of the Gaussian LSI).
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

section Euclidean

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

omit [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- `KL` is invariant under the identification of `Θ` with its Euclidean version. -/
theorem klDiv_toEuclidean (ρ μ : Measure (ℝ × Z)) [IsFiniteMeasure ρ] [IsFiniteMeasure μ] :
    klDiv (toEuclidean ρ) (toEuclidean μ) = klDiv ρ μ :=
  klDiv_map_measurableEquiv ρ μ (MeasurableEquiv.toLp 2 (ℝ × Z))

/-- The Fisher information on `Θ` is nonnegative. -/
theorem relativeFisherParam_nonneg (ρ μ : Measure (ℝ × Z)) : 0 ≤ relativeFisherParam ρ μ :=
  relativeFisher_nonneg _ _

end Euclidean

/-! ### From the log-Sobolev inequality to its KL form -/

section LSIKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **(L1): the KL form of the log-Sobolev inequality.** If `μ` satisfies `LSI(α)` on a
finite-dimensional space, then `KL(ρ‖μ) ≤ (1/(2α)) I(ρ|μ)` for every probability measure `ρ`
with a smooth density with respect to `μ` and `KL(ρ‖μ) < ∞` (substitute `g = √(dρ/dμ)`, cut
off by compactly supported functions, in the LSI).  Proved in `ToMathlib/LogSobolev/KLForm`. -/
@[blueprint "lem:lsi-kl-form"
  (statement := /-- \emph{(L1.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$ on a
    finite-dimensional space, $\rho\ll\mu$ is a probability measure with
    $\KL(\rho\|\mu)<\infty$, $\log\frac{\dd\rho}{\dd\mu}$ is $C^1$ and
    $\nabla\log\frac{\dd\rho}{\dd\mu}\in L^2(\rho)$, then
    $\KL(\rho\|\mu)\le\frac1{2\alpha}I(\rho|\mu)$ (substitute $g=\sqrt{\dd\rho/\dd\mu}$, cut off
    by compactly supported functions, in the LSI). -/)]
theorem SatisfiesLSI.satisfiesLSIKL {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (h : SatisfiesLSI μ α) : SatisfiesLSIKL μ α :=
  LogSobolev.SatisfiesLSI.satisfiesLSIKL hα h

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [FiniteDimensional ℝ Z]
  [BorelSpace Z]

/-- **(L1) on the parameter space** (`Z` finite dimensional). -/
@[blueprint "lem:lsi-kl-form-param"
  (statement := /-- If a probability measure $\mu$ on $\Theta$ ($Z$ finite dimensional)
    satisfies $\mathrm{LSI}(\alpha)$, then it satisfies the KL form of $\mathrm{LSI}(\alpha)$. -/)]
theorem SatisfiesLSIParam.satisfiesLSIKLParam {μ : Measure (ℝ × Z)} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) (h : SatisfiesLSIParam μ α) : SatisfiesLSIKLParam μ α := by
  intro ρ hρ hsm hkl
  haveI := hρ
  have h1 := h.satisfiesLSIKL hα (toEuclidean ρ) inferInstance hsm
    (by rwa [klDiv_toEuclidean])
  rwa [klDiv_toEuclidean] at h1

end LSIKL

/-! ### Exponential convergence along an MFLD flow -/

section Convergence

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {ρ : ℝ → Measure (ℝ × Z)}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν₀] in
/-- Along an MFLD flow the free energy is nonincreasing (the Fisher information is
nonnegative). -/
@[blueprint "lem:mfld-flow-antitone"
  (statement := /-- Along an MFLD flow, $t\mapsto\calF(\rho_t)$ is nonincreasing on
    $[0,\infty)$. -/)]
theorem IsMFLDFlow.freeEnergy_antitoneOn (hflow : IsMFLDFlow Φ P f lam β ν₀ ρ) :
    AntitoneOn (fun t => freeEnergy Φ P f lam β ν₀ (ρ t)) (Set.Ici 0) := by
  intro s hs t _ hst
  simp only
  rw [hflow.energy_identity s t hs hst]
  have h : 0 ≤ ∫ u in s..t, relativeFisherParam (ρ u) (proximalGibbs Φ P f lam β ν₀ (ρ u)) :=
    intervalIntegral.integral_nonneg hst fun u _ => relativeFisherParam_nonneg _ _
  nlinarith [sq_nonneg β]

/-- **Theorem `thm:mfld-convergence`, the free energy.** For an MFLD flow whose proximal Gibbs
measures satisfy the KL form of `LSI(α)` uniformly in `t ≥ 0`, and the minimizer `ρ*`,
`ℱ(ρ_t) − ℱ(ρ*) ≤ e^{−2αβt} (ℱ(ρ_0) − ℱ(ρ*))`. -/
@[blueprint "thm:mfld-convergence-free-energy"
  (statement := /-- Assume (A3), (A5), $f\in L^2(P_X)$, let $(\rho_t)_{t\ge0}$ be an MFLD flow
    (Hypothesis~W) and assume that $\hat\mu_{\rho_t}$ satisfies the KL form of
    $\mathrm{LSI}(\alpha_*)$ for every $t\ge0$. Then for all $t\ge0$
    \[
      \calF(\rho_t)-\calF(\rho^*)\le e^{-2\alpha_*\beta t}\bigl(\calF(\rho_0)-\calF(\rho^*)\bigr).
    \] -/)
  (proof := /-- Put $\Phi(t):=\calF(\rho_t)-\calF(\rho^*)\ge0$. By (W2), $\Phi$ is nonincreasing.
    For a.e.\ $u\ge0$, the right inequality of Lemma~\ref{lem:entropy-sandwich} and (L1) give
    $\Phi(u)\le\beta\KL(\rho_u\|\hat\mu_{\rho_u})
    \le\frac{\beta}{2\alpha_*}I(\rho_u|\hat\mu_{\rho_u})$.
    Hence, for $0\le s\le t$,
    $\Phi(t)=\Phi(s)-\beta^2\int_s^tI(\rho_u|\hat\mu_{\rho_u})\dd u
    \le\Phi(s)-2\alpha_*\beta\int_s^t\Phi(u)\dd u\le\Phi(s)-2\alpha_*\beta(t-s)\Phi(t)$,
    and Lemma~\ref{lem:discrete-gronwall} (Gr\"onwall) concludes. -/)]
theorem freeEnergy_sub_le_exp_mul_of_isMFLDFlow (hlam : 0 < lam) (hβ : 0 < β) {α : ℝ}
    (hα : 0 < α) (hflow : IsMFLDFlow Φ P f lam β ν₀ ρ)
    (hlsi : ∀ t, 0 ≤ t → SatisfiesLSIKLParam (proximalGibbs Φ P f lam β ν₀ (ρ t)) α)
    (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
    {t : ℝ} (ht : 0 ≤ t) :
    freeEnergy Φ P f lam β ν₀ (ρ t) - freeEnergy Φ P f lam β ν₀ ρs ≤
      Real.exp (-(2 * α * β * t)) *
        (freeEnergy Φ P f lam β ν₀ (ρ 0) - freeEnergy Φ P f lam β ν₀ ρs) := by
  set F : ℝ → ℝ := fun u => freeEnergy Φ P f lam β ν₀ (ρ u) - freeEnergy Φ P f lam β ν₀ ρs
    with hF
  set I : ℝ → ℝ := fun u => relativeFisherParam (ρ u) (proximalGibbs Φ P f lam β ν₀ (ρ u))
    with hI
  have hK : 0 ≤ 2 * α * β := by positivity
  /-- Step 1: for a.e. `u ≥ 0`, `(2α/β) Φ(u) ≤ I(ρ_u|μ̂_{ρ_u})` (entropy sandwich and (L1)). -/
  have hpt : ∀ᵐ u ∂(volume : Measure ℝ), 0 ≤ u → 2 * α / β * F u ≤ I u := by
    filter_upwards [hflow.smooth_density] with u hu hu0
    obtain ⟨hprob, hdom⟩ := hflow.mem_domain u hu0
    haveI := hprob
    obtain ⟨hKL, -, hsand⟩ := entropy_sandwich Φ P f ν₀ hlam hβ ρs hρs hmin (ρ u) hdom
    have hL := hlsi u hu0 (ρ u) hprob (hu hu0) hKL
    have h1 : F u ≤ β * (1 / (2 * α) * I u) :=
      hsand.trans (mul_le_mul_of_nonneg_left hL hβ.le)
    calc 2 * α / β * F u ≤ 2 * α / β * (β * (1 / (2 * α) * I u)) := by gcongr
      _ = I u := by field_simp
  /-- Step 2: `Φ` is nonincreasing on `[0, ∞)`. -/
  have hanti : ∀ s t, 0 ≤ s → s ≤ t → F t ≤ F s := fun s t hs hst => by
    simp only [hF]
    linarith [IsMFLDFlow.freeEnergy_antitoneOn Φ P f ν₀ hflow (Set.mem_Ici.mpr hs)
      (Set.mem_Ici.mpr (hs.trans hst)) hst]
  /-- Step 3: the discrete inequality `Φ(t) (1 + 2αβ (t − s)) ≤ Φ(s)` from the energy identity:
  `∫_s^t I ≥ (t − s) (2α/β) Φ(t)`. -/
  have key : ∀ s t, 0 ≤ s → s ≤ t → F t * (1 + 2 * α * β * (t - s)) ≤ F s := by
    intro s t hs hst
    have hid := hflow.energy_identity s t hs hst
    have hint : IntervalIntegrable I volume s t := by
      refine (hflow.fisher_integrable t).mono_set ?_
      rw [Set.uIcc_of_le hst, Set.uIcc_of_le (hs.trans hst)]
      exact Set.Icc_subset_Icc_left hs
    have hmono : ∫ _u in s..t, 2 * α / β * F t ≤ ∫ u in s..t, I u := by
      refine intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const hint ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hpt] with u hu hu'
      have hu0 : 0 ≤ u := hs.trans hu'.1
      calc 2 * α / β * F t ≤ 2 * α / β * F u := by gcongr; exact hanti u t hu0 hu'.2
        _ ≤ I u := hu hu0
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hFt : F t = F s - β ^ 2 * ∫ u in s..t, I u := by
      simp only [hF, hI]
      linarith [hid]
    have e : β ^ 2 * ((t - s) * (2 * α / β * F t)) = 2 * α * β * (t - s) * F t := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg β)]
  /-- Step 4: Grönwall. -/
  exact le_exp_neg_mul_of_forall_mul_le hK key ht

/-- **Theorem `thm:mfld-convergence`, the relative entropy.**
`KL(ρ_t‖ρ*) ≤ β⁻¹ e^{−2αβt} (ℱ(ρ_0) − ℱ(ρ*))`. -/
@[blueprint "thm:mfld-convergence-kl"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:mfld-convergence-free-energy}, for
    all $t\ge0$,
    $\KL(\rho_t\|\rho^*)
    \le\frac1\beta e^{-2\alpha_*\beta t}\bigl(\calF(\rho_0)-\calF(\rho^*)\bigr)$.
    (The left inequality of Lemma~\ref{lem:entropy-sandwich}.) -/)]
theorem klDiv_le_exp_mul_of_isMFLDFlow (hlam : 0 < lam) (hβ : 0 < β) {α : ℝ} (hα : 0 < α)
    (hflow : IsMFLDFlow Φ P f lam β ν₀ ρ)
    (hlsi : ∀ t, 0 ≤ t → SatisfiesLSIKLParam (proximalGibbs Φ P f lam β ν₀ (ρ t)) α)
    (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
    {t : ℝ} (ht : 0 ≤ t) :
    (klDiv (ρ t) ρs).toReal ≤ 1 / β * (Real.exp (-(2 * α * β * t)) *
      (freeEnergy Φ P f lam β ν₀ (ρ 0) - freeEnergy Φ P f lam β ν₀ ρs)) := by
  obtain ⟨hprob, hdom⟩ := hflow.mem_domain t ht
  haveI := hprob
  obtain ⟨-, hleft, -⟩ := entropy_sandwich Φ P f ν₀ hlam hβ ρs hρs hmin (ρ t) hdom
  have h := freeEnergy_sub_le_exp_mul_of_isMFLDFlow Φ P f ν₀ hlam hβ hα hflow hlsi ρs hρs hmin ht
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hβ]
  linarith

/-- **Theorem `thm:mfld-convergence`, the realization.**
`‖F_{ρ_t} − F_{ρ*}‖² ≤ 2 e^{−2αβt} (ℱ(ρ_0) − ℱ(ρ*))`: the realization converges at the same rate
without the factor `1/β`. -/
@[blueprint "thm:mfld-convergence-realization"
  (statement := /-- Under the hypotheses of Theorem~\ref{thm:mfld-convergence-free-energy}, for
    all $t\ge0$,
    $\|F_{\rho_t}-F_{\rho^*}\|_{L^2(P_X)}^2
    \le2e^{-2\alpha_*\beta t}\bigl(\calF(\rho_0)-\calF(\rho^*)\bigr)$.
    (The strong convexity identity of Lemma~\ref{lem:minimizer-strong-convexity}.) -/)]
theorem norm_realizationLp_sub_sq_le_of_isMFLDFlow (hlam : 0 < lam) (hβ : 0 < β) {α : ℝ}
    (hα : 0 < α) (hflow : IsMFLDFlow Φ P f lam β ν₀ ρ)
    (hlsi : ∀ t, 0 ≤ t → SatisfiesLSIKLParam (proximalGibbs Φ P f lam β ν₀ (ρ t)) α)
    (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (hρs : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β ν₀,
      freeEnergy Φ P f lam β ν₀ ρs ≤ freeEnergy Φ P f lam β ν₀ ρ')
    {t : ℝ} (ht : 0 ≤ t) :
    ‖realizationLp Φ P (ρ t) - realizationLp Φ P ρs‖ ^ 2 ≤ 2 * (Real.exp (-(2 * α * β * t)) *
      (freeEnergy Φ P f lam β ν₀ (ρ 0) - freeEnergy Φ P f lam β ν₀ ρs)) := by
  obtain ⟨hprob, hdom⟩ := hflow.mem_domain t ht
  haveI := hprob
  obtain ⟨-, heq, -⟩ := freeEnergy_sub_eq Φ P f ν₀ hlam hβ ρs hρs hmin (ρ t) hdom
  have h := freeEnergy_sub_le_exp_mul_of_isMFLDFlow Φ P f ν₀ hlam hβ hα hflow hlsi ρs hρs hmin ht
  have hK : 0 ≤ β * (klDiv (ρ t) ρs).toReal := mul_nonneg hβ.le ENNReal.toReal_nonneg
  linarith

end Convergence

/-! ### Well-posedness under (A9) and the unconditional convergence -/

section Unconditional

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam lam_z β : ℝ} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [FiniteDimensional ℝ Z] [BorelSpace Z]

/-- **Theorems `thm:mfld-wellposed` and `thm:energy-identity`.** Under (A8) (Gaussian
confinement), a smooth feature with bounded derivatives ((A1)+(A3)) and (A9) on the initial law
(`ρ₀ ∈ 𝒟`, finite second moment of `z`, an exponential moment of `|a|`), the McKean–Vlasov SDE
of the MFLD has a (unique) solution on `[0, ∞)` whose flow of laws is an MFLD flow starting at
`ρ₀`: it satisfies (W1) and (W2), i.e. `IsMFLDFlow`. -/
@[blueprint "thm:mfld-wellposed"
  (statement := /-- Assume (A1), (A3), (A5), (A8), $f\in L^2(P_X)$ and (A9): $\rho_0\in\calD$,
    $\int|z|^2\dd\rho_0<\infty$ and $\int e^{c_0|a|}\dd\rho_0<\infty$ for some $c_0>0$. Then the
    MFLD has a solution on $[0,\infty)$ (unique in law), and its flow of laws $(\rho_t)_{t\ge0}$
    satisfies (W1) and (W2), i.e.\ it is an MFLD flow with $\rho_0$ as initial law. -/)]
theorem exists_isMFLDFlow (hΦ : Φ.SmoothBounded) (hlam : 0 < lam) (hβ : 0 < β)
    (hlam_z : 0 < lam_z) (ρ₀ : Measure (ℝ × Z))
    (hρ₀ : ρ₀ ∈ Domain lam β (gaussianHidden Z lam_z β))
    (hz : Integrable (fun θ : ℝ × Z => ‖θ.2‖ ^ 2) ρ₀)
    (hexp : ∃ c₀ > 0, Integrable (fun θ : ℝ × Z => Real.exp (c₀ * |θ.1|)) ρ₀) :
    ∃ ρ : ℝ → Measure (ℝ × Z), ρ 0 = ρ₀ ∧ IsMFLDFlow Φ P f lam β (gaussianHidden Z lam_z β) ρ := by
  -- TODO(thm:mfld-wellposed): stochastic calculus (strong solutions of SDEs with locally
  -- Lipschitz coefficients, Ornstein–Uhlenbeck representation and pathwise Grönwall, Girsanov's
  -- theorem, interior regularity of densities of linear Fokker–Planck equations) not in Mathlib
  sorry

/-- **Corollary `cor:mfld-unconditional`.** Under (A8), a smooth feature with bounded
derivatives which is `L`-Lipschitz in the hidden parameter, and (A9), the MFLD started at `ρ₀`
converges exponentially to the minimizer `ρ*` with rate `2 α_* β`, `α_* = α_*(ℱ(ρ₀))`:
`ℱ(ρ_t) − ℱ(ρ*) ≤ e^{−2α_*βt} (ℱ(ρ₀) − ℱ(ρ*))`, `KL(ρ_t‖ρ*) ≤ β⁻¹ e^{−2α_*βt} (…)` and
`‖F_{ρ_t} − F_{ρ*}‖² ≤ 2 e^{−2α_*βt} (…)`.  (The `W₂` bound of the paper is not formalized.) -/
@[blueprint "cor:mfld-unconditional"
  (statement := /-- Assume (A1), (A3), (A5), (A8), $f\in L^2(P_X)$ and (A9). Let $(\rho_t)_{t\ge0}$
    be the flow of laws of the solution of Theorem~\ref{thm:mfld-wellposed} and
    $\alpha_*:=\alpha_*(\calF(\rho_0))$. Then for all $t\ge0$
    \[
      \calF(\rho_t)-\calF(\rho^*)
      \le e^{-2\alpha_*\beta t}\bigl(\calF(\rho_0)-\calF(\rho^*)\bigr),\quad
      \KL(\rho_t\|\rho^*)
      \le\frac1\beta e^{-2\alpha_*\beta t}\bigl(\calF(\rho_0)-\calF(\rho^*)\bigr),
    \]
    \[
      \|F_{\rho_t}-F_{\rho^*}\|_{L^2(P_X)}^2
      \le2e^{-2\alpha_*\beta t}\bigl(\calF(\rho_0)-\calF(\rho^*)\bigr).
    \] -/)
  (proof := /-- Theorem~\ref{thm:mfld-wellposed} gives the MFLD flow; since
    $\calF(\rho_t)\le\calF(\rho_0)$ (Lemma~\ref{lem:mfld-flow-antitone}),
    Corollary~\ref{cor:uniform-lsi-sublevel} gives $\mathrm{LSI}(\alpha_*)$ for every
    $\hat\mu_{\rho_t}$ (the analysis maps are $C^1$ by Lemma~\ref{lem:analysis-contdiff}, the
    feature being smooth with bounded derivatives), hence its KL form
    (Lemma~\ref{lem:lsi-kl-form-param}), and
    Theorems~\ref{thm:mfld-convergence-free-energy}, \ref{thm:mfld-convergence-kl},
    \ref{thm:mfld-convergence-realization} apply. -/)]
theorem mfld_unconditional (hΦ : Φ.SmoothBounded) {L : ℝ} (hL : 0 ≤ L)
    (hΦL : ∀ x z z', |Φ z x - Φ z' x| ≤ L * dist z z') (hlam : 0 < lam) (hβ : 0 < β)
    (hlam_z : 0 < lam_z) (ρ₀ : Measure (ℝ × Z))
    (hρ₀ : ρ₀ ∈ Domain lam β (gaussianHidden Z lam_z β))
    (hz : Integrable (fun θ : ℝ × Z => ‖θ.2‖ ^ 2) ρ₀)
    (hexp : ∃ c₀ > 0, Integrable (fun θ : ℝ × Z => Real.exp (c₀ * |θ.1|)) ρ₀)
    (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
    (hρs : klDiv ρs (gibbsRef lam β (gaussianHidden Z lam_z β)) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β (gaussianHidden Z lam_z β),
      freeEnergy Φ P f lam β (gaussianHidden Z lam_z β) ρs ≤
        freeEnergy Φ P f lam β (gaussianHidden Z lam_z β) ρ') :
    ∃ ρ : ℝ → Measure (ℝ × Z), ρ 0 = ρ₀ ∧
      IsMFLDFlow Φ P f lam β (gaussianHidden Z lam_z β) ρ ∧
      ∀ t, 0 ≤ t →
        let ν₀ := gaussianHidden Z lam_z β
        let αs := alphaStar L lam lam_z β (freeEnergy Φ P f lam β ν₀ ρ₀)
        let Δ₀ := freeEnergy Φ P f lam β ν₀ ρ₀ - freeEnergy Φ P f lam β ν₀ ρs
        freeEnergy Φ P f lam β ν₀ (ρ t) - freeEnergy Φ P f lam β ν₀ ρs ≤
            Real.exp (-(2 * αs * β * t)) * Δ₀ ∧
          (klDiv (ρ t) ρs).toReal ≤ 1 / β * (Real.exp (-(2 * αs * β * t)) * Δ₀) ∧
          ‖realizationLp Φ P (ρ t) - realizationLp Φ P ρs‖ ^ 2 ≤
            2 * (Real.exp (-(2 * αs * β * t)) * Δ₀) := by
  obtain ⟨ρ, hρ0, hflow⟩ := exists_isMFLDFlow Φ P f hΦ hlam hβ hlam_z ρ₀ hρ₀ hz hexp
  refine ⟨ρ, hρ0, hflow, fun t ht => ?_⟩
  set ν₀ := gaussianHidden Z lam_z β with hν₀
  set αs := alphaStar L lam lam_z β (freeEnergy Φ P f lam β ν₀ ρ₀) with hαs
  have hαs_pos : 0 < αs := alphaStar_pos hL hlam hlam_z hβ _
  /-- Step 1: the uniform LSI in KL form along the flow, from `ℱ(ρ_t) ≤ ℱ(ρ_0)`; the analysis
  maps are `C¹` since the feature is smooth with bounded derivatives. -/
  have hlsi : ∀ u, 0 ≤ u → SatisfiesLSIKLParam (proximalGibbs Φ P f lam β ν₀ (ρ u)) αs := by
    intro u hu
    obtain ⟨hprob, hdom⟩ := hflow.mem_domain u hu
    haveI := hprob
    haveI : IsProbabilityMeasure (proximalGibbs Φ P f lam β ν₀ (ρ u)) :=
      isProbabilityMeasure_proximalGibbs Φ P f ν₀ hβ (ρ u)
    have hle : freeEnergy Φ P f lam β ν₀ (ρ u) ≤ freeEnergy Φ P f lam β ν₀ ρ₀ := by
      rw [← hρ0]
      exact IsMFLDFlow.freeEnergy_antitoneOn Φ P f ν₀ hflow (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hu) hu
    exact (satisfiesLSIParam_proximalGibbs_of_le Φ P f hlam hlam_z hβ hL hΦL
      (hΦ.contDiff_analysis_Lp P) _ (ρ u) hdom hle).satisfiesLSIKLParam hαs_pos
  /-- Step 2: the convergence theorem. -/
  have h1 := freeEnergy_sub_le_exp_mul_of_isMFLDFlow Φ P f ν₀ hlam hβ hαs_pos hflow hlsi ρs hρs
    hmin ht
  have h2 := klDiv_le_exp_mul_of_isMFLDFlow Φ P f ν₀ hlam hβ hαs_pos hflow hlsi ρs hρs hmin ht
  have h3 := norm_realizationLp_sub_sq_le_of_isMFLDFlow Φ P f ν₀ hlam hβ hαs_pos hflow hlsi ρs
    hρs hmin ht
  rw [hρ0] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Unconditional

end LeanTends2Ridgelet
