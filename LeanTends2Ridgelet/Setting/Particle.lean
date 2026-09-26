import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.Setting.Sample
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# The finite-particle Gibbs measure and free energy

Definitions for the static chaos of the `M`-particle Gibbs measure (the note
`notes-14-static-chaos`, Section 1).  With `Θ = ℝ × Z`, particles `θ = (θ_ℓ)_{ℓ < M} ∈ Θ^M`,
the empirical measure `ρ_θ = (1/M) ∑_ℓ δ_{θ_ℓ}` (`particleMeasure`) and the Gibbs reference
measure `μ_U = 𝒩(0, β/λ) ⊗ ν₀` (`gibbsRef`):

* the particle risk `J_L(θ) = L(ρ_θ)` (`particleRisk`);
* the `M`-particle Gibbs measure `π_M ∝ e^{−M L(ρ_θ)/β} μ_U^{⊗M}` (`particleGibbs`), which is
  the paper's `π_M ∝ e^{−M J(θ)/β} dθ`, `J(θ) = L(ρ_θ) + (1/M) ∑_ℓ U(θ_ℓ)`, because
  `μ_U^{⊗M} ∝ e^{−∑_ℓ U(θ_ℓ)/β} dθ`;
* the `M`-particle free energy `𝓕^M(μ) = M ∫ L(ρ_θ) μ(dθ) + β KL(μ‖μ_U^{⊗M})`
  (`particleFreeEnergy`), the paper's `𝓕^M` up to the dropped constant `−β log Z_{π_M}`;
* the product `ρ^{⊗M}` of a measure on `Θ` (`productMinimizer`, applied to the minimizer `ρ*`);
* the ergodicity hypothesis (E) of the note, as a predicate on a family of laws
  `t ↦ μ_t` on `Θ^M` (`IsErgodicToParticleGibbs`): convergence in total variation to `π_M` and
  a uniform bound on the mean squared amplitude;
* the empirical version for a sample `ω` (`sampleParticleGibbs`, the particle Gibbs measure of
  the empirical feature `Φ.sample x` for the uniform measure on `Fin N` and the target `y`),
  and the constant `C_g(Ymax, λ, β)` of the static chaos bound, uniform in the sample
  (`staticChaosConst`).

The theorems (the exact decomposition, static chaos, the test-function bound) are in
`LeanTends2Ridgelet.Dynamics.StaticChaos`; the third stage of the order of limits is in
`LeanTends2Ridgelet.RegularizationLimit.OrderOfLimitsStage3`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The particle risk `L(ρ_θ)`: the population risk of the empirical measure of the particles
`θ = (θ_ℓ)_{ℓ < M}`.  It is the finite-width objective `½‖F_θ − f‖²_{L²(P)}` of the paper. -/
@[blueprint "def:particle-risk"
  (statement := /-- For $\theta=(\theta_\ell)_{\ell=1}^M\in\Theta^M$ the \emph{particle risk} is
    $L(\rho_\theta)=\tfrac12\|F_{\rho_\theta}-f\|_{L^2(P_X)}^2$, where
    $\rho_\theta=\frac1M\sum_\ell\delta_{\theta_\ell}$ and
    $F_{\rho_\theta}(x)=\frac1M\sum_\ell a_\ell\varphi_{z_\ell}(x)$. -/)]
noncomputable def particleRisk (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) {M : ℕ}
    (θ : Fin M → ℝ × Z) : ℝ :=
  populationRisk Φ P f (particleMeasure θ)

/-- The `M`-particle Gibbs measure `π_M = Z_M⁻¹ e^{−M L(ρ_θ)/β} μ_U^{⊗M}(dθ)`, the invariant
measure of the `M`-particle noisy gradient descent.  Since `μ_U^{⊗M} ∝ e^{−∑_ℓ U(θ_ℓ)/β} dθ`
this is the paper's `π_M ∝ e^{−M J(θ)/β} dθ` with `J(θ) = L(ρ_θ) + (1/M) ∑_ℓ U(θ_ℓ)`. -/
@[blueprint "def:particle-gibbs"
  (statement := /-- The \emph{$M$-particle Gibbs measure} is
    $\pi_M(\dd\theta):=Z_M^{-1}e^{-ML(\rho_\theta)/\beta}\,\mu_U^{\otimes M}(\dd\theta)$,
    $Z_M:=\int e^{-ML(\rho_\theta)/\beta}\dd\mu_U^{\otimes M}$. Since
    $\mu_U^{\otimes M}\propto e^{-\sum_\ell U(\theta_\ell)/\beta}\dd\theta$, this is
    $\pi_M\propto e^{-MJ(\theta)/\beta}\dd\theta$ with $J(\theta)=L(\rho_\theta)+\frac1M\sum_\ell
    U(\theta_\ell)$, the invariant measure of the $M$-particle noisy gradient descent. -/)]
noncomputable def particleGibbs (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) (lam β : ℝ)
    (ν₀ : Measure Z) (M : ℕ) : Measure (Fin M → ℝ × Z) :=
  gibbs (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) β fun θ => M * particleRisk Φ P f θ

/-- The `M`-particle free energy `𝓕^M(μ) = M ∫ L(ρ_θ) μ(dθ) + β KL(μ‖μ_U^{⊗M})` of a law `μ`
on `Θ^M` (the constant `−β log Z_{π_M}` of the paper is dropped, as for `freeEnergy`). -/
@[blueprint "def:particle-free-energy"
  (statement := /-- For $\mu\in\calP(\Theta^M)$ the \emph{$M$-particle free energy} is
    $\calF^M(\mu):=M\int_{\Theta^M}L(\rho_\theta)\,\mu(\dd\theta)
    +\beta\,\KL(\mu\|\mu_U^{\otimes M})$ (the paper's $\calF^M$ up to the dropped constant
    $-\beta\log Z_{\pi_M}$). -/)]
noncomputable def particleFreeEnergy (Φ : Feature X Z) (P : Measure X) (f : X → ℝ)
    (lam β : ℝ) (ν₀ : Measure Z) (M : ℕ) (μ : Measure (Fin M → ℝ × Z)) : ℝ :=
  M * ∫ θ, particleRisk Φ P f θ ∂μ +
    β * (klDiv μ (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀)).toReal

/-- The product `ρ^{⊗M}` of a measure `ρ` on `Θ`, on `Θ^M`; applied to the minimizer `ρ*` of the
free energy it is the comparison measure of the static chaos theorem. -/
@[blueprint "def:product-minimizer"
  (statement := /-- For $\rho\in\calP(\Theta)$, $\rho^{\otimes M}\in\calP(\Theta^M)$ is the
    law of $M$ i.i.d. particles of law $\rho$; the comparison measure of static chaos is
    $\rho^{*\otimes M}$ for the minimizer $\rho^*$ of $\calF$. -/)]
noncomputable def productMinimizer (ρ : Measure (ℝ × Z)) (M : ℕ) : Measure (Fin M → ℝ × Z) :=
  Measure.pi fun _ : Fin M => ρ

/-- **Hypothesis (E) of the note (ergodicity at fixed `M`).**  A family of laws `t ↦ μ_t` on
`Θ^M` (the laws of the `M`-particle dynamics) is *ergodic to* the measure `π` if every `μ_t` is
a probability measure, `μ_t → π` in total variation as `t → ∞`, and the mean squared amplitude
`∫ (1/M) ∑_ℓ a_ℓ² dμ_t` is bounded uniformly in `t`.  For the `M`-particle noisy gradient
descent and `π = π_M` this is a standard ergodic theorem (Khasminskii; Meyn–Tweedie), not
formalized here. -/
@[blueprint "hyp:particle-ergodic"
  (statement := /-- \textbf{(E)} A family $(\mu_t)_{t\ge0}\subset\calP(\Theta^M)$ is
    \emph{ergodic to} $\pi\in\calP(\Theta^M)$ if $\|\mu_t-\pi\|_{\TV}\to0$ as $t\to\infty$ and
    $\sup_{t\ge0}\int\frac1M\sum_\ell a_\ell^2\,\mu_t(\dd\theta)<\infty$. For the laws of the
    $M$-particle noisy gradient descent and $\pi=\pi_M$ the first property is the ergodic theorem
    for non-degenerate Langevin diffusions with an invariant probability measure and the second
    is the moment bound of the particle system. -/)]
def IsErgodicToParticleGibbs {M : ℕ} (μt : ℝ → Measure (Fin M → ℝ × Z))
    (π : Measure (Fin M → ℝ × Z)) : Prop :=
  (∀ t, IsProbabilityMeasure (μt t)) ∧
    Tendsto (fun t => tvDist (μt t) π) atTop (𝓝 0) ∧
    ∃ C : ℝ, ∀ t, Integrable (fun θ : Fin M → ℝ × Z => ∑ ℓ, (θ ℓ).1 ^ 2) (μt t) ∧
      ∫ θ, (1 / M : ℝ) * ∑ ℓ, (θ ℓ).1 ^ 2 ∂μt t ≤ C


/-- The product reference measure `μ_U^{⊗M}` is a probability measure. -/
instance isProbabilityMeasure_pi_gibbsRef (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {M : ℕ}
    (lam β : ℝ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin M => gibbsRef lam β ν₀) := by
  haveI : IsProbabilityMeasure (gibbsRef lam β ν₀) := by
    unfold gibbsRef
    infer_instance
  infer_instance

/-! ### The empirical particle Gibbs measure and the uniform constant -/

/-- The `M`-particle Gibbs measure of the empirical problem for the sample `ω`: the particle
Gibbs measure of the empirical feature `Φ.sample x` for the uniform measure on `Fin N` and the
target `y`, `π_M ∝ e^{−M L_N(ρ_θ)/β} μ_U^{⊗M}` (the paper's `π_M` with `J = J_N`). -/
@[blueprint "def:sample-particle-gibbs"
  (statement := /-- For a sample $\omega=(x_i,y_i)_{i=1}^N$ the \emph{empirical $M$-particle
    Gibbs measure} is $\pi_M(\dd\theta)\propto e^{-ML_N(\rho_\theta)/\beta}\mu_U^{\otimes M}
    (\dd\theta)$, the invariant measure of the $M$-particle empirical noisy gradient descent
    ($J=J_N$); it is the particle Gibbs measure of the empirical feature for the uniform
    measure on $\{1,\dots,N\}$ and the target $y$ (Lemma~\ref{lem:sample-dictionary-free-energy}).
    -/)]
noncomputable def sampleParticleGibbs (Φ : Feature X Z) {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ)
    (lam β : ℝ) (ν₀ : Measure Z) (M : ℕ) : Measure (Fin M → ℝ × Z) :=
  particleGibbs (Φ.sample fun i => (ω i).1) (uniformFin N) (fun i => (ω i).2) lam β ν₀ M

open Real in
/-- The constant `C^N_g` of `thm:static-chaos-order` in the empirical version, bounded
uniformly in the sample: with `‖g‖_∞ ≤ C` and labels in `[−Ymax, Ymax]`,
`C^N_g ≤ (Ymax²/λ² + β/λ)/(2β) + log 2 + 4 exp(2C(Ymax/λ + √(2β/(πλ)))) exp((2C + Ymax/β)²(β/λ)/2)`
(`A_N ≤ Ymax²/λ² + β/λ` by `lem:empirical-gibbs`(c), and the bound on `K^N_g` of
`cor:static-chaos-test-function-constant` with `‖f‖ → Ymax`). -/
@[blueprint "def:static-chaos-const-sample"
  (statement := /-- $C_g(\Ymax,\lambda,\beta):=\frac1{2\beta}\Bigl(\frac{\Ymax^2}{\lambda^2}
    +\frac\beta\lambda\Bigr)+\log2+4\exp\Bigl(2C\Bigl(\frac{\Ymax}\lambda
    +\sqrt{\frac{2\beta}{\pi\lambda}}\Bigr)\Bigr)\exp\Bigl(\frac\beta{2\lambda}
    \bigl(2C+\frac{\Ymax}\beta\bigr)^2\Bigr)$, a bound on the constant $C^N_g$ of
    Theorem~\ref{thm:static-chaos-order} that depends on the sample only through $\Ymax$
    ($A_N\le\Ymax^2/\lambda^2+\beta/\lambda$, and \eqref{eq:static-chaos-Kg-bound} with
    $\|f\|\to\Ymax$). -/)]
noncomputable def staticChaosConst (C Ymax lam β : ℝ) : ℝ :=
  (Ymax ^ 2 / lam ^ 2 + β / lam) / (2 * β) + Real.log 2 +
    4 * Real.exp (2 * (C * (Ymax / lam + √(2 * β / (π * lam))))) *
      Real.exp ((2 * C + Ymax / β) ^ 2 * (β / lam) / 2)

theorem staticChaosConst_nonneg {C Ymax lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    0 ≤ staticChaosConst C Ymax lam β := by
  unfold staticChaosConst
  positivity

end LeanTends2Ridgelet
