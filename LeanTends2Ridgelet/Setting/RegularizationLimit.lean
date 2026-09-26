import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.SignedSynthesis
import LeanTends2Ridgelet.Setting.Operators
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.Setting.Lp
import LeanTends2Ridgelet.Setting.SampleThreshold

/-!
# Setting of the regularization limit

The definitions of Section 6 of the paper (the regularization limit `λ → 0`, `κ = λ/β → 0`,
its order of limits, and the zero-temperature problem), separated from the theorems of
`RegularizationLimit/*` so that the paper's statements can be written by importing definitions
only:

* the representability assumption (R), `f ∈ ran S_{ν₀}` (`Representable`), and the canonical
  (minimum-norm) ridgelet transform `u₀† = S_{ν₀}† f` (`canonicalRidgelet`), the orthogonal
  projection of any representer onto `(ker S_{ν₀})ᗮ` (`RegularizationLimit/Representer`);
* the measures with Gaussian conditional laws `ρ_{ν,u} = ν(dz) ⊗ 𝒩(u(z), β/λ)(da)`
  (`gaussianConditional`), the competitors of the energy comparison
  (`RegularizationLimit/Energy`);
* the everywhere-defined conditional mean amplitude `m_ρ = −s_ρ/λ` of a particle measure, as a
  function (`meanAmpFun`) and as an element of `L²(ν)` (`meanAmpLp`), the normalizing constant
  `Z̃ = ∫ e^{κ m_ρ²/2} dν₀` (`hiddenPartition`) and the density `w = e^{κ m_ρ²/2}/Z̃` of the
  hidden marginal of the minimizer (`hiddenDensity`) (`RegularizationLimit/Energy`,
  `RegularizationLimit/Convergence`);
* the schedules `(λ_n, β_n) → 0`, `κ_n → 0` with minimizers `ρ_n^*` along which the
  convergence to `u₀†` is proved (`MinimizerSchedule`, `RegularizationLimit/Convergence`);
* the explicit rate `coeffRate` of the sample stage of the order of limits
  (`RegularizationLimit/OrderOfLimits`);
* the zero-temperature problem: the class `𝒫₂` of particle measures with finite second
  amplitude moment (`P₂`), the lift `ρ̄` of a signed measure (`polarLift`), the minimizer of the
  amplitude energy at fixed coefficient measure (`amplitudeMinimizer`), the functional
  `ℰ₀(ρ) = L(ρ) + (λ/2) ∫ a² dρ` of the `β = 0` problem (`zeroTempEnergy`) and its
  total-variation regularized counterpart `ℰ_TV(γ) = L(γ) + (λ/2) ‖γ‖²_ℳ` (`tvEnergy`)
  (`RegularizationLimit/TVReduction`).

In the project the reference law `ν₀` is a primitive probability measure (the paper writes
`ν₀ ∝ e^{−V/β} dz`), so the convention (eq:convention-V1) of the paper, "keep `ν₀` fixed while
`(λ, β)` vary", is automatic: `ν₀` never depends on `(λ, β)`.

The imports of `Structure/GibbsMinimizer` (for the amplitude kernel `ampKernel`, the residual
`residualLp` and the `L²` membership of `−S* r/λ`) and of `SampleThreshold/Main` (for the rate
constants of `coeffRate`) are to be replaced by the corresponding `Setting` modules once those
definitions live there.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

section Representability

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **Assumption (R), representability.** `f ∈ ran S_{ν₀}`: there is `u₀ ∈ L²(ν₀)` with
`S_{ν₀} u₀ = f` in `L²(P)`; such a `u₀` is a *representer* of `f`. -/
@[blueprint "def:representability"
  (statement := /-- \textbf{(R)} $f\in\ran S_{\nu_0}$, that is, there is $u_0\in L^2(\nu_0)$ with
    $f=S_{\nu_0}u_0=\int_Zu_0(z)\varphi_z\,\nu_0(\dd z)$ in $L^2(P_X)$. Such a $u_0$ is called a
    \emph{representer} of $f$ (with respect to $\nu_0$). -/)]
def Representable (f : Lp ℝ 2 P) : Prop :=
  f ∈ (synthesis Φ P ν₀).range

/-- Unfolding (R): `f` is representable if and only if it has a representer. -/
theorem representable_iff (f : Lp ℝ 2 P) :
    Representable Φ P ν₀ f ↔ ∃ u : Lp ℝ 2 ν₀, synthesis Φ P ν₀ u = f :=
  LinearMap.mem_range

/-- The kernel of the synthesis operator is a closed subspace of the Hilbert space `L²(ν₀)`,
hence complete; this provides the orthogonal projection onto `ker S_{ν₀}` and `(ker S_{ν₀})ᗮ`. -/
instance completeSpace_ker_synthesis : CompleteSpace ((synthesis Φ P ν₀).ker) :=
  (synthesis Φ P ν₀).isClosed_ker.completeSpace_coe

open scoped Classical in
/-- **The canonical (minimum-norm) ridgelet transform** `u₀† = S_{ν₀}† f`: the orthogonal
projection onto `(ker S_{ν₀})ᗮ` of a representer of `f` (chosen with `Classical.choose`; the
result does not depend on the choice, `canonicalRidgelet_eq`), and `0` if `f` is not
representable. -/
@[blueprint "def:canonical-ridgelet"
  (statement := /-- Under (R), the \emph{canonical (minimum-norm) ridgelet transform} of $f$ with
    respect to $\nu_0$ is $u_0^\dagger:=S_{\nu_0}^\dagger f:=P_{(\ker S_{\nu_0})^\perp}u_0$, the
    orthogonal projection onto $(\ker S_{\nu_0})^\perp$ of any representer $u_0$ of $f$
    (Lemma~\ref{lem:minimum-norm-representer-projection}: it does not depend on $u_0$). Even if
    $\ran S_{\nu_0}$ is not closed, $S_{\nu_0}^\dagger f$ is defined in this sense as long as
    $f\in\ran S_{\nu_0}$. (In Lean, $u_0^\dagger:=0$ when $f\notin\ran S_{\nu_0}$.) -/)]
noncomputable def canonicalRidgelet (f : Lp ℝ 2 P) : Lp ℝ 2 ν₀ :=
  if h : Representable Φ P ν₀ f then
    ((synthesis Φ P ν₀).ker)ᗮ.starProjection (Classical.choose (LinearMap.mem_range.mp h))
  else 0

end Representability

/-! ### Measures with Gaussian conditional laws -/

/-- The measure `ρ_{ν,u} = ν(dz) ⊗ 𝒩(u(z), β/λ)(da)` on `Θ = ℝ × Z` with hidden marginal `ν` and
Gaussian conditional amplitude laws of mean `u(z)` and variance `σ² = β/λ` (the amplitude
kernel `ampKernel lam β (−λ u)` of `thm:m1`).  The competitor of the paper is
`ρ̃_u = ρ_{ν₀,u}`. -/
@[blueprint "def:gaussian-conditional"
  (statement := /-- For $\nu\in\calP(Z)$, $u\colon Z\to\R$ measurable and $\sigma^2:=\beta/\lambda$
    put $\rho_{\nu,u}:=\nu(\dd z)\otimes\calN(u(z),\sigma^2)(\dd a)$, a probability measure on
    $\Theta$ with hidden marginal $\nu$ and conditional mean amplitude $u$. The
    \emph{competitor} of the paper is $\tilde\rho_u:=\rho_{\nu_0,u}$ for $u\in L^2(\nu_0)$. -/)]
noncomputable def gaussianConditional (lam β : ℝ) (ν : Measure Z) (u : Z → ℝ) :
    Measure (ℝ × Z) :=
  (ν ⊗ₘ ampKernel lam β fun z => -lam * u z).map Prod.swap

/-! ### The conditional mean amplitude and the density of the hidden marginal -/

section MeanAmplitude

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- The everywhere-defined version `−s_ρ/λ` of the conditional mean amplitude of `ρ`
(`s_ρ = S* r_ρ`, `thm:m1` (b)) as an element of `L²(ν)`, for any finite measure `ν` on `Z`
(used with `ν = ν*` and `ν = ν₀`). -/
@[blueprint "def:mean-amplitude-lp"
  (statement := /-- For $\rho$ with $\int|a|\dd\rho<\infty$, $\lambda>0$ and a finite measure
    $\nu$ on $Z$, the bounded measurable function $-s_\rho/\lambda=-\lambda^{-1}S^*r_\rho$ is an
    element of $L^2(\nu)$; for $\nu=\nu^*$ it is $m_{\rho^*}$
    (Theorem~\ref{thm:m1-conditional-mean}). -/)]
noncomputable def meanAmpLp (lam : ℝ) (ν : Measure Z) [IsFiniteMeasure ν]
    (ρ : Measure (ℝ × Z)) : Lp ℝ 2 ν :=
  (memLp_neg_analysis_div Φ P ν (residualLp Φ P f ρ)).toLp
    fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam

/-- The normalizing constant `Z̃ = Z*/Z₀ = ∫ e^{κ m_ρ²/2} dν₀` of `thm:m4-energy` (d), with
`m_ρ = −s_ρ/λ` and `κ = λ/β`. -/
@[blueprint "def:hidden-partition"
  (statement := /-- $\tilde Z:=\int_Z\exp\bigl(\tfrac\kappa2m^{*}(z)^2\bigr)\nu_0(\dd z)
    =\int_Z\exp\bigl(\tfrac{s^*(z)^2}{2\lambda\beta}\bigr)\nu_0(\dd z)=Z_*/Z_0$ in the notation
    of Theorem~\ref{thm:m1-hidden-marginal}. -/)]
noncomputable def hiddenPartition (lam β : ℝ) (ρ : Measure (ℝ × Z)) : ℝ :=
  ∫ z, Real.exp (lam / β / 2 * (-analysis Φ P (residualLp Φ P f ρ) z / lam) ^ 2) ∂ν₀

/-- The everywhere-defined conditional mean amplitude `m_ρ = −s_ρ/λ`, `s_ρ = S* r_ρ`, as a
function on `Z` (`thm:m1` (b)); `meanAmpLp` is its class in `L²(ν)`. -/
@[blueprint "def:mean-amplitude-fun"
  (statement := /-- For $\rho$ with $\int|a|\dd\rho<\infty$ and $\lambda>0$,
    $m_\rho:=-s_\rho/\lambda=-\lambda^{-1}S^*r_\rho\colon Z\to\R$, a bounded measurable
    function; for the minimizer $\rho^*$ it is the conditional mean amplitude
    (Theorem~\ref{thm:m1-conditional-mean}). -/)]
noncomputable def meanAmpFun (lam : ℝ) (ρ : Measure (ℝ × Z)) : Z → ℝ :=
  fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam

/-- The density `w = dν*/dν₀ = e^{κ m*²/2}/Z̃` of the hidden marginal of the minimizer with
respect to the reference measure (`thm:m4-energy` (d), eq. (density-wn) of the paper). -/
@[blueprint "def:hidden-density"
  (statement := /-- $w:=\frac{\dd\nu^*}{\dd\nu_0}=\frac{Z_0}{Z_*}\exp\bigl(\frac\kappa2m^{*2}\bigr)
    =\tilde Z^{-1}\exp\bigl(\frac\kappa2m^{*2}\bigr)$ with $\kappa=\lambda/\beta$
    (Theorem~\ref{thm:m4-energy-normalizing}). -/)]
noncomputable def hiddenDensity (lam β : ℝ) (ρ : Measure (ℝ × Z)) : Z → ℝ :=
  fun z => Real.exp (lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2) /
    hiddenPartition Φ P f ν₀ lam β ρ

variable {lam β : ℝ}

theorem measurable_meanAmpFun (ρ : Measure (ℝ × Z)) : Measurable (meanAmpFun Φ P f lam ρ) :=
  (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable).neg.div_const lam

omit [IsProbabilityMeasure ν₀] in
theorem measurable_hiddenDensity (ρ : Measure (ℝ × Z)) :
    Measurable (hiddenDensity Φ P f ν₀ lam β ρ) :=
  (((measurable_meanAmpFun Φ P f ρ).pow_const 2).const_mul _).exp.div_const _

end MeanAmplitude

/-! ### The regularization limit along a schedule -/

section Schedule

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **The setting of the regularization limit.** A schedule `(λ_n, β_n)` with `λ_n → 0` and
`κ_n = λ_n/β_n → 0`, minimizers `ρ_n^*` of the free energy for `(λ_n, β_n)` (probability
measures in the domain `𝒟`), and the representability assumption (R) for the target `f`. -/
@[blueprint "def:m4-schedule"
  (statement := /-- Assume (A1), (A3), (A5), $f\in L^2(P_X)$, (R) and the convention
    \eqref{eq:convention-V1} ($\nu_0$ fixed). Let $(\lambda_n,\beta_n)_{n\ge1}$ satisfy
    $\lambda_n\to0$ and $\kappa_n:=\lambda_n/\beta_n\to0$, and let $\rho_n^*$ be the minimizer
    of $\calF$ for $(\lambda_n,\beta_n)$; write $\nu_n^*:=\nu_{\rho_n^*}$, $m_n^*:=m_{\rho_n^*}$,
    $\gamma_n:=\Pi\rho_n^*=m_n^*\nu_n^*$ and $\gamma_\infty:=u_0^\dagger\nu_0$. -/)]
structure MinimizerSchedule (lam β : ℕ → ℝ) (ρ : ℕ → Measure (ℝ × Z))
    [∀ n, IsProbabilityMeasure (ρ n)] : Prop where
  /-- `λ_n > 0`. -/
  lam_pos : ∀ n, 0 < lam n
  /-- `β_n > 0`. -/
  β_pos : ∀ n, 0 < β n
  /-- `λ_n → 0`. -/
  lam_tendsto : Tendsto lam atTop (𝓝 0)
  /-- `κ_n = λ_n/β_n → 0`. -/
  κ_tendsto : Tendsto (fun n => lam n / β n) atTop (𝓝 0)
  /-- Each `ρ_n^* ∈ 𝒟`. -/
  kl : ∀ n, klDiv (ρ n) (gibbsRef (lam n) (β n) ν₀) ≠ ⊤
  /-- Each `ρ_n^*` minimizes the free energy for `(λ_n, β_n)` on `𝒟`. -/
  min : ∀ n, ∀ ρ' ∈ Domain (lam n) (β n) ν₀,
    freeEnergy Φ P f (lam n) (β n) ν₀ (ρ n) ≤ freeEnergy Φ P f (lam n) (β n) ν₀ ρ'
  /-- The target is representable, (R). -/
  rep : Representable Φ P ν₀ f

end Schedule

/-! ### The rate of the sample stage of the order of limits -/

/-- The explicit rate of `cor:m3-convergence` (d), (e) for the coefficient measures:
`(1/(2λ))[√(2D(δ/2)/√N) + D'(δ)/√N] + (Ymax/λ)√(D(δ/2)/(2β√N))`, with `B = Ymax/λ + √(2β/(πλ))`,
`D` the rate constant `rateConst` and `D'` the rate constant `residualRateConst`. It is
`O(β^{−1/2} N^{−1/4})` for fixed `(λ, β, δ, m, Ymax)`. -/
@[blueprint "def:coefficient-rate"
  (statement := /-- $r_N:=\frac1{2\lambda}\Bigl[\sqrt{2D(\delta/2)/\sqrt N}
    +D'(\delta)/\sqrt N\Bigr]+\frac{\Ymax}\lambda\sqrt{\frac{D(\delta/2)}{2\beta\sqrt N}}$, the
    bound of Corollary~\ref{cor:m3-convergence-coefficient} with $\Delta_N\le D(\delta/2)/\sqrt N$
    and $\Delta_N'\le D'(\delta)/\sqrt N$ (Corollary~\ref{cor:m3-convergence-rate}); $r_N\to0$
    as $N\to\infty$. -/)]
noncomputable def coeffRate (C Ymax lam β : ℝ) (m : ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  1 / (2 * lam) * (√(2 * (rateConst C (momentBound lam β Ymax) Ymax m (δ / 2) / √N)) +
      residualRateConst C (momentBound lam β Ymax) Ymax m δ / √N) +
    Ymax / lam * √(rateConst C (momentBound lam β Ymax) Ymax m (δ / 2) / √N / (2 * β))

/-! ### The zero-temperature problem: `𝒫₂`, the lift of a signed measure -/

/-- The class `𝒫₂ = {ρ ∈ 𝒫(Θ) : ∫ a² dρ < ∞}` of probability measures on `Θ = ℝ × Z` with
finite second amplitude moment. -/
@[blueprint "def:P2"
  (statement := /-- $\calP_2:=\bigl\{\rho\in\calP(\Theta):\int a^2\dd\rho<\infty\bigr\}$. -/)]
def P₂ (Z : Type*) [MeasurableSpace Z] : Set (Measure (ℝ × Z)) :=
  {ρ | IsProbabilityMeasure ρ ∧ Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ}

/-! #### The lift `ρ̄` of a signed measure -/

/-- The lift `ρ̄ = c⁻¹ (γ⁺ ⊗ δ_c + γ⁻ ⊗ δ_{−c})` of a nonzero signed measure `γ`, with
`c = ‖γ‖_ℳ`: the law of `(c ϑ(z), z)` under `|γ|/c`, where `ϑ = dγ/d|γ| = ±1` is the polar
density (equal to `1` on the support of `γ⁺` and to `−1` on the support of `γ⁻`).  (For `γ = 0`
this is the zero measure; the case is treated separately in `amplitudeMinimizer`.) -/
@[blueprint "def:polar-lift"
  (statement := /-- For $\gamma\ne0$ with $c:=\|\gamma\|_\calM$ and Jordan decomposition
    $\gamma=\gamma^+-\gamma^-$, the lift
    $\bar\rho:=c^{-1}\bigl(\gamma^+(\dd z)\otimes\delta_{c}(\dd a)+
    \gamma^-(\dd z)\otimes\delta_{-c}(\dd a)\bigr)$ is the measure
    $\frac{|\gamma|(\dd z)}{c}\otimes\delta_{c\vartheta(z)}(\dd a)$ of
    \eqref{eq:amplitude-minimizer}, with $\vartheta=\dd\gamma/\dd|\gamma|\in\{\pm1\}$. -/)]
noncomputable def polarLift (γ : SignedMeasure Z) : Measure (ℝ × Z) :=
  (ENNReal.ofReal γ.massNorm)⁻¹ •
    (γ.toJordanDecomposition.posPart.map (fun z => (γ.massNorm, z)) +
      γ.toJordanDecomposition.negPart.map (fun z => (-γ.massNorm, z)))

open scoped Classical in
/-- **Eq. (amplitude-minimizer).** The minimizer `ρ̄` of the amplitude energy at fixed coefficient
measure `γ`: the lift `polarLift γ` for `γ ≠ 0`, and `δ_0 ⊗ ν` for `γ = 0`. -/
@[blueprint "eq:amplitude-minimizer"
  (statement := /-- For $\gamma\ne0$, $\bar\rho(\dd a\dd z):=\frac{|\gamma|(\dd z)}{c}\otimes
    \delta_{c\,\vartheta(z)}(\dd a)$ with $c=\|\gamma\|_\calM$ and
    $\vartheta=\dd\gamma/\dd|\gamma|\in\{\pm1\}$; for $\gamma=0$, $\bar\rho:=\delta_0\otimes\nu$
    with an arbitrary $\nu\in\calP(Z)$. -/)]
noncomputable def amplitudeMinimizer (ν : Measure Z) (γ : SignedMeasure Z) : Measure (ℝ × Z) :=
  if γ = 0 then (Measure.dirac (0 : ℝ)).prod ν else polarLift γ

/-! ### The zero-temperature problem and its total-variation reduction -/

section ZeroTemperature

variable (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) (lam : ℝ)

/-- The functional of the `β = 0` problem, `L(ρ) + (λ/2) ∫ a² dρ`. -/
@[blueprint "def:zero-temperature-energy"
  (statement := /-- The functional of the $\beta=0$ problem \eqref{eq:zero-temperature-problem}
    is $\calE_0(\rho):=L(\rho)+\frac\lambda2\int a^2\dd\rho$ on $\calP_2$. -/)]
noncomputable def zeroTempEnergy (ρ : Measure (ℝ × Z)) : ℝ :=
  populationRisk Φ P f ρ + lam / 2 * ∫ θ, θ.1 ^ 2 ∂ρ

/-- The total-variation regularized functional `L(γ) + (λ/2) ‖γ‖²_ℳ` on signed measures. -/
@[blueprint "def:tv-energy"
  (statement := /-- The total-variation regularized functional on $\calM(Z)$ is
    $\calE_{TV}(\gamma):=L(\gamma)+\frac\lambda2\|\gamma\|^2_\calM$. -/)]
noncomputable def tvEnergy (γ : SignedMeasure Z) : ℝ :=
  signedRisk Φ P f γ + lam / 2 * γ.massNorm ^ 2

end ZeroTemperature

end LeanTends2Ridgelet
