import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Measures

/-!
# Risks, Gibbs reference measure, domain and free energy

Section 2 (Notation) of the paper: the population risk `L(ρ) = ½‖F_ρ − f‖²_{L²(P)}`
(`populationRisk`), the empirical risk `L_N(ρ)` (`empiricalRisk`), the Gibbs reference measure
`μ_U = N(0, β/λ) ⊗ ν₀` (`gibbsRef`), the domain `𝒟 = {ρ ∈ 𝒫(Θ) : KL(ρ‖μ_U) < ∞}` (`Domain`),
the free energy `ℱ(ρ) = L(ρ) + β KL(ρ‖μ_U)` (`freeEnergy`) and its empirical version
(`empiricalFreeEnergy`), the Gibbs measure `μ̂_W ∝ e^{−W/β} μ` relative to a reference
measure `μ` (`gibbs`), the instances `isProbabilityMeasure_gibbsRef` and `sfinite_gibbs`, and
the conditional amplitude kernel `κ_s(z) = 𝒩(−s(z)/λ, β/λ)` of a measurable `s : Z → ℝ`
(`ampKernel`, Section 3).

Design decisions (recorded in `ToDraft.md`):

* the reference hidden law `ν₀` is a primitive object (the paper defines it from a potential
  `V` and Lebesgue measure as `ν₀ ∝ e^{−V/β} dz`);
* the additive constant `−β log Z_U` of the paper's free energy is dropped: it does not affect
  minimizers or differences;
* the Kullback–Leibler divergence is Mathlib's `InformationTheory.klDiv : ℝ≥0∞`, and the free
  energy uses its `toReal` (which is `0` outside the domain).
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The population risk `L(ρ) = ½ ∫ (F_ρ(x) − f(x))² P(dx)` of the particle measure `ρ` for the
regression function `f`.  (The Bochner integral is `0` when the integrand is not
integrable.) -/
@[blueprint "def:population-risk"
  (statement := /-- For $f\in L^2(P_X)$ the \emph{population risk} of $\rho\in\calP(\Theta)$ is
    $L(\rho):=\tfrac12\|F_\rho-f\|_{L^2(P_X)}^2=\tfrac12\int_{\calX}(F_\rho(x)-f(x))^2\,P_X(\dd x)$,
    with residual $r_\rho:=F_\rho-f$. -/)]
noncomputable def populationRisk (Φ : Feature X Z) (P : Measure X) (f : X → ℝ)
    (ρ : Measure (ℝ × Z)) : ℝ :=
  (1 / 2) * ∫ x, (realization Φ ρ x - f x) ^ 2 ∂P

/-- The empirical risk `L_N(ρ) = (1/2N) ∑ᵢ (F_ρ(xᵢ) − yᵢ)²` on the sample `(xᵢ, yᵢ)`. -/
@[blueprint "def:empirical-risk"
  (statement := /-- For a sample $(x_i,y_i)_{i=1}^N$ the \emph{empirical risk} of
    $\rho\in\calP(\Theta)$ is
    $L_N(\rho):=\frac1{2N}\sum_{i=1}^N\bigl(F_\rho(x_i)-y_i\bigr)^2$. -/)]
noncomputable def empiricalRisk (Φ : Feature X Z) {N : ℕ} (x : Fin N → X) (y : Fin N → ℝ)
    (ρ : Measure (ℝ × Z)) : ℝ :=
  (1 / (2 * N)) * ∑ i, (realization Φ ρ (x i) - y i) ^ 2

/-- The Gibbs reference measure `μ_U = N(0, β/λ)(da) ⊗ ν₀(dz)` on `Θ = ℝ × Z`, for the
amplitude regularization `λ`, the temperature `β` and the reference hidden law `ν₀`.  In the
paper `ν₀ ∝ e^{−V/β} dz`; here it is a primitive measure. -/
@[blueprint "def:gibbs-reference"
  (statement := /-- Let $\lambda,\beta>0$ and $\nu_0\in\calP(Z)$ (in the paper
    $\nu_0(\dd z)=Z_0^{-1}e^{-V(z)/\beta}\dd z$). With $U(\theta)=\frac\lambda2a^2+V(z)$ the
    \emph{Gibbs reference measure} is
    $\mu_U(\dd\theta):=Z_U^{-1}e^{-U(\theta)/\beta}\dd\theta
    =\calN(0,\beta/\lambda)(\dd a)\otimes\nu_0(\dd z)$. -/)]
noncomputable def gibbsRef (lam β : ℝ) (ν₀ : Measure Z) : Measure (ℝ × Z) :=
  (gaussianReal 0 (β / lam).toNNReal).prod ν₀

/-- The domain `𝒟 = {ρ ∈ 𝒫(Θ) : KL(ρ‖μ_U) < ∞}` of the free energy. -/
@[blueprint "def:domain"
  (statement := /-- The \emph{domain} of the free energy is
    $\calD:=\{\rho\in\calP(\Theta):\KL(\rho\|\mu_U)<\infty\}$. Elements of $\calD$ are not
    required to satisfy $\int V\dd\rho<\infty$. -/)]
def Domain (lam β : ℝ) (ν₀ : Measure Z) : Set (Measure (ℝ × Z)) :=
  {ρ | IsProbabilityMeasure ρ ∧ klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤}

/-- The free energy `ℱ(ρ) = L(ρ) + β KL(ρ‖μ_U)`.  The additive constant `−β log Z_U` of the
paper is dropped (it does not affect minimizers or differences of free energies); outside the
domain, where `KL = ∞`, the `toReal` is `0` and the value is meaningless. -/
@[blueprint "def:free-energy"
  (statement := /-- The \emph{free energy} on $\calD$ is
    $\calF(\rho):=L(\rho)+\beta\,\KL(\rho\|\mu_U)$ (the paper's definition contains the
    additional constant $-\beta\log Z_U$, which is dropped here). By
    Lemma~\ref{lem:gibbs-variational}, whenever $\int U\dd\rho<\infty$ one has
    $\calF(\rho)=L(\rho)+\int U\dd\rho+\beta\Ent(\rho)-\beta\log Z_U$. -/)]
noncomputable def freeEnergy (Φ : Feature X Z) (P : Measure X) (f : X → ℝ) (lam β : ℝ)
    (ν₀ : Measure Z) (ρ : Measure (ℝ × Z)) : ℝ :=
  populationRisk Φ P f ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal

/-- The empirical free energy `ℱ_N(ρ) = L_N(ρ) + β KL(ρ‖μ_U)` (constant `−β log Z_U`
dropped, as in `freeEnergy`). -/
@[blueprint "def:empirical-free-energy"
  (statement := /-- The \emph{empirical free energy} $\calF_N$ is obtained from $\calF$ by
    replacing $L$ with $L_N$: $\calF_N(\rho):=L_N(\rho)+\beta\,\KL(\rho\|\mu_U)$. -/)]
noncomputable def empiricalFreeEnergy (Φ : Feature X Z) {N : ℕ} (x : Fin N → X)
    (y : Fin N → ℝ) (lam β : ℝ) (ν₀ : Measure Z) (ρ : Measure (ℝ × Z)) : ℝ :=
  empiricalRisk Φ x y ρ + β * (klDiv ρ (gibbsRef lam β ν₀)).toReal

/-- The Gibbs measure `μ̂_W = Z_W⁻¹ e^{−W/β} μ` of the potential `W` at temperature `β`,
relative to the reference measure `μ` (the paper's `μ̂_W` has `μ` = Lebesgue measure).  When the
normalizing constant `Z_W = ∫ e^{−W/β} dμ` is `0` or `∞` the scalar `Z_W⁻¹` is `∞` or `0`. -/
@[blueprint "def:gibbs-measure"
  (statement := /-- For a reference measure $\mu$ on $\Theta$, a potential $W\colon\Theta\to\R$
    and $\beta>0$ with $Z_W:=\int e^{-W/\beta}\dd\mu<\infty$, the \emph{Gibbs measure} is
    $\hat\mu_W(\dd\theta):=Z_W^{-1}e^{-W(\theta)/\beta}\,\mu(\dd\theta)$. (The paper takes
    $\mu$ to be Lebesgue measure on $\Theta=\R\times Z$.) -/)]
noncomputable def gibbs {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (β : ℝ) (W : Θ → ℝ) :
    Measure Θ :=
  (∫⁻ θ, ENNReal.ofReal (Real.exp (-W θ / β)) ∂μ)⁻¹ •
    μ.withDensity fun θ => ENNReal.ofReal (Real.exp (-W θ / β))

/-! ### Instances -/

/-- The Gibbs reference measure `μ_U = 𝒩(0, β/λ) ⊗ ν₀` is a probability measure. -/
@[blueprint "lem:gibbs-reference-probability"
  (statement := /-- For $\nu_0\in\calP(Z)$ the Gibbs reference measure
    $\mu_U=\calN(0,\beta/\lambda)\otimes\nu_0$ is a probability measure on $\Theta$. -/)]
instance isProbabilityMeasure_gibbsRef (lam β : ℝ) (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] :
    IsProbabilityMeasure (gibbsRef lam β ν₀) := by
  unfold gibbsRef
  infer_instance

/-- A Gibbs measure relative to an s-finite reference measure is s-finite. -/
instance sfinite_gibbs {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [SFinite μ] (β : ℝ)
    (W : Θ → ℝ) : SFinite (gibbs μ β W) := by
  unfold gibbs
  infer_instance

/-! ### The conditional amplitude kernel -/

open scoped Classical in
/-- The conditional amplitude kernel `κ_s(z) = 𝒩(−s(z)/λ, β/λ)` of a measurable `s : Z → ℝ`
(and the zero kernel if `s` is not measurable). -/
@[blueprint "def:amplitude-kernel"
  (statement := /-- For measurable $s\colon Z\to\R$, $\lambda,\beta>0$, the
    \emph{conditional amplitude kernel} is
    $\kappa_s(z,\dd a):=\calN\bigl(-s(z)/\lambda,\beta/\lambda\bigr)(\dd a)$. -/)]
noncomputable def ampKernel (lam β : ℝ) (s : Z → ℝ) : Kernel Z ℝ :=
  if hs : Measurable s then
    ⟨fun z => gaussianReal (-s z / lam) (β / lam).toNNReal,
      measurable_gaussianReal.comp ((hs.neg.div_const lam).prodMk measurable_const)⟩
  else 0

/-- Unfolding the amplitude kernel of a measurable `s`. -/
theorem ampKernel_apply {lam β : ℝ} {s : Z → ℝ} (hs : Measurable s) (z : Z) :
    ampKernel lam β s z = gaussianReal (-s z / lam) (β / lam).toNNReal := by
  unfold ampKernel
  rw [dif_pos hs]
  rfl

/-- The amplitude kernel of a measurable `s` is a Markov kernel. -/
theorem isMarkovKernel_ampKernel {lam β : ℝ} {s : Z → ℝ} (hs : Measurable s) :
    IsMarkovKernel (ampKernel lam β s) :=
  ⟨fun z => by rw [ampKernel_apply hs]; infer_instance⟩

end LeanTends2Ridgelet
