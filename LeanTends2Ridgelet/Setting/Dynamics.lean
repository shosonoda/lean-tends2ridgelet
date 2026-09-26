import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Lp

/-!
# Dynamics: proximal Gibbs measure, log-Sobolev inequalities, Fisher information, MFLD flows

Definitions for Section 4 of the paper (mean-field Langevin dynamics):

* the proximal Gibbs measure `μ̂_ρ ∝ e^{−a s_ρ(z)/β} μ_U` of `ρ`, with `s_ρ = S* r_ρ`
  (`proximalGibbs`; the paper's `W_ρ = a s_ρ + U`, whose confinement part `U` is absorbed in the
  reference measure `μ_U`);
* the log-Sobolev inequality `LSI(α)` of a probability measure on a real inner product space
  (`SatisfiesLSI`, the paper's `def:lsi`, for `C¹` test functions with compact support);
* the relative Fisher information `I(ρ|μ) = ∫ ‖∇ log (dρ/dμ)‖² dρ` (`relativeFisher`), defined
  through a `C¹` positive density with square-integrable logarithmic gradient
  (`HasSmoothDensity`), and the consequence (L1) of the LSI, `KL(ρ‖μ) ≤ (1/2α) I(ρ|μ)`
  (`SatisfiesLSIKL`);
* the shear `T_s(a, z) = (a + s(z)/λ, z)` of the parameter space (`shear`), the transport used
  by the log-Sobolev inequality of the proximal Gibbs measure (`lem:lsi` (ii));
* the Euclidean structure on the parameter space `Θ = ℝ × Z`: Mathlib's product `ℝ × Z` carries
  the sup norm, so gradients on `Θ` are taken on `WithLp 2 (ℝ × Z)` (`toEuclidean`,
  `toEuclideanMap` for maps of `Θ`, `relativeFisherParam`, `SatisfiesLSIParam`,
  `SatisfiesLSIKLParam`);
* the Gaussian confinement (A8), `ν₀ = 𝒩(0, (β/λ_z) I)` on a finite-dimensional inner product
  space `Z` (`gaussianHidden`), and the smoothness hypothesis on the feature map that abstracts
  (A1)+(A3) (`Feature.SmoothBounded`);
* the mean-field Langevin flow in law (`IsMFLDFlow`): the paper's Hypothesis W (well-posedness
  and energy dissipation) turned into the definition of a solution, so that the well-posedness
  theorem is the existence of such a curve and the convergence theorem is proved for every
  such curve.

Design decisions: the gradient in `relativeFisher` is applied to the logarithm of a `C¹`
positive density `p` with `ρ = p μ` and `∇ log p ∈ L²(ρ)`, chosen by `Classical.choose`
(the value is `0` if no such density exists); when `μ` has full support two such densities
coincide, so the value is the paper's `I(ρ|μ)`.  The additive constant `−β log Z_U` of the free
energy is dropped throughout (as in `freeEnergy`), so the paper's `c_E = √(2(E + β log Z_U))`
becomes `√(2E)`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ContDiff

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The proximal Gibbs measure -/

/-- The proximal Gibbs measure `μ̂_ρ = Z_ρ⁻¹ e^{−a s_ρ(z)/β} μ_U` of `ρ`, where `s_ρ = S* r_ρ` is
the analysis of the residual `r_ρ = F_ρ − f`.  In the paper `μ̂_ρ ∝ e^{−W_ρ/β} dθ` with
`W_ρ(θ) = a s_ρ(z) + U(θ)`; here the confinement `U` is part of the reference measure `μ_U`. -/
@[blueprint "def:proximal-gibbs"
  (statement := /-- For $\rho\in\calD$ let $r_\rho=F_\rho-f$, $s_\rho:=S^*r_\rho$ and
    $W_\rho(\theta):=a\,s_\rho(z)+U(\theta)$. The \emph{proximal Gibbs measure} is
    $\hat\mu_\rho(\dd\theta):=Z_\rho^{-1}e^{-W_\rho(\theta)/\beta}\dd\theta
    =Z_\rho^{-1}e^{-a s_\rho(z)/\beta}\mu_U(\dd\theta)$, where
    $Z_\rho=\int e^{-W_\rho/\beta}\dd\theta<\infty$ since $|s_\rho|\le c_\rho$. -/)]
noncomputable def proximalGibbs (Φ : Feature X Z) (P : Measure X) (f : Lp ℝ 2 P) (lam β : ℝ)
    (ν₀ : Measure Z) (ρ : Measure (ℝ × Z)) : Measure (ℝ × Z) :=
  gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * analysis Φ P (residualLp Φ P f ρ) θ.2

/-- The hidden marginal of an s-finite measure is s-finite. -/
instance sfinite_hiddenMarginal (ρ : Measure (ℝ × Z)) [SFinite ρ] :
    SFinite (hiddenMarginal ρ) := by
  unfold hiddenMarginal
  infer_instance

/-- The proximal Gibbs measure is s-finite. -/
instance sfinite_proximalGibbs (Φ : Feature X Z) (P : Measure X) (f : Lp ℝ 2 P) (lam β : ℝ)
    (ν₀ : Measure Z) [SFinite ν₀] (ρ : Measure (ℝ × Z)) :
    SFinite (proximalGibbs Φ P f lam β ν₀ ρ) := by
  unfold proximalGibbs gibbs gibbsRef
  infer_instance

/-! ### Log-Sobolev inequality and Fisher information on an inner product space -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- The log-Sobolev inequality `LSI(α)`: for every `C¹` function `g` with compact support,
`∫ g² log g² dμ − (∫ g² dμ) log (∫ g² dμ) ≤ (2/α) ∫ ‖∇g‖² dμ`.  (The paper takes
`g ∈ C_c^∞`; by approximation the two classes of test functions give the same property.  With
Mathlib's convention `log 0 = 0` the integrand `g² log g²` vanishes where `g = 0`, as in the
paper's convention `0 log 0 = 0`.) -/
@[blueprint "def:lsi"
  (statement := /-- A probability measure $\mu$ on $\R^d$ satisfies $\mathrm{LSI}(\alpha)$ with
    $\alpha>0$ if for all $g\in C_c^\infty(\R^d)$
    \[
      \Ent_\mu(g^2):=\int g^2\log g^2\dd\mu-\Bigl(\int g^2\dd\mu\Bigr)\log\Bigl(\int g^2\dd\mu\Bigr)
      \le\frac2\alpha\int|\nabla g|^2\dd\mu .
    \]
    (Here the test functions are $C^1_c$; by standard approximation the two conventions
    agree.) -/)]
def SatisfiesLSI (μ : Measure E) (α : ℝ) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
    ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂μ - (∫ x, g x ^ 2 ∂μ) * Real.log (∫ x, g x ^ 2 ∂μ) ≤
      2 / α * ∫ x, ‖gradient g x‖ ^ 2 ∂μ

/-- `ρ` has a positive `C¹` density `p` with respect to `μ` whose logarithmic gradient is
square integrable: `ρ = p μ`, `p > 0`, `p ∈ C¹`, `∇ log p ∈ L²(ρ)`.  This is the regularity
under which the paper applies (L1). -/
@[blueprint "def:smooth-density"
  (statement := /-- $\rho$ has a \emph{smooth density} with respect to $\mu$ if $\rho=p\,\mu$ for
    a positive $C^1$ function $p$ with $\nabla\log p\in L^2(\rho)$. -/)]
def HasSmoothDensity (ρ μ : Measure E) : Prop :=
  ∃ p : E → ℝ, ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧
    ρ = μ.withDensity (fun x => ENNReal.ofReal (p x)) ∧
    Integrable (fun x => ‖gradient (fun y => Real.log (p y)) x‖ ^ 2) ρ

open Classical in
/-- The relative Fisher information `I(ρ|μ) = ∫ ‖∇ log (dρ/dμ)‖² dρ`, computed from a smooth
density in the sense of `HasSmoothDensity` (chosen by `Classical.choose`), and `0` if there is
none.  When `μ` has full support any two such densities coincide, so the value does not depend
on the choice. -/
@[blueprint "def:relative-fisher"
  (statement := /-- For $\rho\ll\mu$ with a smooth density $p=\frac{\dd\rho}{\dd\mu}$ the
    \emph{relative Fisher information} is
    $I(\rho|\mu):=\int\bigl|\nabla\log\tfrac{\dd\rho}{\dd\mu}\bigr|^2\dd\rho
    =\int|\nabla\log p|^2\dd\rho$. -/)]
noncomputable def relativeFisher (ρ μ : Measure E) : ℝ :=
  if h : HasSmoothDensity ρ μ then
    ∫ x, ‖gradient (fun y => Real.log (h.choose y)) x‖ ^ 2 ∂ρ
  else 0

/-- The Fisher information is nonnegative. -/
theorem relativeFisher_nonneg (ρ μ : Measure E) : 0 ≤ relativeFisher ρ μ := by
  unfold relativeFisher
  split_ifs
  · exact integral_nonneg fun x => by positivity
  · exact le_rfl

/-- The consequence (L1) of the log-Sobolev inequality, in the form used by the convergence
proof: for every probability measure `ρ` with a smooth density with respect to `μ`
(`HasSmoothDensity`) and `KL(ρ‖μ) < ∞`, `KL(ρ‖μ) ≤ (1/(2α)) I(ρ|μ)`.  It follows from
`SatisfiesLSI μ α` by the approximation argument of the paper (substitute
`g = √(dρ/dμ)`). -/
@[blueprint "def:lsi-kl-form"
  (statement := /-- A probability measure $\mu$ satisfies the \emph{KL form of
    $\mathrm{LSI}(\alpha)$} if for every probability measure $\rho\ll\mu$ with a smooth density
    and $\KL(\rho\|\mu)<\infty$,
    \[
      \KL(\rho\|\mu)\le\frac1{2\alpha}\,I(\rho|\mu) .
    \]
    This is (L1) of the paper, obtained from $\mathrm{LSI}(\alpha)$ by substituting
    $g=\sqrt{\dd\rho/\dd\mu}$. -/)]
def SatisfiesLSIKL (μ : Measure E) (α : ℝ) : Prop :=
  ∀ ρ : Measure E, IsProbabilityMeasure ρ → HasSmoothDensity ρ μ → klDiv ρ μ ≠ ⊤ →
    (klDiv ρ μ).toReal ≤ 1 / (2 * α) * relativeFisher ρ μ

end Euclidean

/-! ### The shear of the parameter space and the transport of maps to the Euclidean product -/

section Shear

/-- The shear `T_s(a, z) = (a + s(z)/λ, z)` of the parameter space, with inverse
`(a', z) ↦ (a' − s(z)/λ, z)`. -/
@[blueprint "def:shear"
  (statement := /-- For $s\colon Z\to\R$ and $\lambda>0$ the \emph{shear} is
    $T_s(a,z):=(a+s(z)/\lambda,\ z)$, a bijection of $\Theta$ with inverse
    $T_s^{-1}(a',z)=(a'-s(z)/\lambda,\ z)$. -/)]
noncomputable def shear (s : Z → ℝ) (lam : ℝ) : ℝ × Z ≃ ℝ × Z where
  toFun θ := (θ.1 + s θ.2 / lam, θ.2)
  invFun θ := (θ.1 - s θ.2 / lam, θ.2)
  left_inv θ := by simp
  right_inv θ := by simp

omit [MeasurableSpace Z] in
/-- Unfolding the shear. -/
@[simp] theorem shear_apply (s : Z → ℝ) (lam : ℝ) (θ : ℝ × Z) :
    shear s lam θ = (θ.1 + s θ.2 / lam, θ.2) := rfl

omit [MeasurableSpace Z] in
/-- Unfolding the inverse shear. -/
@[simp] theorem shear_symm_apply (s : Z → ℝ) (lam : ℝ) (θ : ℝ × Z) :
    (shear s lam).symm θ = (θ.1 - s θ.2 / lam, θ.2) := rfl

/-- The shear of a measurable `s` is measurable. -/
theorem measurable_shear {s : Z → ℝ} (hs : Measurable s) (lam : ℝ) :
    Measurable (shear s lam) :=
  (measurable_fst.add ((hs.comp measurable_snd).div_const lam)).prodMk measurable_snd

/-- The inverse shear of a measurable `s` is measurable. -/
theorem measurable_shear_symm {s : Z → ℝ} (hs : Measurable s) (lam : ℝ) :
    Measurable (shear s lam).symm :=
  (measurable_fst.sub ((hs.comp measurable_snd).div_const lam)).prodMk measurable_snd

/-- A map of the parameter space `ℝ × Z`, transported to the Euclidean space
`WithLp 2 (ℝ × Z)`. -/
def toEuclideanMap (T : ℝ × Z → ℝ × Z) : WithLp 2 (ℝ × Z) → WithLp 2 (ℝ × Z) :=
  fun x => WithLp.toLp 2 (T (WithLp.ofLp x))

/-- The transported map is measurable when `T` is. -/
theorem measurable_toEuclideanMap {T : ℝ × Z → ℝ × Z} (hT : Measurable T) :
    Measurable (toEuclideanMap T) :=
  (WithLp.measurable_toLp 2 _).comp (hT.comp (WithLp.measurable_ofLp 2 _))

end Shear

/-! ### The Euclidean parameter space `Θ = ℝ × Z` -/

section Param

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- A measure on the parameter space `Θ = ℝ × Z`, transported to the Euclidean product
`WithLp 2 (ℝ × Z)` (Mathlib's `ℝ × Z` carries the sup norm), on which gradients are the
paper's Euclidean gradients `∇_θ = (∂_a, ∇_z)`. -/
@[blueprint "def:to-euclidean"
  (statement := /-- The parameter space $\Theta=\R\times Z$ is given the Euclidean structure
    $|\theta|^2=a^2+|z|^2$; a measure on $\Theta$ is regarded as a measure on this Euclidean
    space (formally, its image under the identity map to `WithLp 2 (ℝ × Z)`). -/)]
noncomputable def toEuclidean (ρ : Measure (ℝ × Z)) : Measure (WithLp 2 (ℝ × Z)) :=
  ρ.map (WithLp.toLp 2)

/-- The Euclidean version of a probability measure is a probability measure. -/
instance isProbabilityMeasure_toEuclidean (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (toEuclidean ρ) :=
  Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 _).aemeasurable

/-- The relative Fisher information on `Θ`, with the Euclidean gradient. -/
@[blueprint "def:relative-fisher-param"
  (statement := /-- For measures $\rho,\mu$ on $\Theta$, $I(\rho|\mu)$ is the relative Fisher
    information with respect to the Euclidean gradient $\nabla_\theta=(\partial_a,\nabla_z)$. -/)]
noncomputable def relativeFisherParam (ρ μ : Measure (ℝ × Z)) : ℝ :=
  relativeFisher (toEuclidean ρ) (toEuclidean μ)

/-- `LSI(α)` for a measure on `Θ`, with the Euclidean gradient. -/
@[blueprint "def:lsi-param"
  (statement := /-- A probability measure $\mu$ on $\Theta=\R\times Z$ satisfies
    $\mathrm{LSI}(\alpha)$ if it does so as a measure on the Euclidean space $\Theta$. -/)]
def SatisfiesLSIParam (μ : Measure (ℝ × Z)) (α : ℝ) : Prop :=
  SatisfiesLSI (toEuclidean μ) α

/-- The KL form (L1) of `LSI(α)` for a measure on `Θ`: for every probability measure `ρ` on
`Θ` with a smooth density with respect to `μ` and `KL(ρ‖μ) < ∞`,
`KL(ρ‖μ) ≤ (1/(2α)) I(ρ|μ)`. -/
@[blueprint "def:lsi-kl-form-param"
  (statement := /-- A probability measure $\mu$ on $\Theta$ satisfies the KL form of
    $\mathrm{LSI}(\alpha)$ if $\KL(\rho\|\mu)\le\frac1{2\alpha}I(\rho|\mu)$ for every probability
    measure $\rho$ on $\Theta$ with a smooth density with respect to $\mu$ and
    $\KL(\rho\|\mu)<\infty$. -/)]
def SatisfiesLSIKLParam (μ : Measure (ℝ × Z)) (α : ℝ) : Prop :=
  ∀ ρ : Measure (ℝ × Z), IsProbabilityMeasure ρ → HasSmoothDensity (toEuclidean ρ) (toEuclidean μ) →
    klDiv ρ μ ≠ ⊤ → (klDiv ρ μ).toReal ≤ 1 / (2 * α) * relativeFisherParam ρ μ

/-! ### Gaussian confinement and smooth features -/

variable (Z) in
/-- The Gaussian hidden law of assumption (A8), `ν₀ = 𝒩(0, (β/λ_z) I)` on a finite-dimensional
inner product space `Z`, i.e. `ν₀ ∝ e^{−V/β} dz` with `V(z) = (λ_z/2)|z|²`: the image of the
standard Gaussian `stdGaussian Z` under `z ↦ √(β/λ_z) z`. -/
@[blueprint "def:gaussian-hidden"
  (statement := /-- \emph{(A8), Gaussian confinement.} $V(z)=\frac{\lambda_z}2|z|^2$ with
    $\lambda_z>0$, so that $\nu_0(\dd z)=Z_0^{-1}e^{-V(z)/\beta}\dd z
    =\calN(0,(\beta/\lambda_z)I)(\dd z)$. -/)]
noncomputable def gaussianHidden [FiniteDimensional ℝ Z] (lam_z β : ℝ) : Measure Z :=
  (stdGaussian Z).map fun z => Real.sqrt (β / lam_z) • z

/-- The Gaussian hidden law is a probability measure. -/
instance isProbabilityMeasure_gaussianHidden [FiniteDimensional ℝ Z] [BorelSpace Z]
    (lam_z β : ℝ) : IsProbabilityMeasure (gaussianHidden Z lam_z β) := by
  unfold gaussianHidden
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- The log-Sobolev constant of the proximal Gibbs measure `μ̂_ρ` of `lem:lsi` (iv), as a
function of `c = c_ρ = ‖r_ρ‖` (and of the Lipschitz constant `L` of the feature in the hidden
parameter, `L = √(R_X² + 1)` in the paper):
`α(c) = min {λ, λ_z e^{−c²/(2λβ)}} / (β (1 + L c/λ)²)`. -/
@[blueprint "def:lsi-rate"
  (statement := /-- For $c\ge0$ let
    $\alpha(c):=\dfrac{\min\{\lambda,\ \lambda_z e^{-c^2/(2\lambda\beta)}\}}
    {\beta\,(1+\sqrt{R_X^2+1}\,c/\lambda)^2}$, the right-hand side of the LSI constant of
    $\hat\mu_\rho$ in Lemma~\ref{lem:lsi}(iv) with $c=c_\rho$; it is nonincreasing in $c$. -/)]
noncomputable def lsiRate (L lam lam_z β c : ℝ) : ℝ :=
  min lam (lam_z * Real.exp (-(c ^ 2 / (2 * lam * β)))) / (β * (1 + L * c / lam) ^ 2)

/-- The uniform log-Sobolev constant `α_*(E) = α(c_E)` on the sublevel set `𝒟_E`, with
`c_E = √(2E)` (the paper's `√(2(E + β log Z_U))`, the constant `−β log Z_U` of the free energy
being dropped here). -/
@[blueprint "def:alpha-star"
  (statement := /-- For $E\in\R$ let $c_E:=\sqrt{2(E+\beta\log Z_U)}$ (here
    $c_E=\sqrt{2E}$, the constant of the free energy being dropped) and
    \[
      \alpha_*(E):=\frac{\min\{\lambda,\ \lambda_z\,e^{-c_E^2/(2\lambda\beta)}\}}
      {\beta\,(1+\sqrt{R_X^2+1}\,c_E/\lambda)^2} .
    \] -/)]
noncomputable def alphaStar (L lam lam_z β E : ℝ) : ℝ :=
  lsiRate L lam lam_z β (Real.sqrt (2 * E))

/-- The abstraction of (A1)+(A3) used by the well-posedness theory: for every input `x` the
feature `z ↦ φ_z(x)` is smooth, with derivatives of every order bounded uniformly in `x` and
`z` (for `φ_{(w,b)}(x) = tanh(wᵀx − b)` and `|x| ≤ R_X` the `n`-th derivative is bounded by
`sup|tanh⁽ⁿ⁾| (R_X² + 1)^{n/2}`). -/
@[blueprint "def:feature-smooth-bounded"
  (statement := /-- The feature map is \emph{smooth with bounded derivatives} if
    $z\mapsto\varphi_z(x)$ is $C^\infty$ for every $x$ and
    $\sup_{x,z}\|\nabla_z^n\varphi_z(x)\|<\infty$ for every $n\ge1$. Under (A1) and (A3) this
    holds with $\sup_{x,z}\|\nabla_z\varphi_z(x)\|\le\sqrt{R_X^2+1}$ and
    $\sup_{x,z}\|\nabla_z^2\varphi_z(x)\|\le c_2(R_X^2+1)$. -/)]
def Feature.SmoothBounded (Φ : Feature X Z) : Prop :=
  (∀ x, ContDiff ℝ ∞ fun z => Φ z x) ∧
    ∀ n : ℕ, ∃ L : ℝ, ∀ x z, ‖iteratedFDeriv ℝ n (fun z => Φ z x) z‖ ≤ L

/-! ### The mean-field Langevin flow in law -/

/-- **The mean-field Langevin flow in law.** A curve `ρ : ℝ → Measure Θ` (only `t ≥ 0`
matters) is an MFLD flow if it satisfies the paper's Hypothesis W, i.e. (W1) and (W2) in
integrated form:

* `ρ_t ∈ 𝒟` for `t ≥ 0`, `t ↦ ∫ g dρ_t` is continuous on `[0, ∞)` for every bounded
  continuous `g` (weak continuity), and `sup_{t ≤ T} ∫ |θ|² dρ_t < ∞` for every `T`;
* for a.e. `t ≥ 0`, `ρ_t` has a smooth density with respect to `μ̂_{ρ_t}` with
  `∇ log (dρ_t/dμ̂_{ρ_t}) ∈ L²(ρ_t)` (the regularity under which the paper applies (L1));
* `u ↦ I(ρ_u|μ̂_{ρ_u})` is locally integrable and the energy identity
  `ℱ(ρ_t) = ℱ(ρ_s) − β² ∫_s^t I(ρ_u|μ̂_{ρ_u}) du` holds for `0 ≤ s ≤ t`.

The paper's Theorems `thm:mfld-wellposed` and `thm:energy-identity` show that under (A9) the
flow of laws of the McKean–Vlasov SDE is such a curve; the convergence theorem
`thm:mfld-convergence` holds for every such curve. -/
@[blueprint "def:mfld-flow"
  (statement := /-- \emph{(Hypothesis W as the definition of a solution in law.)} A curve
    $(\rho_t)_{t\ge0}$ of probability measures on $\Theta$ is an \emph{MFLD flow} if
    \begin{itemize}
    \item[(W1)] $\rho_t\in\calD$ for all $t\ge0$, $t\mapsto\rho_t$ is weakly continuous,
      $\sup_{t\le T}\int|\theta|^2\dd\rho_t<\infty$ for every $T$, and for a.e.\ $t\ge0$ the
      measure $\rho_t$ has a smooth density with respect to $\hat\mu_{\rho_t}$ with
      $\nabla\log\frac{\dd\rho_t}{\dd\hat\mu_{\rho_t}}\in L^2(\rho_t)$;
    \item[(W2)] $u\mapsto I(\rho_u|\hat\mu_{\rho_u})$ is locally integrable on $[0,\infty)$ and
      for all $0\le s\le t$
      \[
        \calF(\rho_t)=\calF(\rho_s)-\beta^2\int_s^tI(\rho_u|\hat\mu_{\rho_u})\dd u .
      \]
    \end{itemize}
    (W2) is the integrated form of
    $\frac{\dd}{\dd t}\calF(\rho_t)=-\beta^2I(\rho_t|\hat\mu_{\rho_t})$ for a locally absolutely
    continuous $t\mapsto\calF(\rho_t)$. -/)]
structure IsMFLDFlow (Φ : Feature X Z) (P : Measure X) (f : Lp ℝ 2 P) (lam β : ℝ)
    (ν₀ : Measure Z) (ρ : ℝ → Measure (ℝ × Z)) : Prop where
  /-- `ρ_t ∈ 𝒟` for every `t ≥ 0`. -/
  mem_domain : ∀ t, 0 ≤ t → ρ t ∈ Domain lam β ν₀
  /-- Weak continuity: `t ↦ ∫ g dρ_t` is continuous on `[0, ∞)` for bounded continuous `g`. -/
  continuousOn_integral : ∀ g : ℝ × Z → ℝ, Continuous g → (∃ C, ∀ θ, |g θ| ≤ C) →
    ContinuousOn (fun t => ∫ θ, g θ ∂ρ t) (Set.Ici 0)
  /-- Bounded second moments on bounded time intervals. -/
  second_moment : ∀ T, ∃ C, ∀ t ∈ Set.Icc 0 T,
    Integrable (fun θ : ℝ × Z => θ.1 ^ 2 + ‖θ.2‖ ^ 2) (ρ t) ∧
      ∫ θ, θ.1 ^ 2 + ‖θ.2‖ ^ 2 ∂ρ t ≤ C
  /-- For a.e. `t ≥ 0`, `ρ_t` has a smooth density with respect to `μ̂_{ρ_t}` with
  square-integrable logarithmic gradient. -/
  smooth_density : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ t →
    HasSmoothDensity (toEuclidean (ρ t)) (toEuclidean (proximalGibbs Φ P f lam β ν₀ (ρ t)))
  /-- Local integrability of the Fisher information along the flow. -/
  fisher_integrable : ∀ T, IntervalIntegrable
    (fun u => relativeFisherParam (ρ u) (proximalGibbs Φ P f lam β ν₀ (ρ u))) volume 0 T
  /-- The energy identity in integrated form. -/
  energy_identity : ∀ s t, 0 ≤ s → s ≤ t →
    freeEnergy Φ P f lam β ν₀ (ρ t) = freeEnergy Φ P f lam β ν₀ (ρ s) -
      β ^ 2 * ∫ u in s..t, relativeFisherParam (ρ u) (proximalGibbs Φ P f lam β ν₀ (ρ u))

end Param

end LeanTends2Ridgelet
