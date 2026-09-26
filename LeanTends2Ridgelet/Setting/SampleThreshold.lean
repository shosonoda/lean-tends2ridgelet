import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Sample
import LeanTends2Ridgelet.Setting.Rademacher
import LeanTends2Ridgelet.Setting.Tanh
import LeanTends2Ridgelet.Setting.Operators
import LeanTends2Ridgelet.Setting.Lp
import LeanTends2Ridgelet.ToFoML.SauerShelahCovering
import LeanTends2Ridgelet.ToMathlib.Pinsker

/-!
# Definitions of Section 5: the sample-size threshold and the linearization

The definitions on which the statements of `SampleThreshold/Main.lean` (`thm:m3`,
`cor:m3-threshold`, `cor:m3-convergence`), `SampleThreshold/Linearization.lean`
(`thm:m3-double-prime`, `cor:m3-convergence-prime`) and `SampleThreshold/Complexity.lean`
(`lem:tanh-complexity`) are built, so that these statements can be written importing
definitions only:

* the constants of `thm:m3` (`momentBound`, `deviationBound`, `rateConst`, `sampleThreshold`,
  `residualBound`, `residualRateConst`), the good events (`goodEvent`, `convEvent`) and the
  bundled setting (`PopulationMinimizer`, `EmpiricalMinimizers`);
* the sample quantities of `cor:m3-convergence` (`popResidual`, `sampleAnalysis`,
  `sampleRidgelet`, `signIndicator`);
* the notation of the linearization (`linResidual`, `linDiff`, `sqLoss`, `sampleMean`,
  `empProcess`, `jeffreys`, `coeffTV`, `popCoeff`, `empCoeff`, `linMeasure`, `linDensity`,
  `etaPrime`, `etaDoublePrime`, `cOne`, `cOne'`, `linGoodEvent`, the lifts `Feature.fstLift`,
  `Feature.prodLift`), together with the
  common-density representation `mixDensity` of a difference of two weighted measures;
* the Haussler-type covering hypothesis `HausslerCovering` of `lem:tanh-complexity` (with the
  pseudo-dimension bound `tanhFeature_pdimLE` and the total boundedness it needs).

The theorems about these objects are in the modules named above.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-! ### Mathlib material: two finite measures with a common density -/

section MixDensity

variable {α : Type*} [MeasurableSpace α] (ν₁ ν₂ : Measure α) [IsFiniteMeasure ν₁]
  [IsFiniteMeasure ν₂]

/-- The density of the signed measure `m₁ ν₁ − m₂ ν₂` with respect to `ν₁ + ν₂`:
`w₁ m₁ − w₂ m₂` with `w_i = dν_i/d(ν₁ + ν₂)`. -/
@[blueprint "def:mix-density"
  (statement := /-- For finite measures $\nu_1,\nu_2$ and functions $m_1,m_2$, with
    $\mu:=\nu_1+\nu_2$ and $w_i:=\dd\nu_i/\dd\mu$, the \emph{mixed density} is
    $\psi:=w_1m_1-w_2m_2$, so that $m_1\nu_1-m_2\nu_2=\psi\,\mu$. -/)]
noncomputable def mixDensity (m₁ m₂ : α → ℝ) : α → ℝ :=
  fun x => (ν₁.rnDeriv (ν₁ + ν₂) x).toReal * m₁ x - (ν₂.rnDeriv (ν₁ + ν₂) x).toReal * m₂ x

end MixDensity

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The constants of `thm:m3` -/

/-- The moment bound `B = Ymax/λ + √(2β/(πλ))` of `lem:empirical-gibbs`(c). -/
@[blueprint "eq:B-moment"
  (statement := /-- $B:=\frac{\Ymax}\lambda+\sqrt{\frac{2\beta}{\pi\lambda}}$, the bound on
    $\int|a|\dd\rho$ for both minimizers (Lemma~\ref{lem:empirical-gibbs}(c)). -/)]
noncomputable abbrev momentBound (lam β Ymax : ℝ) : ℝ :=
  Ymax / lam + √(2 * β / (π * lam))

/-- The deviation bound `Δ_N(δ) = 4B(B + Ymax) \Rad_N(Φ) + (B + Ymax)² √(log(2/δ)/(2N))`. -/
@[blueprint "eq:Delta-N"
  (statement := /-- $\Delta_N(\delta):=4B(B+\Ymax)\,\Rad_N(\Phi)
    +(B+\Ymax)^2\sqrt{\frac{\log(2/\delta)}{2N}}$. -/)]
noncomputable def deviationBound (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B Ymax : ℝ) (N : ℕ)
    (δ : ℝ) : ℝ :=
  4 * B * (B + Ymax) * expectedFeatureRademacher Φ N Q +
    (B + Ymax) ^ 2 * √(Real.log (2 / δ) / (2 * N))

/-- The rate constant `D(δ) = 4 C_P B (B + Ymax) √(m+1) + (B + Ymax)² √(½ log(2/δ))`, so that
`Δ_N(δ) ≤ D(δ)/√N` under `\Rad_N(Φ) ≤ C_P √((m+1)/N)`. -/
@[blueprint "eq:D-delta"
  (statement := /-- $D(\delta):=4C_{\mathrm P}B(B+\Ymax)\sqrt{m+1}
    +(B+\Ymax)^2\sqrt{\tfrac12\log(2/\delta)}$. -/)]
noncomputable def rateConst (C B Ymax : ℝ) (m : ℕ) (δ : ℝ) : ℝ :=
  4 * C * B * (B + Ymax) * √((m : ℝ) + 1) + (B + Ymax) ^ 2 * √(1 / 2 * Real.log (2 / δ))

/-- The sample-size threshold `N₀(ε, δ) = ⌈(D(δ)/(βε))²⌉`. -/
@[blueprint "eq:N0"
  (statement := /-- $N_0(\eps,\delta):=\bigl\lceil(D(\delta)/(\beta\eps))^2\bigr\rceil$. -/)]
noncomputable def sampleThreshold (C B Ymax : ℝ) (m : ℕ) (β ε δ : ℝ) : ℕ :=
  ⌈(rateConst C B Ymax m δ / (β * ε)) ^ 2⌉₊

/-- The deviation bound of `lem:GN` for the residual class,
`Δ'_N = 2(B + Ymax) \Rad_N(Φ) + (B + Ymax) √(2 log(4/δ)/N)`. -/
@[blueprint "eq:Delta-N-prime"
  (statement := /-- $\Delta_N':=2(B+\Ymax)\,\Rad_N(\Phi)
    +(B+\Ymax)\sqrt{\frac{2\log(4/\delta)}{N}}$. -/)]
noncomputable def residualBound (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B Ymax : ℝ) (N : ℕ)
    (δ : ℝ) : ℝ :=
  2 * (B + Ymax) * expectedFeatureRademacher Φ N Q + (B + Ymax) * √(2 * Real.log (4 / δ) / N)

/-- The good event `E_δ` of `thm:m3`: the samples with all labels in `[−Ymax, Ymax]` on which
the uniform deviation over `𝒫_B` is at most `Δ_N(δ)/2` (`lem:uniform-deviation`). -/
@[blueprint "def:m3-good-event"
  (statement := /-- $E_\delta:=\{\omega:|y_i|\le\Ymax\ \forall i,\ G(\omega)\le
    \tfrac12\Delta_N(\delta)\}$, the event of Lemma~\ref{lem:uniform-deviation} (with the
    full-measure condition on the labels). -/)]
def goodEvent (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B Ymax : ℝ) (N : ℕ) (δ : ℝ) :
    Set (Fin N → X × ℝ) :=
  {ω | (∀ k, |(ω k).2| ≤ Ymax) ∧ uniformDev Φ Q B ω ≤ deviationBound Φ Q B Ymax N δ / 2}

/-! ### The setting -/

/-- **The population side of the setting of `thm:m3`.**  The data law `Q` on `X × ℝ` has labels
bounded by `Ymax` a.s., `f` is a regression function of `Q` bounded by `Ymax`, `f' ∈ L²(P_X)`
is its class, `λ, β > 0`, and `ρ*` is a minimizer of the free energy `ℱ` with target `f'` on
the domain `𝒟`. -/
@[blueprint "def:m3-population-setting"
  (statement := /-- The setting of Section~\ref{subsec:m3-setting}: $Q\in\calP(\calX\times\R)$
    with $|Y|\le\Ymax$ a.s., $f=\E[Y\mid X]$ a regression function with $|f|\le\Ymax$,
    $\lambda,\beta>0$, and $\rho^*\in\calD$ a minimizer of $\calF$ on $\calD$ (with target
    $f\in L^2(P_X)$). -/)]
structure PopulationMinimizer (Φ : Feature X Z) (Q : Measure (X × ℝ)) (Ymax lam β : ℝ)
    (ν₀ : Measure Z) (f : X → ℝ) (f' : Lp ℝ 2 Q.fst) (ρs : Measure (ℝ × Z)) : Prop where
  /-- The labels are bounded by `Ymax` almost surely. -/
  labels : ∀ᵐ p ∂Q, |p.2| ≤ Ymax
  /-- `Ymax ≥ 0`. -/
  nonneg : 0 ≤ Ymax
  /-- `f` is a regression function of `Q`. -/
  regression : IsRegressionFunction Q f
  /-- `|f| ≤ Ymax`. -/
  bound : ∀ x, |f x| ≤ Ymax
  /-- `f'` is the `L²(P_X)` class of `f`. -/
  ae_eq : (f' : X → ℝ) =ᵐ[Q.fst] f
  /-- `λ > 0`. -/
  lam_pos : 0 < lam
  /-- `β > 0`. -/
  β_pos : 0 < β
  /-- `ρ*` is a probability measure. -/
  prob : IsProbabilityMeasure ρs
  /-- `ρ* ∈ 𝒟`. -/
  kl : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤
  /-- `ρ*` minimizes the free energy on `𝒟`. -/
  min : ∀ ρ ∈ Domain lam β ν₀,
    freeEnergy Φ Q.fst f' lam β ν₀ ρs ≤ freeEnergy Φ Q.fst f' lam β ν₀ ρ

/-- **The empirical side of the setting of `thm:m3`.**  For every sample `ω` of size `N`,
`ρ_N^*(ω) ∈ 𝒟` minimizes the empirical free energy `ℱ_N` on `𝒟`. -/
@[blueprint "def:m3-empirical-setting"
  (statement := /-- For every sample $\omega=(x_i,y_i)_{i=1}^N$, $\rho_N^*(\omega)\in\calD$ is a
    minimizer of $\calF_N$ on $\calD$ (Lemma~\ref{lem:minimizer} for $L_N$). -/)]
structure EmpiricalMinimizers (Φ : Feature X Z) (lam β : ℝ) (ν₀ : Measure Z) {N : ℕ}
    (ρN : (Fin N → X × ℝ) → Measure (ℝ × Z)) : Prop where
  /-- Each `ρ_N^*(ω)` is a probability measure. -/
  prob : ∀ ω, IsProbabilityMeasure (ρN ω)
  /-- Each `ρ_N^*(ω) ∈ 𝒟`. -/
  kl : ∀ ω, klDiv (ρN ω) (gibbsRef lam β ν₀) ≠ ⊤
  /-- Each `ρ_N^*(ω)` minimizes `ℱ_N` on `𝒟`. -/
  min : ∀ ω, ∀ ρ ∈ Domain lam β ν₀,
    sampleFreeEnergy Φ ω lam β ν₀ (ρN ω) ≤ sampleFreeEnergy Φ ω lam β ν₀ ρ

/-! ### `cor:m3-convergence`: the residual, the event and the sample quantities -/

/-- The residual `e(x, y) = y − F_{ρ*}(x)` of the population minimizer, the fixed function of
`lem:GN` in the proof of `cor:m3-convergence`.  It is the negative of the residual
`linResidual` of `Linearization.lean` (`linResidual_eq_neg_popResidual`); only `|e|` enters the
bounds. -/
@[blueprint "def:m3-residual"
  (statement := /-- $e(x,y):=y-F_{\rho^*}(x)$ (the paper's $e$ has the opposite sign; only
    $|e|$ enters). -/)]
noncomputable def popResidual (Φ : Feature X Z) (ρs : Measure (ℝ × Z)) (p : X × ℝ) : ℝ :=
  p.2 - realization Φ ρs p.1

/-- The good event of `cor:m3-convergence`: `E_{δ/2}` intersected with the event of `lem:GN`
for the residual class (with `δ/2`). -/
@[blueprint "def:m3-convergence-event"
  (statement := /-- $E'_\delta:=E_{\delta/2}\cap\{G_N\le\Delta_N'\}$, where $G_N$ is the
    deviation of Lemma~\ref{lem:GN} for $e(x,y)=y-F_{\rho^*}(x)$ and $\Delta'_N$ is
    \eqref{eq:Delta-N-prime}. -/)]
def convEvent (Φ : Feature X Z) (Q : Measure (X × ℝ)) (B Ymax : ℝ) (N : ℕ) (δ : ℝ)
    (ρs : Measure (ℝ × Z)) : Set (Fin N → X × ℝ) :=
  goodEvent Φ Q B Ymax N (δ / 2) ∩
    {ω | residualDev Φ Q (popResidual Φ ρs) ω ≤ residualBound Φ Q B Ymax N δ}

/-- The empirical analysis of the empirical residual, `g_N = S_N^* r_N^*` for the sample `ω`
(a function of `z`). -/
@[blueprint "def:sample-analysis"
  (statement := /-- For a sample $\omega=(x_i,y_i)_i$ and $\rho\in\calP(\Theta)$,
    $g_{N,\rho}:=S_N^*(F_\rho|_x-y)$, i.e.
    $g_{N,\rho}(z)=\frac1N\sum_i\varphi_z(x_i)(F_\rho(x_i)-y_i)$; for $\rho=\rho_N^*$ this is
    $g_N$ of Lemma~\ref{lem:empirical-gibbs}. -/)]
noncomputable def sampleAnalysis (Φ : Feature X Z) {N : ℕ} (ω : Fin N → X × ℝ)
    (ρ : Measure (ℝ × Z)) : Z → ℝ :=
  empAnalysis Φ (fun i => (ω i).1) (empResidual Φ (fun i => (ω i).1) (fun i => (ω i).2) ρ)

/-- The empirical regularized ridgelet transform of the labels,
`R^N_{λ,ν} y = regRidgelet` of the empirical feature for the uniform measure on `Fin N`. -/
@[blueprint "def:sample-ridgelet"
  (statement := /-- For a sample $\omega=(x_i,y_i)_i$, $\nu\in\calP(Z)$ and $\lambda>0$,
    $R^N_{\lambda,\nu}y:=S_N^*(K_{N,\nu}+\lambda)^{-1}y$, the regularized ridgelet transform of
    the empirical feature. -/)]
noncomputable def sampleRidgelet (Φ : Feature X Z) {N : ℕ} [NeZero N] (ω : Fin N → X × ℝ)
    (ν : Measure Z) [IsProbabilityMeasure ν] (lam : ℝ) : Z → ℝ :=
  regRidgelet (Φ.sample fun i => (ω i).1) (uniformFin N) ν lam (toLpFin fun i => (ω i).2)

open scoped Classical in
/-- The sign function `σ_A = 1_A − 1_{Aᶜ}` of a set. -/
noncomputable def signIndicator (A : Set Z) : Z → ℝ := A.piecewise (fun _ => 1) (fun _ => -1)

/-- The rate constant `D' = (B + Ymax)[2 C_P √(m+1) + √(2 log(4/δ))]` of `Δ'_N ≤ D'/√N`. -/
@[blueprint "eq:D-prime"
  (statement := /-- $D'(\delta):=(B+\Ymax)\bigl[2C_{\mathrm P}\sqrt{m+1}
    +\sqrt{2\log(4/\delta)}\bigr]$, so that $\Delta'_N\le D'(\delta)/\sqrt N$. -/)]
noncomputable def residualRateConst (C B Ymax : ℝ) (m : ℕ) (δ : ℝ) : ℝ :=
  (B + Ymax) * (2 * C * √((m : ℝ) + 1) + √(2 * Real.log (4 / δ)))

/-! ### The notation of the linearization (`subsec:improved-rate`) -/

/-! ### The notation of the subsection -/

section Notation

variable (Φ : Feature X Z) (Q : Measure (X × ℝ))

/-- The residual `e(x, y) = F_{ρ*}(x) − y` of the population minimizer (a fixed function).  It
is the negative of `popResidual` of `Main.lean` (`linResidual_eq_neg_popResidual`); the two
signs are both used (this one makes `h e` the linearization of the loss difference). -/
@[blueprint "def:lin-residual"
  (statement := /-- $e(x,y):=F_{\rho^*}(x)-y$, a fixed (sample-independent) function on
    $\calX\times\R$ with $\sup|e|\le E_*:=M_*+\Ymax$. -/)]
noncomputable def linResidual (ρ : Measure (ℝ × Z)) : X × ℝ → ℝ :=
  fun p => realization Φ ρ p.1 - p.2

/-- `linResidual` is the negative of the residual `popResidual` of `Main.lean`. -/
theorem linResidual_eq_neg_popResidual (ρ : Measure (ℝ × Z)) (p : X × ℝ) :
    linResidual Φ ρ p = -popResidual Φ ρ p := by
  simp only [linResidual, popResidual]
  ring

/-- The difference `h = F_{ρ_N^*} − F_{ρ*}` of the realizations. -/
@[blueprint "def:lin-difference"
  (statement := /-- $h:=F_{\rho_N^*}-F_{\rho^*}$, with $\|h\|_N:=\|h|_x\|_N$ and
    $\|h\|:=\|h\|_{L^2(P_X)}$. -/)]
noncomputable def linDiff (ρN ρs : Measure (ℝ × Z)) : X → ℝ :=
  fun x => realization Φ ρN x - realization Φ ρs x

/-- The square loss `ℓ_{F_ρ}(x, y) = ½(F_ρ(x) − y)²`. -/
@[blueprint "def:square-loss"
  (statement := /-- $\ell_F(x,y):=\tfrac12(F(x)-y)^2$, so that $\tilde L(\rho)=P\ell_{F_\rho}$ and
    $L_N(\rho)=P_N\ell_{F_\rho}$. -/)]
noncomputable def sqLoss (ρ : Measure (ℝ × Z)) : X × ℝ → ℝ :=
  fun p => 1 / 2 * (realization Φ ρ p.1 - p.2) ^ 2

omit [MeasurableSpace X] in
/-- The empirical mean `P_N g = (1/N) ∑ᵢ g(x_i, y_i)` of the sample `ω`. -/
@[blueprint "def:sample-mean"
  (statement := /-- For $g\colon\calX\times\R\to\R$, $P_Ng:=\frac1N\sum_{i=1}^Ng(x_i,y_i)$ and
    $Pg:=\E g(X,Y)$. -/)]
noncomputable def sampleMean {N : ℕ} (ω : Fin N → X × ℝ) (g : X × ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k, g (ω k)

/-- The empirical process `(P_N − P) g = P_N g − P g`. -/
@[blueprint "def:empirical-process"
  (statement := /-- $(P_N-P)g:=P_Ng-Pg$. -/)]
noncomputable def empProcess {N : ℕ} (ω : Fin N → X × ℝ) (g : X × ℝ → ℝ) : ℝ :=
  sampleMean ω g - ∫ p, g p ∂Q

omit [MeasurableSpace X] in
/-- The Jeffreys divergence `𝒦_N = KL(ρ*‖ρ_N^*) + KL(ρ_N^*‖ρ*)`. -/
@[blueprint "def:jeffreys"
  (statement := /-- $\calK_N:=\KL(\rho^*\|\rho_N^*)+\KL(\rho_N^*\|\rho^*)$ (the Jeffreys
    divergence). -/)]
noncomputable def jeffreys (ρs ρN : Measure (ℝ × Z)) : ℝ :=
  (klDiv ρs ρN).toReal + (klDiv ρN ρs).toReal

omit [MeasurableSpace X] in
/-- The total variation `D_ς = |Πρ_N^* − Πρ*|(Z)` of the difference of the coefficient
measures (Mathlib's `SignedMeasure.totalVariation`, i.e. `j⁺(Z) + j⁻(Z)` for the Jordan
decomposition). -/
@[blueprint "def:coefficient-tv"
  (statement := /-- $D_\varsigma:=|\Pi\varsigma|(Z)$, the total variation of the signed measure
    $\Pi\varsigma=\Pi\rho_N^*-\Pi\rho^*$ on $Z$. -/)]
noncomputable def coeffTV (ρN ρs : Measure (ℝ × Z)) : ℝ :=
  (SignedMeasure.totalVariation (coeffMeasure ρN - coeffMeasure ρs)).real Set.univ

omit [MeasurableSpace X] in
/-- `D_ς` is twice the total variation norm `‖Πρ_N^* − Πρ*‖_TV = ½|Πς|(Z)` of the paper
(`signedTV`, `ToMathlib/Pinsker.lean`). -/
theorem coeffTV_eq_two_mul_signedTV (ρN ρs : Measure (ℝ × Z)) :
    coeffTV ρN ρs = 2 * signedTV (coeffMeasure ρN - coeffMeasure ρs) := by
  unfold coeffTV signedTV
  ring

/-- The everywhere-defined conditional mean amplitude `m* = −g*/λ` of the population
minimizer, `g* = S* r*`. -/
@[blueprint "def:pop-coeff"
  (statement := /-- $m^*:=-g^*/\lambda$ with $g^*=S^*r^*$, the everywhere-defined continuous
    version of $m_{\rho^*}$ (Theorem~\ref{thm:m1}(b)). -/)]
noncomputable def popCoeff (f' : Lp ℝ 2 Q.fst) (lam : ℝ) (ρs : Measure (ℝ × Z)) : Z → ℝ :=
  fun z => -analysis Φ Q.fst (residualLp Φ Q.fst f' ρs) z / lam

/-- The everywhere-defined conditional mean amplitude `m_N = −g_N/λ` of the empirical
minimizer, `g_N = S_N^* r_N^*`. -/
@[blueprint "def:emp-coeff"
  (statement := /-- $m_N:=-g_N/\lambda$ with $g_N=S_N^*r_N^*$, the everywhere-defined version of
    $m_{\rho_N^*}$ (Lemma~\ref{lem:empirical-gibbs}(a)). -/)]
noncomputable def empCoeff {N : ℕ} (ω : Fin N → X × ℝ) (lam : ℝ) (ρN : Measure (ℝ × Z)) :
    Z → ℝ :=
  fun z => -empAnalysis Φ (fun i => (ω i).1)
    (empResidual Φ (fun i => (ω i).1) (fun i => (ω i).2) ρN) z / lam

/-- The measure `μ = ν_N^* + ν*` dominating both hidden marginals. -/
noncomputable def linMeasure (ρN ρs : Measure (ℝ × Z)) : Measure Z :=
  hiddenMarginal ρN + hiddenMarginal ρs

/-- The density `ψ = w_N m_N − w* m*` of `Πς = Πρ_N^* − Πρ*` with respect to
`μ = ν_N^* + ν*` (`w_N = dν_N^*/dμ`, `w* = dν*/dμ`). -/
@[blueprint "def:lin-density"
  (statement := /-- With $\mu:=\nu_N^*+\nu^*$, $w_N:=\dd\nu_N^*/\dd\mu$, $w^*:=\dd\nu^*/\dd\mu$,
    the density of $\Pi\varsigma=m_N\nu_N^*-m^*\nu^*$ with respect to $\mu$ is
    $\psi:=w_Nm_N-w^*m^*$, so that $D_\varsigma=\int|\psi|\dd\mu$. -/)]
noncomputable def linDensity (f' : Lp ℝ 2 Q.fst) (lam : ℝ) {N : ℕ} (ω : Fin N → X × ℝ)
    (ρN ρs : Measure (ℝ × Z)) : Z → ℝ :=
  mixDensity (hiddenMarginal ρN) (hiddenMarginal ρs) (empCoeff Φ ω lam ρN) (popCoeff Φ Q f' lam ρs)

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- The confidence radius `η'_N = 2 E_* \Rad_N(Φ) + E_* √(2 log(4/δ)/N)` of `lem:GN` at level
`δ/2`, for the residual class. -/
@[blueprint "def:eta-prime"
  (statement := /-- $\eta_N':=2E_*\Rad_N(\Phi)+E_*\sqrt{2\log(4/\delta)/N}$, the bound of
    Lemma~\ref{lem:GN} with $\delta_1=\delta/2$; under Lemma~\ref{lem:tanh-complexity},
    $\eta'_N\le E_*D'(\delta)/\sqrt N$ with
    $D'(\delta)=2C_{\mathrm P}\sqrt{m+1}+\sqrt{2\log(4/\delta)}$. -/)]
noncomputable def etaPrime (E R : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  2 * E * R + E * √(2 * Real.log (4 / δ) / N)

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- The confidence radius `η''_N = 2 \Rad_N(Ψ) + √(2 log(4/δ)/N)` of `lem:HN` at level `δ/2`. -/
@[blueprint "def:eta-double-prime"
  (statement := /-- $\eta_N'':=2\Rad_N(\Psi)+\sqrt{2\log(4/\delta)/N}$, the bound of
    Lemma~\ref{lem:HN} with $\delta_2=\delta/2$; under Lemma~\ref{lem:psi-complexity},
    $\eta''_N\le D''(\delta)/\sqrt N$ with
    $D''(\delta)=2C'_{\mathrm P}\sqrt{m+1}+\sqrt{2\log(4/\delta)}$. -/)]
noncomputable def etaDoublePrime (R' : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  2 * R' + √(2 * Real.log (4 / δ) / N)

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- The constant `c_1 = max{1, 1/λ, M_*/√β}` with `M_* = Ymax/λ`. -/
@[blueprint "def:c-one"
  (statement := /-- $c_1:=\max\{1,1/\lambda,M_*/\sqrt\beta\}$ with $M_*=\Ymax/\lambda$. -/)]
noncomputable def cOne (lam β Ymax : ℝ) : ℝ :=
  max 1 (max (1 / lam) (Ymax / lam / √β))

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- The constant `c_1 = max{1, 1/λ, M₁/√β}` for a general pointwise bound `M₁` on the
population coefficient `m*` (`cOne lam β Ymax = cOne' lam β (Ymax/λ)` is the instance
`M₁ = M_* = Ymax/λ` of `lem:pop-coeff-bound`; `M₁ = B_∞` under the sup-norm assumption, or
`M₁ = c_u/√λ` from `lem:sqrt-lambda-sup`, give the improved joint schedules). -/
@[blueprint "def:c-one-general"
  (statement := /-- For a bound $\sup_z|m^*(z)|\le M_1$ on the population coefficient,
    $c_1(M_1):=\max\{1,1/\lambda,M_1/\sqrt\beta\}$; the constant $c_1$ of
    Theorem~
ef{thm:m3-double-prime} is $c_1(M_*)$ with $M_*=\Ymax/\lambda$. -/)]
noncomputable def cOne' (lam β M₁ : ℝ) : ℝ :=
  max 1 (max (1 / lam) (M₁ / √β))

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- `cOne` is the instance `M₁ = Ymax/λ` of `cOne'`. -/
theorem cOne_eq_cOne' (lam β Ymax : ℝ) : cOne lam β Ymax = cOne' lam β (Ymax / lam) := rfl

/-- The event `Ω_δ = {G_N ≤ η'} ∩ {H_N ≤ η''}` on which the deterministic bounds hold. -/
@[blueprint "def:good-event"
  (statement := /-- $\Omega_\delta:=\{G_N\le\eta_N'\}\cap\{H_N\le\eta_N''\}$;
    $\Prob(\Omega_\delta)\ge1-\delta$ by Lemmas~\ref{lem:GN} and~\ref{lem:HN}. -/)]
def linGoodEvent (e : X × ℝ → ℝ) (η' η'' : ℝ) {N : ℕ} : Set (Fin N → X × ℝ) :=
  {ω | residualDev Φ Q e ω ≤ η' ∧ productDev Φ Q ω ≤ η''}

end Notation

/-! ### The two fixed classes as features on `X × ℝ` -/

section Lifts

variable (Φ : Feature X Z)

/-- The feature class `{φ_z}` viewed on `X × ℝ` (ignoring the label). -/
def Feature.fstLift : Feature (X × ℝ) Z where
  φ z p := Φ z p.1
  measurable := Φ.measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  abs_le_one z p := Φ.abs_le_one z p.1

@[simp] theorem Feature.fstLift_apply (z : Z) (p : X × ℝ) : Φ.fstLift z p = Φ z p.1 := rfl

/-- The product class `Ψ = {φ_z φ_{z'}}` viewed on `X × ℝ`, indexed by `Z × Z`. -/
def Feature.prodLift : Feature (X × ℝ) (Z × Z) where
  φ q p := Φ q.1 p.1 * Φ q.2 p.1
  measurable := (Φ.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (Φ.measurable.comp (measurable_fst.snd.prodMk measurable_snd.fst))
  abs_le_one q p := by
    rw [abs_mul]
    exact mul_le_one₀ (Φ.abs_le_one _ _) (abs_nonneg _) (Φ.abs_le_one _ _)

@[simp] theorem Feature.prodLift_apply (q : Z × Z) (p : X × ℝ) :
    Φ.prodLift q p = Φ q.1 p.1 * Φ q.2 p.1 := rfl

end Lifts

section LinMeasure

variable (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs] (ρN : Measure (ℝ × Z))
  [IsProbabilityMeasure ρN]

instance : IsFiniteMeasure (linMeasure ρN ρs) := by
  unfold linMeasure; infer_instance

end LinMeasure

/-! ### Haussler's covering hypothesis (`lem:tanh-complexity`) -/

/-- **Lemma `lem:tanh-complexity` (a): the pseudo-dimension of the `tanh` feature class on `ℝ^m`
is at most `m + 1`** (`pdimLE_tanhRidgeClass`: the affine class has pseudo-dimension `m + 1` by
the linear-dependence argument of the paper, and composition with the strictly increasing
`tanh` does not increase it). -/
@[blueprint "lem:tanh-complexity-pdim"
  (statement := /-- The pseudo-dimension of the class $\Phi=\{\varphi_z:z\in Z\}$ of $\tanh$
    ridge functions $x\mapsto\tanh(w^\top x-b)$, $(w,b)\in\R^m\times\R$, is at most $m+1$
    (Lemma~\ref{lem:tanh-complexity}(a)); this is Lemma~\ref{lem:tanh-pseudo-dim} for
    $E=\R^m$. -/)]
theorem tanhFeature_pdimLE (m : ℕ) : PdimLE (tanhFeature m).φ (m + 1) :=
  pdimLE_tanhRidgeClass_euclidean m

/-- The `tanh` feature class is totally bounded on every sample (finite pseudo-dimension). -/
theorem tanhFeature_totallyBounded (m N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) :
    TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (tanhFeature m).φ x)) :=
  totallyBounded_of_pdimLE _ x (tanhFeature_pdimLE m) fun z k => (tanhFeature m).abs_le_one z (x k)

/-- **Haussler-type covering hypothesis**: an `N`-free bound
`N(ε, Φ|_x, L²(P_N)) ≤ (A/ε)^{c(m+1)}` for `0 < ε ≤ 1/2`, every sample size `N` and every
sample `x` in `ℝ^m`.  Haussler's theorem (Anthony–Bartlett, Theorem 18.4:
`N(ε, Φ, L¹(P_N)) ≤ e(d+1)(4e/ε)^d` with `d = Pdim Φ ≤ m + 1`, hence
`N(ε, Φ, L²(P_N)) ≤ e(d+1)(8e/ε²)^d ≤ (A/ε)^{2d}` for an absolute `A`) gives it with `c = 2`;
it is the missing ingredient of `lem:tanh-complexity` (b). -/
@[blueprint "def:haussler-covering"
  (statement := /-- For $A>0$ and $c\in\mathbb N$, $\mathrm{HC}(m,A,c)$ is the statement: for
    every $N$, every $x_1,\dots,x_N\in\R^m$ and every $0<\eps\le1/2$,
    $\mathcal N(\eps,\Phi,L_2(P_N))\le(A/\eps)^{c(m+1)}$. Haussler's bound gives
    $\mathrm{HC}(m,A,2)$ with an absolute $A$. -/)]
def HausslerCovering (m : ℕ) (A : ℝ) (c : ℕ) : Prop :=
  ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ((coveringNumber (tanhFeature_totallyBounded m N x) ε : ℕ) : ℝ) ≤ (A / ε) ^ (c * (m + 1))

end LeanTends2Ridgelet
