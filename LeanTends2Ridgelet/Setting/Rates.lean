import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.RegularizationLimit

/-!
# Setting of the convergence-rate section

Section 10 (Convergence rates for the regularization limit) of the paper: the definitions.

* `T₀ = S_{ν₀}* S_{ν₀}` on `L²(ν₀)` (`T₀`, positive with `‖T₀‖ ≤ 1`), the Tikhonov solution
  `u_λ = S_{ν₀}* (K_{ν₀} + λ)⁻¹ f = (T₀ + λ)⁻¹ S_{ν₀}* f` (`tikhonovSolution`; the two
  expressions agree by the push-through identity `push_through`);
* the source condition (SC$_a$) of order `a` with source norm `G` (`SourceCondition`), for
  `a ∈ {1/2, 1}`: `f = K_{ν₀} g` (equivalently `u† = S_{ν₀}* g`) with `‖g‖ ≤ G`, resp.
  `f = S_{ν₀} T₀ g₀` (equivalently `u† = T₀ g₀`) with `‖g₀‖ ≤ G`.  The paper states the
  condition for every `a > 0` through the spectral power `T₀^a`; Mathlib's continuous
  functional calculus is available only for operators on *complex* Hilbert spaces, so the
  fractional powers of the operator `T₀` on the real space `L²(ν₀)` are not available and the
  formalization covers the two orders that have an operator-theoretic description without
  spectral calculus (`ran T₀^{1/2} = ran S_{ν₀}*`).  Since `ran S_{ν₀}* ⊆ (ker S_{ν₀})ᗮ`, the
  source condition contains (R) and identifies the source element with the canonical ridgelet
  transform (`canonicalRidgelet_eq_of_sourceCondition`);
* the uniform sup-norm bound (S$_\infty$) for a family of regularizations (`SupNormBound`):
  every minimizer of `ℱ_{λ,β}` with `(λ, β)` in the family has `|m*| ≤ B∞` everywhere;
* the weighted coefficient function `v = w m*` and the function `(w − 1) m*` as elements of
  `L²(ν₀)` (`weightedCoeffLp`, `weightDeviationLp`; they are bounded for every choice of the
  parameters, so no hypothesis on `ρ` is needed), and the weight deviation
  `Ξ = ‖(w − 1) m*‖_{L²(ν₀)}` (`weightDeviation`), the whole contribution of the learned base
  measure to the rate, with `w = dν*/dν₀` and `m* = −s*/λ` the everywhere-defined versions
  `hiddenDensity` and `meanAmpFun` of `Setting/RegularizationLimit`;
* the constants `C₁`, `C₁'`, `C₂` of the rate corollaries (`sinfConst`, `sinfDensityConst`,
  `highTempConst`), the schedule `λ_N = N^{−1/p}` of the joint schedules (`scheduleLam`) and
  the statistical constant `C_stat(m, δ)` (`statConst`).
-/

namespace LeanTends2Ridgelet

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### An auxiliary fact on `L²` -/

section LpAux

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A measurable function bounded by `C` is in `L²` of a finite measure. -/
theorem memLp_two_of_forall_abs_le [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

end LpAux

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]

section Operators

variable (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- The operator `T₀ = S_{ν₀}* S_{ν₀}` on `L²(ν₀)`: positive semidefinite with `‖T₀‖ ≤ 1`
(`T₀_isPositive`, `norm_T₀_le`). -/
@[blueprint "def:T0"
  (statement := /-- On $L^2(\nu_0)$ let $T_0:=S_{\nu_0}^*S_{\nu_0}$. It is positive semidefinite
    with $\langle T_0u,u\rangle=\|S_{\nu_0}u\|^2$ and $\|T_0\|\le1$. -/)]
noncomputable def T₀ : Lp ℝ 2 ν₀ →L[ℝ] Lp ℝ 2 ν₀ :=
  synthesisAdjoint Φ P ν₀ ∘L synthesis Φ P ν₀

theorem T₀_apply (u : Lp ℝ 2 ν₀) : T₀ Φ P ν₀ u = synthesisAdjoint Φ P ν₀ (synthesis Φ P ν₀ u) :=
  rfl

/-- `⟪T₀ u, u⟫ = ‖S_{ν₀} u‖²`. -/
theorem inner_T₀_eq_norm_sq (u : Lp ℝ 2 ν₀) : ⟪T₀ Φ P ν₀ u, u⟫ = ‖synthesis Φ P ν₀ u‖ ^ 2 := by
  rw [T₀_apply, synthesisAdjoint, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

/-- `T₀` is a positive operator. -/
@[blueprint "lem:T0-positive"
  (statement := /-- $T_0=S_{\nu_0}^*S_{\nu_0}$ is self-adjoint and positive semidefinite with
    $\langle T_0u,u\rangle=\|S_{\nu_0}u\|^2$, and $\|T_0\|\le1$. -/)]
theorem T₀_isPositive : (T₀ Φ P ν₀).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (synthesis Φ P ν₀)

theorem T₀_isSelfAdjoint : IsSelfAdjoint (T₀ Φ P ν₀) := (T₀_isPositive Φ P ν₀).isSelfAdjoint

theorem norm_T₀_le : ‖T₀ Φ P ν₀‖ ≤ 1 :=
  calc ‖T₀ Φ P ν₀‖ ≤ ‖synthesisAdjoint Φ P ν₀‖ * ‖synthesis Φ P ν₀‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_synthesisAdjoint_le Φ P ν₀) (norm_synthesis_le Φ P ν₀)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The Tikhonov solution for the fixed base measure,
`u_λ = S_{ν₀}* (K_{ν₀} + λ)⁻¹ f = R_{λ,ν₀} f`; by the push-through identity it is the solution
of `(T₀ + λ) u_λ = S_{ν₀}* f`. -/
@[blueprint "def:tikhonov-solution"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$,
    $u_\lambda:=(T_0+\lambda)^{-1}S_{\nu_0}^*f=S_{\nu_0}^*(K_{\nu_0}+\lambda)^{-1}f=\Rlam{\nu_0}f$;
    the two expressions agree by the push-through identity (Lemma~\ref{lem:operators}(4)). -/)]
noncomputable def tikhonovSolution (lam : ℝ) (f : Lp ℝ 2 P) : Lp ℝ 2 ν₀ :=
  synthesisAdjoint Φ P ν₀ (kernelResolvent Φ P ν₀ lam f)

/-- **The source condition (SC$_a$) of order `a` with source norm `G`**, for `a ∈ {1/2, 1}`:
`f = K_{ν₀} g` with `‖g‖_{L²(P)} ≤ G` (order `1/2`; equivalently `u† = S_{ν₀}* g`), or
`f = S_{ν₀} T₀ g₀` with `‖g₀‖_{L²(ν₀)} ≤ G` (order `1`; equivalently `u† = T₀ g₀`).  Both
contain (R).  See the module docstring for the restriction to these two orders. -/
@[blueprint "def:source-condition"
  (statement := /-- \textbf{(SC$_a$)} \emph{Source condition of order $a>0$.} There is
    $g_0\in L^2(\nu_0)$ with $u^\dagger=T_0^ag_0$. Since
    $\ran T_0^a\subset\overline{\ran T_0}=(\ker S_{\nu_0})^\perp$, such a $u^\dagger$ automatically
    satisfies the minimum-norm condition, and (SC$_a$) contains (R) ($f=S_{\nu_0}u^\dagger$).
    For $a=1/2$, $\ran T_0^{1/2}=\ran S_{\nu_0}^*$, so (SC$_{1/2}$) is equivalent to
    $u^\dagger=S^*g$ with $g\in L^2(P_X)$, i.e.\ to $f=K_{\nu_0}g$.
    (In Lean the condition is formalized for $a\in\{1/2,1\}$ with a bound $G$ on the norm of the
    source element: $f=K_{\nu_0}g$, $\|g\|\le G$, resp.\ $f=S_{\nu_0}T_0g_0$, $\|g_0\|\le G$; the
    spectral power $T_0^a$ of an operator on a real Hilbert space is not available in
    Mathlib.) -/)]
def SourceCondition (f : Lp ℝ 2 P) (a G : ℝ) : Prop :=
  (a = 1 / 2 ∧ ∃ g : Lp ℝ 2 P, ‖g‖ ≤ G ∧ synthesis Φ P ν₀ (synthesisAdjoint Φ P ν₀ g) = f) ∨
  (a = 1 ∧ ∃ g₀ : Lp ℝ 2 ν₀, ‖g₀‖ ≤ G ∧ synthesis Φ P ν₀ (T₀ Φ P ν₀ g₀) = f)

end Operators

section Minimizer

variable (f : Lp ℝ 2 P) (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **The uniform sup-norm bound (S$_\infty$)** for the family `S` of regularization parameters
`(λ, β)`: every minimizer `ρ` of `ℱ_{λ,β}` with `(λ, β) ∈ S` satisfies `|m*_{λ,β}(z)| ≤ B∞` for
every `z` (the minimizer is unique, so this quantifies over all minimizers). -/
@[blueprint "def:sinf"
  (statement := /-- \textbf{(S$_\infty$)} \emph{Uniform sup-norm bound.} For the family of
    $(\lambda,\beta)$ under consideration (for instance $\lambda\le\lambda_0$,
    $\kappa\le\kappa_0$), $\sup_{(\lambda,\beta)}\sup_{z\in Z}|m^*_{\lambda,\beta}(z)|\le B_\infty
    <\infty$, where $m^*_{\lambda,\beta}$ is the conditional mean amplitude of the minimizer of
    $\calF_{\lambda,\beta}$. -/)]
def SupNormBound (S : Set (ℝ × ℝ)) (B : ℝ) : Prop :=
  ∀ p ∈ S, ∀ ρ : Measure (ℝ × Z), IsProbabilityMeasure ρ →
    klDiv ρ (gibbsRef p.1 p.2 ν₀) ≠ ⊤ →
    (∀ ρ' ∈ Domain p.1 p.2 ν₀, freeEnergy Φ P f p.1 p.2 ν₀ ρ ≤ freeEnergy Φ P f p.1 p.2 ν₀ ρ') →
    ∀ z, |meanAmpFun Φ P f p.1 ρ z| ≤ B

/-! ### Boundedness of `m_ρ`, `w` and their products (no hypotheses on `ρ`) -/

variable (lam β : ℝ) (ρ : Measure (ℝ × Z))

omit [IsProbabilityMeasure ν₀] in
/-- `|m_ρ(z)| ≤ ‖r_ρ‖/|λ|` for every `z` and every `λ` (from `|S* r (z)| ≤ ‖r‖`). -/
theorem abs_meanAmpFun_le_norm_div (z : Z) :
    |meanAmpFun Φ P f lam ρ z| ≤ ‖residualLp Φ P f ρ‖ / |lam| := by
  unfold meanAmpFun
  rw [abs_div, abs_neg]
  exact div_le_div_of_nonneg_right (abs_analysis_le Φ P _ z) (abs_nonneg _)

omit [IsProbabilityMeasure ν₀] in
/-- The density `w = e^{κ m²/2}/Z̃` is bounded, for every choice of the parameters. -/
theorem abs_hiddenDensity_le_bound (z : Z) :
    |hiddenDensity Φ P f ν₀ lam β ρ z| ≤
      Real.exp (|lam / β / 2| * (‖residualLp Φ P f ρ‖ / |lam|) ^ 2) /
        |hiddenPartition Φ P f ν₀ lam β ρ| := by
  unfold hiddenDensity
  rw [abs_div, abs_of_pos (Real.exp_pos _)]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  calc lam / β / 2 * meanAmpFun Φ P f lam ρ z ^ 2
      ≤ |lam / β / 2| * meanAmpFun Φ P f lam ρ z ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |lam / β / 2| * (‖residualLp Φ P f ρ‖ / |lam|) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_meanAmpFun_le_norm_div Φ P f lam ρ z) 2

/-- `v = w m_ρ ∈ L²(ν₀)`, being bounded and measurable. -/
theorem memLp_hiddenDensity_mul_meanAmpFun :
    MemLp (fun z => hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z) 2 ν₀ := by
  set Cw := Real.exp (|lam / β / 2| * (‖residualLp Φ P f ρ‖ / |lam|) ^ 2) /
    |hiddenPartition Φ P f ν₀ lam β ρ| with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  refine MemLp.of_bound ((measurable_hiddenDensity Φ P f ν₀ ρ).mul
    (measurable_meanAmpFun Φ P f ρ)).aestronglyMeasurable (Cw * (‖residualLp Φ P f ρ‖ / |lam|))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_hiddenDensity_le_bound Φ P f ν₀ lam β ρ z)
    (abs_meanAmpFun_le_norm_div Φ P f lam ρ z) (abs_nonneg _) hCw0

/-- `(w − 1) m_ρ ∈ L²(ν₀)`, being bounded and measurable. -/
theorem memLp_hiddenDensity_sub_one_mul_meanAmpFun :
    MemLp (fun z => (hiddenDensity Φ P f ν₀ lam β ρ z - 1) * meanAmpFun Φ P f lam ρ z) 2 ν₀ := by
  set Cw := Real.exp (|lam / β / 2| * (‖residualLp Φ P f ρ‖ / |lam|) ^ 2) /
    |hiddenPartition Φ P f ν₀ lam β ρ| with hCw
  have hCw0 : 0 ≤ Cw + 1 := by positivity
  refine MemLp.of_bound (((measurable_hiddenDensity Φ P f ν₀ ρ).sub_const 1).mul
    (measurable_meanAmpFun Φ P f ρ)).aestronglyMeasurable
    ((Cw + 1) * (‖residualLp Φ P f ρ‖ / |lam|)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul ((abs_sub _ _).trans ?_) (abs_meanAmpFun_le_norm_div Φ P f lam ρ z)
    (abs_nonneg _) hCw0
  rw [abs_one]
  exact add_le_add (abs_hiddenDensity_le_bound Φ P f ν₀ lam β ρ z) le_rfl

/-- **The weighted coefficient function** `v = w m*` as an element of `L²(ν₀)`
(eq. (v-def) of the paper): the density of the coefficient measure `Πρ* = m* ν* = v ν₀` with
respect to the reference measure. -/
@[blueprint "def:weighted-coeff"
  (statement := /-- $v:=w\,m^*\in L^2(\nu_0)$, where $w=\dd\nu^*/\dd\nu_0$ and $m^*=m_{\rho^*}$;
    $v$ is bounded, and $\Pi\rho^*=m^*\nu^*=v\,\nu_0$. -/)]
noncomputable def weightedCoeffLp : Lp ℝ 2 ν₀ :=
  (memLp_hiddenDensity_mul_meanAmpFun Φ P f ν₀ lam β ρ).toLp
    fun z => hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z

theorem coeFn_weightedCoeffLp :
    (weightedCoeffLp Φ P f ν₀ lam β ρ : Z → ℝ) =ᵐ[ν₀]
      fun z => hiddenDensity Φ P f ν₀ lam β ρ z * meanAmpFun Φ P f lam ρ z :=
  MemLp.coeFn_toLp _

/-- The function `(w − 1) m*` as an element of `L²(ν₀)`; its norm is `Ξ`. -/
noncomputable def weightDeviationLp : Lp ℝ 2 ν₀ :=
  (memLp_hiddenDensity_sub_one_mul_meanAmpFun Φ P f ν₀ lam β ρ).toLp
    fun z => (hiddenDensity Φ P f ν₀ lam β ρ z - 1) * meanAmpFun Φ P f lam ρ z

theorem coeFn_weightDeviationLp :
    (weightDeviationLp Φ P f ν₀ lam β ρ : Z → ℝ) =ᵐ[ν₀]
      fun z => (hiddenDensity Φ P f ν₀ lam β ρ z - 1) * meanAmpFun Φ P f lam ρ z :=
  MemLp.coeFn_toLp _

/-- **The weight deviation** `Ξ = ‖(w − 1) m*‖_{L²(ν₀)}`, with `w = dν*/dν₀` (`hiddenDensity`)
and `m* = −s*/λ` (`meanAmpFun`). -/
@[blueprint "def:Xi"
  (statement := /-- $\Xi:=\|(w-1)m^*\|_{L^2(\nu_0)}$, where $w=\dd\nu^*/\dd\nu_0$ and
    $m^*=m_{\rho^*}$; $\Xi$ is the whole contribution of the learned base measure to the
    rate. -/)]
noncomputable def weightDeviation : ℝ :=
  ‖weightDeviationLp Φ P f ν₀ lam β ρ‖

theorem weightDeviation_nonneg : 0 ≤ weightDeviation Φ P f ν₀ lam β ρ := norm_nonneg _

/-- `Ξ` as the `L²(ν₀)` seminorm of the function `(w − 1) m*`. -/
theorem weightDeviation_eq_toReal_eLpNorm :
    weightDeviation Φ P f ν₀ lam β ρ =
      (eLpNorm (fun z => (hiddenDensity Φ P f ν₀ lam β ρ z - 1) * meanAmpFun Φ P f lam ρ z)
        2 ν₀).toReal :=
  Lp.norm_toLp _ _

end Minimizer

/-! ### The schedule `λ_N = N^{−1/p}` and the statistical constant `C_stat` -/

/-- The schedule `λ_N = N^{−1/p}`: `p = 4(a+2)` in `thm:joint-schedule`, `p = 2(a+3)` in
`cor:joint-schedule-improved` (iii). -/
@[blueprint "def:schedule-lambda"
  (statement := /-- $\lambda_N:=N^{-1/p}$ for $p>0$; $p=4(a+2)$ in
    Theorem~\ref{thm:joint-schedule}, $p=2(a+3)$ in
    Corollary~\ref{cor:joint-schedule-improved}(iii). -/)]
noncomputable def scheduleLam (p : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / p))

/-- The statistical constant of `eq:C-stat`,
`C_stat(m, δ) = √(2[4C_P√(m+1) + √(½ log(4/δ))]) + 2C_P√(m+1) + √(2 log(4/δ))`. -/
@[blueprint "def:C-stat"
  (statement := /-- $C_{\mathrm{stat}}(m,\delta):=\sqrt{2\bigl[4C_{\mathrm P}\sqrt{m+1}
    +\sqrt{\tfrac12\log\tfrac4\delta}\bigr]}+2C_{\mathrm P}\sqrt{m+1}
    +\sqrt{2\log\tfrac4\delta}$. -/)]
noncomputable def statConst (C : ℝ) (m : ℕ) (δ : ℝ) : ℝ :=
  √(2 * (4 * C * √((m : ℝ) + 1) + √(1 / 2 * Real.log (4 / δ)))) + 2 * C * √((m : ℝ) + 1) +
    √(2 * Real.log (4 / δ))

/-! ### The constants of the rate corollaries -/

/-- The constant `C₁` of `cor:rate-sinf`, for the sup-norm bound `B = B∞`, `U = ‖u†‖` and
`κ ≤ κ₀`: `C₁ = ½ (B² e^{κ₀ B²/2} + U²) e^{κ₀ U²/4} U`. -/
@[blueprint "def:C1"
  (statement := /-- $C_1:=\frac12\bigl(B_\infty^2e^{\kappa_0B_\infty^2/2}+\|u^\dagger\|^2\bigr)
    e^{\kappa_0\|u^\dagger\|^2/4}\|u^\dagger\|$. -/)]
noncomputable def sinfConst (B U κ₀ : ℝ) : ℝ :=
  1 / 2 * (B ^ 2 * Real.exp (κ₀ * B ^ 2 / 2) + U ^ 2) * Real.exp (κ₀ * U ^ 2 / 4) * U

/-- The constant `C₁'` of `cor:rate-sinf`: `C₁' = ½ (B² e^{κ₀ B²/2} + U²)`. -/
@[blueprint "def:C1-prime"
  (statement := /-- $C_1':=\frac12\bigl(B_\infty^2e^{\kappa_0B_\infty^2/2}
    +\|u^\dagger\|^2\bigr)$. -/)]
noncomputable def sinfDensityConst (B U κ₀ : ℝ) : ℝ :=
  1 / 2 * (B ^ 2 * Real.exp (κ₀ * B ^ 2 / 2) + U ^ 2)

/-- The constant `C₂` of `cor:rate-high-temperature`, for `U = ‖u†‖`, `β ≥ β₀` and `κ ≤ κ₀`,
with `ζ₀₀ = κ₀ U²/2`: `C₂ = U³ e^{ζ₀₀/2} max{(e^{ζ₀₀}/8) exp(e^{ζ₀₀} U²/(8β₀)), 1/2}`. -/
@[blueprint "def:C2"
  (statement := /-- With $\zeta_{0,0}:=\frac{\kappa_0}2\|u^\dagger\|^2$,
    $C_2:=\|u^\dagger\|^3e^{\zeta_{0,0}/2}\max\Bigl\{\frac{e^{\zeta_{0,0}}}8
    \exp\Bigl(\frac{e^{\zeta_{0,0}}\|u^\dagger\|^2}{8\beta_0}\Bigr),\ \frac12\Bigr\}$. -/)]
noncomputable def highTempConst (U β₀ κ₀ : ℝ) : ℝ :=
  U ^ 3 * Real.exp (κ₀ * U ^ 2 / 2 / 2) *
    max (Real.exp (κ₀ * U ^ 2 / 2) / 8 *
      Real.exp (Real.exp (κ₀ * U ^ 2 / 2) * U ^ 2 / (8 * β₀))) (1 / 2)

end LeanTends2Ridgelet
