import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Feature
import LeanTends2Ridgelet.Setting.Tanh
import LeanTends2Ridgelet.Setting.Resolvent

/-!
# Heavy-tailed hidden laws: the setting (Section 12)

Definitions for Section 12 of the paper (heavy-tailed hidden laws and Sobolev-type
representability), in the one-dimensional case `m = 1` with the tanh activation:

* the kernel function `k_ν(x, x') = ∫ φ_z(x) φ_z(x') ν(dz)` of a feature map
  (`Feature.kernelFun`) and the one-dimensional tanh feature `tanhFeature1`,
  `φ_{(w,b)}(x) = tanh(wx − b)` on `Z = ℝ × ℝ`;
* the constants `c_α = α/(1+α)`, `ℓ_α = (1+α)/α`, `M_L = (L^α − L^{−α})/α`, `Z_L = 4 L M_L`
  of `eq:ht-constants` and `lem:normalizing-L`;
* the box `B_L`, the annulus `{1/L ≤ |w| ≤ L}` and the truncated homogeneous law `ν_0^{(L)}`
  (`def:truncated-law`), the kernel `K^{(L)} = k_{ν_0^{(L)}}` of the tanh feature;
* the sign feature `sgn(x − t)`, the uniform threshold law `U[−ℓ_α, ℓ_α]`, the input law
  `P_X = U[−1, 1]` and the limit kernel `K^{(∞)}(x, x') = 1 − c_α |x − x'|`
  (`thm:kernel-limit`, `rem:sign-network`);
* the auxiliary functions `s coth s` (extended by `1` at `s = 0`), `I_α`, `J_α`, `D_α`,
  `Ψ_L`, `E_L`, `ℰ_L` of `prop:kernel-decomposition` and `lem:bias-truncation`;
* the probability-measure instances for `P_X` and `ϖ` (the latter under `Fact (0 < α)`);
* the five terms `T₁, …, T₅` of `eq:kernel-difference` and the constant `C_α` of `eq:eps-L`
  (`thm:kernel-limit`);
* the clamped law `ν_0^{[L]} = ν_0^{(max L 2)}` (`truncatedLawMax`), the limiting regularized
  ridgelet transform `R^{(∞)}_λ f = S*(K^{(∞)} + λ)⁻¹ f` (`RinfLam`) and the limiting canonical
  ridgelet transform `u†_∞ = S* g` (`uInf`) of `thm:limit-ridgelet`;
* the limit kernel operator on functions `Kinf`, the operator `Tabs`, the derivative
  `KinfDeriv`, the even roots `κ^e_j` of `κ tan κ = α` (`kappaEven`), the ordered `κ_(k)`
  (`kappa`), the eigenvalues `μ_k = c_α/κ_(k)²` (`mu`) and the window `k_max` of
  `thm:limit-spectrum` and `thm:finite-L-window`;
* the min-max values `rayleighInf`, `minmaxEigen` of a bounded operator on a real Hilbert
  space (`thm:finite-L-window` (a)).

The theorems are in `LeanTends2Ridgelet.HeavyTail.*` (`BiasIntegral`, `KernelLimit`,
`Spectrum`, `OrderOfLimitsL`, ...).
-/

namespace LeanTends2Ridgelet

open MeasureTheory
open scoped ENNReal Real

/-! ### The kernel function of a feature map and the one-dimensional tanh feature -/

/-- The integral kernel `k_ν(x, x') = ∫ φ_z(x) φ_z(x') ν(dz)` of the kernel operator
`K_ν = S_ν S_ν*` of a feature map `Φ` and a hidden law `ν`. -/
@[blueprint "def:ht-kernel-function"
  (statement := /-- For a feature map $\varphi$ and $\nu\in\calP(Z)$, the \emph{kernel function}
    is $K_\nu(x,x'):=\int\varphi_z(x)\varphi_z(x')\,\nu(\dd z)$, the integral kernel of
    $K_\nu=S_\nu S_\nu^*$ (Definition~\ref{def:kernel-operator}). -/)]
noncomputable def Feature.kernelFun {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (Φ : Feature X Z) (ν : Measure Z) (x x' : X) : ℝ :=
  ∫ z, Φ z x * Φ z x' ∂ν

/-- The one-dimensional tanh feature `φ_{(w,b)}(x) = tanh(wx − b)` of Section 12 (assumption
(A3) with `m = 1`), on `X = ℝ` and `Z = ℝ × ℝ`. -/
@[blueprint "def:ht-tanh-feature"
  (statement := /-- (Conventions of Section~\ref{sec:heavy-tail}.) $m=1$, the hidden parameter
    is $z=(w,b)\in Z=\R^2$ and $\varphi_z(x)=\tanh(wx-b)$; this is a feature map in the sense
    of Definition~\ref{def:feature}. -/)]
noncomputable def tanhFeature1 : Feature ℝ (ℝ × ℝ) where
  φ z x := Real.tanh (z.1 * x - z.2)
  measurable := by
    apply Continuous.measurable
    apply Real.continuous_tanh.comp
    exact ((continuous_fst.fst).mul continuous_snd).sub continuous_fst.snd
  abs_le_one z x := Real.abs_tanh_le_one _

/-- Unfolding `tanhFeature1`: `tanhFeature1 (w, b) x = tanh(w x − b)`. -/
@[simp] theorem tanhFeature1_apply (z : ℝ × ℝ) (x : ℝ) :
    tanhFeature1 z x = Real.tanh (z.1 * x - z.2) := rfl

/-- The tanh feature of (A3) with `m = 1` is the one-dimensional tanh feature under the
identification `ℝ^1 ≅ ℝ`, `w ↦ w 0`. -/
@[blueprint "lem:ht-tanh-feature-one"
  (statement := /-- For $m=1$ the feature $\varphi_{(w,b)}(x)=\tanh(w^\top x-b)$ of
    Definition~\ref{def:tanh-feature} is $\tanh(w_0x_0-b)$ under $\R^1\cong\R$. -/)]
theorem tanhFeature_one_eq_tanhFeature1 (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    tanhFeature 1 (w, b) x = tanhFeature1 (w 0, b) (x 0) := by
  simp [PiLp.inner_apply, mul_comm]

/-! ### Constants -/

/-- The constant `c_α = α / (1 + α)` (`eq:ht-constants`), the coefficient of `|x − x'|` in the
limit kernel. -/
@[blueprint "def:ht-c-alpha"
  (statement := /-- $c_\alpha:=\frac\alpha{1+\alpha}$ \eqref{eq:ht-constants}. -/)]
noncomputable def cAlpha (α : ℝ) : ℝ := α / (1 + α)

/-- The half-width `ℓ_α = 1 / c_α = (1 + α) / α` of the uniform threshold law
(`eq:ht-constants`). -/
@[blueprint "def:ht-ell-alpha"
  (statement := /-- $\ell_\alpha:=\frac1{c_\alpha}=\frac{1+\alpha}\alpha$
    \eqref{eq:ht-constants}. -/)]
noncomputable def ellAlpha (α : ℝ) : ℝ := (1 + α) / α

/-- The constant `M_L = ∫_{1/L}^L w^{α−1} dw = (L^α − L^{−α}) / α` of `lem:normalizing-L`
(real powers). -/
@[blueprint "def:ht-M-L"
  (statement := /-- $M_L:=\int_{1/L}^Lw^{\alpha-1}\dd w=\frac{L^\alpha-L^{-\alpha}}\alpha$
    (Lemma~\ref{lem:normalizing-L}). -/)]
noncomputable def MLconst (α L : ℝ) : ℝ := (L ^ α - L ^ (-α)) / α

/-- The normalizing constant `Z_L = 4 L M_L` of the truncated homogeneous law
(`lem:normalizing-L`). -/
@[blueprint "def:ht-Z-L"
  (statement := /-- $Z_L:=4LM_L=\frac{4L(L^\alpha-L^{-\alpha})}\alpha$, the value of
    $\int_{B_L}|w|^{\alpha-1}\dd w\dd b$ (Lemma~\ref{lem:normalizing-L}). -/)]
noncomputable def ZL (α L : ℝ) : ℝ := 4 * L * MLconst α L

/-! ### The truncated homogeneous law -/

/-- The annulus `{w : 1/L ≤ |w| ≤ L}` in the scale variable. -/
@[blueprint "def:ht-annulus"
  (statement := /-- The annulus $A_L:=\{w\in\R:\ 1/L\le|w|\le L\}$ in the scale variable, so
    that $B_L=A_L\times[-L,L]$. -/)]
def annulusL (L : ℝ) : Set ℝ := {w | 1 / L ≤ |w| ∧ |w| ≤ L}

/-- The box `B_L = {(w, b) : 1/L ≤ |w| ≤ L, |b| ≤ L}` of `def:truncated-law`. -/
@[blueprint "def:ht-box"
  (statement := /-- $B_L:=\{(w,b):\ 1/L\le|w|\le L,\ |b|\le L\}$ \eqref{eq:truncated-law}. -/)]
def boxL (L : ℝ) : Set (ℝ × ℝ) := {p | 1 / L ≤ |p.1| ∧ |p.1| ≤ L ∧ |p.2| ≤ L}

/-- The truncated homogeneous law `ν_0^{(L)}(dw db) = Z_L^{−1} |w|^{α−1} 1_{B_L}(w, b) dw db`
(`def:truncated-law`), with `Z_L = 4 L M_L` (`lem:normalizing-L`).  It is a probability
measure for `0 < α` and `1 ≤ L` (`isProbabilityMeasure_truncatedLaw`). -/
@[blueprint "def:truncated-law"
  (statement := /-- Let $0<\alpha<1$ and $L\ge2$. The \emph{truncated homogeneous law} is
    $\nu_0^{(L)}(\dd w\dd b):=Z_L^{-1}|w|^{\alpha-1}\mathbf 1_{B_L}(w,b)\dd w\dd b$ with
    $B_L=\{(w,b):\ 1/L\le|w|\le L,\ |b|\le L\}$ and $Z_L=\int_{B_L}|w|^{\alpha-1}\dd w\dd b$
    \eqref{eq:truncated-law}. -/)]
noncomputable def truncatedLaw (α L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (boxL L)).withDensity fun p => ENNReal.ofReal (|p.1| ^ (α - 1) / ZL α L)

/-- The kernel `K^{(L)} = K_{ν_0^{(L)}}` of the tanh feature under the truncated homogeneous
law, as a function of `(x, x')`. -/
@[blueprint "def:ht-K-L"
  (statement := /-- $K^{(L)}(x,x'):=K_{\nu_0^{(L)}}(x,x')=\int\tanh(wx-b)\tanh(wx'-b)\,
    \nu_0^{(L)}(\dd w\dd b)$ (Definition~\ref{def:truncated-law}). -/)]
noncomputable def KL (α L : ℝ) : ℝ → ℝ → ℝ := Feature.kernelFun tanhFeature1 (truncatedLaw α L)

/-! ### The sign network and the limit kernel -/

/-- The sign (step) feature `φ_t(x) = sgn(x − t)` with threshold `t ∈ ℝ`, on `X = Z = ℝ`
(`rem:sign-network`); `Real.sign` takes the value `0` at `x = t`. -/
@[blueprint "def:ht-sign-feature"
  (statement := /-- The \emph{sign feature} with threshold $t\in\R$ is
    $\varphi_t(x):=\operatorname{sgn}(x-t)$ ($=0$ at $x=t$), a feature map on
    $Z=\calX=\R$ (Remark~\ref{rem:sign-network}). -/)]
noncomputable def signFeature : Feature ℝ ℝ where
  φ t x := Real.sign (x - t)
  measurable := by
    have h : Function.uncurry (fun t x : ℝ => Real.sign (x - t)) =
        fun p : ℝ × ℝ => if p.2 - p.1 < 0 then (-1 : ℝ) else if 0 < p.2 - p.1 then 1 else 0 := by
      ext p; rfl
    rw [h]
    have hm : Measurable fun p : ℝ × ℝ => p.2 - p.1 := measurable_snd.sub measurable_fst
    refine Measurable.ite (measurableSet_lt hm measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  abs_le_one t x := by
    rcases Real.sign_apply_eq (x - t) with h | h | h <;> simp [h]

/-- Unfolding `signFeature`: `signFeature t x = sgn(x − t)`. -/
@[simp] theorem signFeature_apply (t x : ℝ) : signFeature t x = Real.sign (x - t) := rfl

/-- The uniform threshold law `ϖ = U[−ℓ_α, ℓ_α]` (`rem:sign-network`), the normalized Lebesgue
measure `dt / (2 ℓ_α)` on `[−ℓ_α, ℓ_α]`. -/
@[blueprint "def:ht-uniform-threshold"
  (statement := /-- $\varpi:=U[-\ell_\alpha,\ell_\alpha]$, the uniform law
    $\frac{\dd t}{2\ell_\alpha}$ on $[-\ell_\alpha,\ell_\alpha]$
    (Remark~\ref{rem:sign-network}). -/)]
noncomputable def uniformThreshold (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * ellAlpha α)) • volume.restrict (Set.Icc (-ellAlpha α) (ellAlpha α))

/-- The input law `P_X = U[−1, 1]`, `P_X(dx) = ½ dx` on `[−1, 1]` (conventions of Section 12). -/
@[blueprint "def:ht-P-X"
  (statement := /-- (Conventions of Section~\ref{sec:heavy-tail}.) $\calX=[-1,1]$ and
    $P_X(\dd x)=\frac12\dd x$ on $[-1,1]$, so that (A1) holds with $R_X=1$. -/)]
noncomputable def PX : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1) 1)

/-- The limit kernel `K^{(∞)}(x, x') = 1 − c_α |x − x'|` of `thm:kernel-limit`, the
random-feature kernel of the sign network with uniform threshold (`rem:sign-network`). -/
@[blueprint "def:ht-kernel-infty"
  (statement := /-- $K^{(\infty)}(x,x'):=1-c_\alpha|x-x'|=1-\frac\alpha{1+\alpha}|x-x'|$
    (Theorem~\ref{thm:kernel-limit}). -/)]
noncomputable def kernelInf (α : ℝ) (x x' : ℝ) : ℝ := 1 - cAlpha α * |x - x'|

/-! ### Auxiliary functions of the explicit decomposition -/

/-- The function `s ↦ s coth s = s cosh s / sinh s`, extended by its limit `1` at `s = 0`.
The bias integral `∫ [1 − tanh(u₁ − b) tanh(u₂ − b)] db` equals `2 xcoth (u₁ − u₂)`
(`lem:bias-integral`). -/
@[blueprint "def:ht-xcoth"
  (statement := /-- $s\coth s=\frac{s\cosh s}{\sinh s}$ for $s\ne0$, extended by its limit
    $1$ at $s=0$ (the value of the bias integral \eqref{eq:bias-integral-2} divided by
    $2$). -/)]
noncomputable def xcoth (s : ℝ) : ℝ :=
  if s = 0 then 1 else s * Real.cosh s / Real.sinh s

/-- The function `I_α(S) = ∫_0^S (s coth s − 1) s^{α−1} ds` of `eq:I-alpha`. -/
@[blueprint "def:ht-I-alpha"
  (statement := /-- $I_\alpha(S):=\int_0^S(s\coth s-1)s^{\alpha-1}\dd s$ for $S>0$
    \eqref{eq:I-alpha}. -/)]
noncomputable def Ialpha (α S : ℝ) : ℝ := ∫ s in (0 : ℝ)..S, (xcoth s - 1) * s ^ (α - 1)

/-- The function `J_α(S) = ∫_0^S 2 s^α / (e^{2s} − 1) ds` of `eq:I-alpha`. -/
@[blueprint "def:ht-J-alpha"
  (statement := /-- $J_\alpha(S):=\int_0^S\frac{2s^\alpha}{e^{2s}-1}\dd s$
    \eqref{eq:I-alpha}. -/)]
noncomputable def Jalpha (α S : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..S, 2 * s ^ α / (Real.exp (2 * s) - 1)

/-- The constant `D_α = ∫_0^∞ 2 s^α / (e^{2s} − 1) ds` of `eq:ht-constants`
(`= 2^{−α} Γ(1+α) ζ(1+α)`). -/
@[blueprint "def:ht-D-alpha"
  (statement := /-- $D_\alpha:=\int_0^\infty\frac{2s^\alpha}{e^{2s}-1}\dd s
    =2^{-\alpha}\Gamma(1+\alpha)\zeta(1+\alpha)$ \eqref{eq:ht-constants}. -/)]
noncomputable def Dalpha (α : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), 2 * s ^ α / (Real.exp (2 * s) - 1)

/-- The function `Ψ_L(d) = ∫_{1/L}^L (wd) coth(wd) w^{α−1} dw` of `eq:Psi-L`, with the
integrand `1 · w^{α−1}` at `d = 0` (so `Ψ_L(0) = M_L`). -/
@[blueprint "def:ht-Psi-L"
  (statement := /-- $\Psi_L(d):=\int_{1/L}^Lwd\coth(wd)\,w^{\alpha-1}\dd w$ for $d\ne0$ and
    $\Psi_L(0):=M_L$ \eqref{eq:Psi-L}. -/)]
noncomputable def PsiL (α L d : ℝ) : ℝ := ∫ w in (1 / L)..L, xcoth (w * d) * w ^ (α - 1)

/-- The error of the bias truncation `E_L(w; x, x') = ∫_{|b| > L} [1 − g_w(b)] db`,
`g_w(b) = tanh(wx − b) tanh(wx' − b)` (`eq:bias-truncation`). -/
@[blueprint "def:ht-E-L"
  (statement := /-- $E_L(w;x,x'):=\int_{|b|>L}\bigl[1-\tanh(wx-b)\tanh(wx'-b)\bigr]\dd b$
    \eqref{eq:bias-truncation}. -/)]
noncomputable def EL (L w x x' : ℝ) : ℝ :=
  ∫ b in {b : ℝ | L < |b|}, (1 - Real.tanh (w * x - b) * Real.tanh (w * x' - b))

/-- The integrated truncation error
`ℰ_L(x, x') = ∫_{1/L ≤ |w| ≤ L} E_L(w; x, x') |w|^{α−1} dw` of `eq:kernel-decomposition`. -/
@[blueprint "def:ht-calE-L"
  (statement := /-- $\calE_L(x,x'):=\int_{1/L\le|w|\le L}E_L(w;x,x')\,|w|^{\alpha-1}\dd w$
    \eqref{eq:kernel-decomposition}. -/)]
noncomputable def calEL (α L x x' : ℝ) : ℝ :=
  ∫ w in annulusL L, EL L w x x' * |w| ^ (α - 1)

/-! ### Probability-measure instances -/

/-- `P_X = U[−1, 1]` is a probability measure. -/
instance instIsProbabilityMeasurePX : IsProbabilityMeasure PX := by
  constructor
  rw [PX, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `ϖ = U[−ℓ_α, ℓ_α]` is a probability measure when `α > 0` (as an instance, under
`Fact (0 < α)`). -/
instance instIsProbabilityMeasureUniformThreshold (α : ℝ) [hα : Fact (0 < α)] :
    IsProbabilityMeasure (uniformThreshold α) := by
  have hℓ : 0 < ellAlpha α := by unfold ellAlpha; have := hα.out; positivity
  constructor
  rw [uniformThreshold, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * ellAlpha α) * (ellAlpha α - -ellAlpha α) = 1 by field_simp; ring]
  exact ENNReal.ofReal_one

/-! ### The five terms of `eq:kernel-difference` and the constant `C_α` -/

/-- `T₁ = L^{−2α} / (L (1 − L^{−2α}))` (`thm:kernel-limit`). -/
@[blueprint "def:ht-T1"
  (statement := /-- $T_1:=\frac{L^{-2\alpha}}{L(1-L^{-2\alpha})}$
    (Theorem~\ref{thm:kernel-limit}). -/)]
noncomputable def kernelT1 (α L : ℝ) : ℝ := L ^ (-(2 * α)) / (L * (1 - L ^ (-(2 * α))))

/-- `T₂ = α L^{−2α} |d| / ((1 + α)(1 − L^{−2α}))` (`thm:kernel-limit`). -/
@[blueprint "def:ht-T2"
  (statement := /-- $T_2:=\frac{\alpha L^{-2\alpha}}{(1+\alpha)(1-L^{-2\alpha})}|d|$
    (Theorem~\ref{thm:kernel-limit}). -/)]
noncomputable def kernelT2 (α L d : ℝ) : ℝ :=
  α * L ^ (-(2 * α)) / ((1 + α) * (1 - L ^ (-(2 * α)))) * |d|

/-- `T₃ = |d|^{−α} J_α(L|d|) / (L M_L)` (`thm:kernel-limit`); `= 0` at `d = 0` in Lean
(`0^{−α} = 0`), whereas the paper takes the limit `1/L + T₁`. -/
@[blueprint "def:ht-T3"
  (statement := /-- $T_3:=\frac{|d|^{-\alpha}J_\alpha(L|d|)}{LM_L}$
    (Theorem~\ref{thm:kernel-limit}); in Lean $0^{-\alpha}=0$, so $T_3=0$ at $d=0$ (the
    paper takes the limit $\frac1L+T_1$ there). -/)]
noncomputable def kernelT3 (α L d : ℝ) : ℝ :=
  |d| ^ (-α) * Jalpha α (L * |d|) / (L * MLconst α L)

/-- `T₄ = |d|^{−α} I_α(|d|/L) / (L M_L)` (`thm:kernel-limit`). -/
@[blueprint "def:ht-T4"
  (statement := /-- $T_4:=\frac{|d|^{-\alpha}I_\alpha(|d|/L)}{LM_L}$
    (Theorem~\ref{thm:kernel-limit}). -/)]
noncomputable def kernelT4 (α L d : ℝ) : ℝ :=
  |d| ^ (-α) * Ialpha α (|d| / L) / (L * MLconst α L)

/-- `T₅ = ℰ_L(x, x') / (4 L M_L)` (`thm:kernel-limit`). -/
@[blueprint "def:ht-T5"
  (statement := /-- $T_5:=\frac{\calE_L(x,x')}{4LM_L}$ (Theorem~\ref{thm:kernel-limit}). -/)]
noncomputable def kernelT5 (α L x x' : ℝ) : ℝ := calEL α L x x' / (4 * L * MLconst α L)

/-- The constant `C_α` of `eq:eps-L`. -/
@[blueprint "def:ht-C-alpha"
  (statement := /-- $C_\alpha:=\frac1{1-2^{-2\alpha}}\Bigl(2+\frac{2\alpha}{1+\alpha}
    +\frac{4\alpha}{3(2+\alpha)}+2^{1-\alpha}\alpha\Bigr)+1$ \eqref{eq:eps-L}. -/)]
noncomputable def Calpha (α : ℝ) : ℝ :=
  1 / (1 - 2 ^ (-(2 * α))) *
    (2 + 2 * α / (1 + α) + 4 * α / (3 * (2 + α)) + 2 ^ (1 - α) * α) + 1

/-! ### The clamped truncated law and the limiting ridgelet transforms -/

/-- The truncated homogeneous law clamped at `L ≥ 2`: `ν_0^{(max L 2)}`.  It equals
`ν_0^{(L)}` for `L ≥ 2` (`truncatedLawMax_eq`) and is a probability measure for every real
`L` (`instIsProbabilityMeasureTruncatedLawMax`, in `HeavyTail/OrderOfLimitsL`), so that the
families `L ↦ K^{(L)}` and `L ↦ Q^{(L)}_λ` make sense along `L → ∞`. -/
@[blueprint "def:ht-truncated-law-max"
  (statement := /-- For $L\in\R$ put $\nu_0^{[L]}:=\nu_0^{(\max(L,2))}$
    (Definition~\ref{def:truncated-law}); this is $\nu_0^{(L)}$ for $L\ge2$ and a probability
    measure for every $L$, so that the limits $L\to\infty$ can be taken along all real (or
    natural) $L$. -/)]
noncomputable def truncatedLawMax (α L : ℝ) : Measure (ℝ × ℝ) := truncatedLaw α (max L 2)

/-- **The limiting regularized ridgelet transform** `R^{(∞)}_λ f := S*(K^{(∞)} + λ)⁻¹ f`, a
function on `Z = ℝ²`: the tanh analysis map `S*` applied to the resolvent of the sign-network
kernel operator `K^{(∞)}` (`thm:limit-ridgelet` (a)). -/
@[blueprint "def:ht-R-infty"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$,
    $R^{(\infty)}_\lambda f:=S^*(K^{(\infty)}+\lambda)^{-1}f$, i.e.\
    $(R^{(\infty)}_\lambda f)(w,b)=\int\tanh(wx-b)\,\bigl[(K^{(\infty)}+\lambda)^{-1}f\bigr](x)\,
    P_X(\dd x)$, where $S^*$ is the analysis map of the tanh feature and $K^{(\infty)}$ the
    kernel operator of the sign network \eqref{eq:limit-regularized}. -/)]
noncomputable def RinfLam (α : ℝ) [Fact (0 < α)] (lam : ℝ) (F : Lp ℝ 2 PX) : ℝ × ℝ → ℝ :=
  analysis tanhFeature1 PX
    ((kernelResolvent signFeature PX (uniformThreshold α) lam F : Lp ℝ 2 PX) : ℝ → ℝ)

/-- **The limiting canonical ridgelet transform** `u†_∞ := S* g` for `f = K^{(∞)} g`, i.e.
`u†_∞ = S*(K^{(∞)})⁻¹ f` (`K^{(∞)}` is injective, `kernelOp_signFeature_injective`, so `g` is
determined by `f`); as a function on `Z = ℝ²`, `u†_∞(w, b) = ∫ tanh(wx − b) g(x) P_X(dx)`. -/
@[blueprint "def:ht-u-infty"
  (statement := /-- For $f=K^{(\infty)}g\in\ran K^{(\infty)}$ (with $g\in L^2(P_X)$ unique by
    injectivity), $u^\dagger_\infty:=S^*(K^{(\infty)})^{-1}f=S^*g$, i.e.\
    $u^\dagger_\infty(w,b)=\int\tanh(wx-b)g(x)\,P_X(\dd x)$ \eqref{eq:limit-canonical}. -/)]
noncomputable def uInf (G₀ : Lp ℝ 2 PX) : ℝ × ℝ → ℝ := analysis tanhFeature1 PX (G₀ : ℝ → ℝ)

/-! ### The limit kernel operator on functions and its spectrum -/

/-- The limit kernel operator on functions,
`K^{(∞)} g(x) = ∫_{−1}^1 K^{(∞)}(x, x') g(x') dx'/2 = ∫ K^{(∞)}(x, x') g(x') P_X(dx')`. -/
@[blueprint "def:ht-Kinf-op"
  (statement := /-- The integral operator of the limit kernel on functions on $[-1,1]$,
    $K^{(\infty)}g(x):=\int_{-1}^1K^{(\infty)}(x,x')g(x')\,P_X(\dd x')
    =\frac12\int_{-1}^1(1-c_\alpha|x-x'|)g(x')\dd x'$ (Theorem~\ref{thm:limit-spectrum}). -/)]
noncomputable def Kinf (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in Set.Icc (-1 : ℝ) 1, kernelInf α x x' * g x' / 2

/-- The operator `T g(x) = ∫_{−1}^1 |x − t| g(t) dt` of the proof of `thm:limit-spectrum`. -/
@[blueprint "def:ht-T-abs"
  (statement := /-- $Tg(x):=\int_{-1}^1|x-y|g(y)\dd y$, so that
    $K^{(\infty)}g=\frac12\langle g,1\rangle_{L^2(\dd x)}-\frac{c_\alpha}2Tg$
    (proof of Theorem~\ref{thm:limit-spectrum}). -/)]
noncomputable def Tabs (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..1, |x - t| * g t

/-- The derivative `(K^{(∞)} g)'(x) = −(c_α/2)(∫_{−1}^x g − ∫_x^1 g)
= −(c_α/2)(2 ∫_{−1}^x g − ∫_{−1}^1 g)`, as a function on `ℝ`. -/
@[blueprint "def:ht-Kinf-deriv"
  (statement := /-- $(K^{(\infty)}g)'(x)=-\frac{c_\alpha}2\Bigl(\int_{-1}^xg-\int_x^1g\Bigr)$,
    the derivative of $K^{(\infty)}g=\frac12\int g-\frac{c_\alpha}2Tg$ with
    $(Tg)'(x)=\int_{-1}^xg-\int_x^1g$ (proof of Theorem~\ref{thm:limit-spectrum}). -/)]
noncomputable def KinfDeriv (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(cAlpha α / 2) * (2 * (∫ t in (-1 : ℝ)..x, g t) - ∫ t in (-1 : ℝ)..1, g t)

/-- The integrand of the sign-network representation of the quadratic form,
`sgn(x − t) sgn(x' − t) g(x) g(x')` at `p = (x, x')`. -/
noncomputable def signIntegrand (g : ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (signFeature t p.1 * signFeature t p.2) * (g p.1 * g p.2)

/-- The `j`-th even root `κ^e_j`, the unique root of `κ tan κ = α` in `(jπ, jπ + π/2)`
(for `α > 0`, `lem:ht-even-root` in `HeavyTail/Spectrum`; a junk value otherwise).  It is
defined as the infimum of the root set, which is a singleton for `α > 0` (`kappaEven_spec`), so
that no existence proof is needed here. -/
@[blueprint "def:ht-kappa-even"
  (statement := /-- $\varkappa^e_j$, the unique root of $\varkappa\tan\varkappa=\alpha$ in
    $(j\pi,j\pi+\frac\pi2)$ (Theorem~\ref{thm:limit-spectrum}(iii));
    $\calK^e=\{\varkappa^e_j\}_{j\ge0}$. -/)]
noncomputable def kappaEven (α : ℝ) (j : ℕ) : ℝ :=
  sInf {κ : ℝ | κ ∈ Set.Ioo (j * π) (j * π + π / 2) ∧ κ * Real.tan κ = α}

/-- The increasingly ordered `κ_(k)`: `κ_(2j) = κ^e_j` and `κ_(2j+1) = (j + ½)π = kπ/2`. -/
@[blueprint "def:ht-kappa-seq"
  (statement := /-- $\varkappa_{(2j)}:=\varkappa^e_j$ and $\varkappa_{(2j+1)}:=(j+\frac12)\pi$,
    the increasing enumeration of $\calK^e\cup\calK^o$ (Theorem~\ref{thm:limit-spectrum}(iv)). -/)]
noncomputable def kappa (α : ℝ) (k : ℕ) : ℝ :=
  if Even k then kappaEven α (k / 2) else k * π / 2

/-- The decreasingly ordered eigenvalues `μ_k = c_α / κ_(k)²`. -/
@[blueprint "def:ht-mu-seq"
  (statement := /-- $\mu_k:=\frac{c_\alpha}{\varkappa_{(k)}^2}$, the eigenvalues of
    $K^{(\infty)}$ in decreasing order (Theorem~\ref{thm:limit-spectrum}(iv)). -/)]
noncomputable def mu (α : ℝ) (k : ℕ) : ℝ := cAlpha α / kappa α k ^ 2

/-- The window `k_max(L) = ⌊√(2c_α/(π² ε_L))⌋ − 1` of `thm:finite-L-window` (b). -/
@[blueprint "def:ht-kmax"
  (statement := /-- $k_{\max}(L):=\bigl\lfloor\sqrt{2c_\alpha/(\pi^2\eps_L)}\bigr\rfloor-1$
    (Theorem~\ref{thm:finite-L-window}(b)). -/)]
noncomputable def kmax (α ε : ℝ) : ℕ := ⌊Real.sqrt (2 * cAlpha α / (π ^ 2 * ε))⌋₊ - 1

/-! ### Min-max values of a bounded operator (`thm:finite-L-window` (a)) -/

section MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- The infimum of the quadratic form `⟪Ag, g⟫` over the unit sphere of a subspace `V`. -/
@[blueprint "def:ht-rayleigh-inf"
  (statement := /-- For a bounded operator $A$ on a real Hilbert space and a subspace $V$,
    $m_V(A):=\inf_{g\in V,\ \|g\|=1}\langle Ag,g\rangle$ (proof of
    Theorem~\ref{thm:finite-L-window}(a)). -/)]
noncomputable def rayleighInf (A : E →L[ℝ] E) (V : Submodule ℝ E) : ℝ :=
  ⨅ g : {g : E // g ∈ V ∧ ‖g‖ = 1}, ⟪A g, g⟫

/-- The `k`-th min-max value `μ_k(A) = sup_{dim V = k+1} inf_{g ∈ V, ‖g‖ = 1} ⟪Ag, g⟫`; for a
compact self-adjoint positive operator it is the `k`-th eigenvalue in decreasing order (with
multiplicity). -/
@[blueprint "def:ht-minmax"
  (statement := /-- $\mu_k(A):=\max_{\dim V=k+1}\ \min_{g\in V,\ \|g\|=1}\langle Ag,g\rangle$,
    the min--max value; for a compact self-adjoint positive operator it is the $k$-th
    eigenvalue in decreasing order (proof of Theorem~\ref{thm:finite-L-window}(a)). -/)]
noncomputable def minmaxEigen (A : E →L[ℝ] E) (k : ℕ) : ℝ :=
  ⨆ V : {V : Submodule ℝ E // Module.finrank ℝ V = k + 1}, rayleighInf A V

end MinMax

end LeanTends2Ridgelet
