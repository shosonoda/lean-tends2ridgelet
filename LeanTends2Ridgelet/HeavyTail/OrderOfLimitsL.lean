import Mathlib
import Architect
import LeanTends2Ridgelet.HeavyTail.KernelLimit
import LeanTends2Ridgelet.HeavyTail.Resolvent
import LeanTends2Ridgelet.HeavyTail.EnergyNoR
import LeanTends2Ridgelet.HeavyTail.RKHS

/-!
# The order of the limits `L → ∞` and `λ ↓ 0` (Section 12)

The concrete (heavy-tailed) parts of `thm:kernel-limit` (operator form, `eq:eps-L`),
`thm:order-of-limits-L` (c), `cor:L-uniform` and `thm:limit-ridgelet` (b)–(d) of the paper, for
the tanh feature `φ_{(w,b)}(x) = tanh(wx − b)` under the truncated homogeneous law `ν_0^{(L)}`
(`truncatedLaw α L`), the input law `P_X = U[−1, 1]` and the sign network `(sgn(x − t), ϖ)`
with `ϖ = U[−ℓ_α, ℓ_α]`, whose kernel operator is `K^{(∞)}`:

* `eq:eps-L`: `‖K^{(L)} − K^{(∞)}‖ ≤ ε_L := C_α L^{−min(1, 2α)}` for `L ≥ 2`
  (`norm_kernelOp_truncatedLaw_sub_le`), from the pointwise bound of `HeavyTail/KernelLimit`
  and an a.e. version of the kernel-to-operator bound (`norm_kernelOp_sub_le_of_kernel_le_ae`,
  needed because the pointwise bound holds for `x, x' ∈ [−1, 1]` only); hence
  `‖K^{(L)} − K^{(∞)}‖ → 0` as `L → ∞` (`tendsto_norm_kernelOp_truncatedLaw_sub`).  For the
  limit statements the law is clamped at `L ≥ 2` (`truncatedLawMax α L := ν_0^{(max L 2)}`),
  which is a probability measure for every real `L`;
* `thm:order-of-limits-L` (c): `Q^{(L)}_λ(f) → Q^{(∞)}_λ(f)` as `L → ∞`
  (`tendsto_Qlam_truncatedLaw`),
  `Q^{(∞)}_λ(f) → ‖f‖²_{ℋ_∞}` as `λ ↓ 0` for `f ∈ H¹` and `→ +∞` otherwise
  (`tendsto_Qlam_signFeature_of_memH1`, `tendsto_Qlam_signFeature_atTop`), and the iterated
  limit `eq:R-H1`: `lim_{λ↓0} lim_{L→∞} Q^{(L)}_λ(f) < ∞ ⟺ f ∈ H¹(−1, 1)`
  (`iteratedLimit_finite_iff_memH1`), with limit `‖f‖²_{ℋ_∞}` (`tendsto_iteratedLimit_of_memH1`);
* `cor:L-uniform`: for `f ∈ H¹`, `limsup_L [L(ρ*_L) + β KL(ρ*_L‖μ_U^{(L)})] ≤ (λ/2) Q^{(∞)}_λ(f)
  ≤ (λ/2) ‖f‖²_{ℋ_∞}`, `limsup_L KL(ν*_L‖ν_0^{(L)}) ≤ (κ/2) ‖f‖²_{ℋ_∞}` and
  `limsup_L ‖m*_L‖² ≤ ‖f‖²_{ℋ_∞}` (`limsup_energy_truncatedLaw_le`, ...);
* `thm:limit-ridgelet` (b): the limiting regularized ridgelet transform
  `R^{(∞)}_λ f = S*(K^{(∞)} + λ)⁻¹ f` (`RinfLam`, with `S*` the tanh analysis map) converges
  uniformly on `Z = ℝ²` to `u†_∞ = S* g` when `f = K^{(∞)} g` (`tendstoUniformly_RinfLam`), with
  `u†_∞(w, b) = −((1+α)/(2α)) ∫_{−1}^1 tanh(wx − b) f''(x) dx` (`uInf_eq_integral`); the proof
  uses the injectivity of `K^{(∞)}` on `L²(P_X)` (`kernelOp_signFeature_injective`) and the
  convergence `λ(K + λ)⁻¹ g → 0` for `g ∈ closure (ran K)` (`tendsto_smul_kernelResolvent`);
* (c), the ray limit: `u†_∞(w, wt) → ±S*_ϖ g (t)` as `w → ±∞` (`tendsto_uInf_ray_atTop`), and
  the explicit values `((1+α)/α) f'(t)` for `|t| < 1` and `∓(1+α)(f(1) + f(−1))/2` for `t ≷ 1`;
* (d), the approximate representer: `‖S_{ν_0^{(L)}} u†_∞ − f‖ ≤ ε_L ‖g‖` and
  `‖u†_∞‖²_{L²(ν_0^{(L)})} = ⟪K^{(L)} g, g⟫ → ⟪f, g⟫ = ‖f‖²_{ℋ_∞}`.

The Lean setting takes `ν_0 = ν_0^{(L)}` itself as the reference hidden law (no smoothing
`ν̃_0^{(L)}` is needed), so `cor:L-uniform` holds with `ε_L` in place of `ε_L + 1/L`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### The kernel-to-operator bound with an a.e. hypothesis -/

section KernelBoundAE

variable {X Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Z']
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

/-- **The kernel-to-operator bound, a.e. form.** If `|k_ν(x,x') − k_{ν'}(x,x')| ≤ ε` for
`P`-a.e. `x` and `P`-a.e. `x'`, then `‖K_ν − K_{ν'}‖ ≤ ε`.  (The pointwise bound of
`thm:kernel-limit` holds for `x, x' ∈ [−1, 1]`, i.e. `P_X`-a.e.) -/
@[blueprint "lem:ht-kernel-to-operator-ae"
  (statement := /-- Let $(\varphi,\nu)$ and $(\varphi',\nu')$ be two feature/hidden-law pairs on
    the same $L^2(P_X)$ with kernels $k_\nu$, $k_{\nu'}$. If
    $|k_\nu(x,x')-k_{\nu'}(x,x')|\le\eps$ for $P_X$-a.e.\ $x$ and $P_X$-a.e.\ $x'$, then
    $\|K_\nu-K_{\nu'}\|_{L^2(P_X)\to L^2(P_X)}\le\eps$ (the proof of
    Lemma~\ref{lem:ht-kernel-to-operator} only uses the bound almost everywhere). -/)]
theorem norm_kernelOp_sub_le_of_kernel_le_ae (Φ' : Feature X Z') (ν' : Measure Z')
    [IsProbabilityMeasure ν'] {ε : ℝ}
    (hε : ∀ᵐ x ∂P, ∀ᵐ x' ∂P, |(∫ z, Φ z x * Φ z x' ∂ν) - ∫ z, Φ' z x * Φ' z x' ∂ν'| ≤ ε) :
    ‖kernelOp Φ P ν - kernelOp Φ' P ν'‖ ≤ ε := by
  have hε0 : 0 ≤ ε := by
    obtain ⟨x, hx⟩ := hε.exists
    obtain ⟨x', hx'⟩ := hx.exists
    exact (abs_nonneg _).trans hx'
  refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun g => ?_
  rw [sub_apply]
  refine norm_Lp_le_of_ae_abs_le _ (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (kernelOp Φ P ν g) (kernelOp Φ' P ν' g),
    coeFn_kernelOp_eq_integral_kernel Φ P ν g, coeFn_kernelOp_eq_integral_kernel Φ' P ν' g, hε]
    with x hsub h₁ h₂ hεx
  simp only [Feature.kernelFun] at h₁ h₂
  rw [hsub, Pi.sub_apply, h₁, h₂, ← integral_sub (integrable_kernel_fun_mul Φ P ν g x)
    (integrable_kernel_fun_mul Φ' P ν' g x)]
  have hg : Integrable (g : X → ℝ) P := (Lp.memLp g).integrable one_le_two
  calc |∫ x', (∫ z, Φ z x * Φ z x' ∂ν) * (g : X → ℝ) x' -
          (∫ z, Φ' z x * Φ' z x' ∂ν') * (g : X → ℝ) x' ∂P|
      ≤ ∫ x', ε * |(g : X → ℝ) x'| ∂P := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hg.abs.const_mul ε) (hεx.mono fun x' hx' => ?_)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
    _ = ε * ∫ x', |(g : X → ℝ) x'| ∂P := integral_const_mul ε _
    _ ≤ ε * ‖g‖ := by gcongr; exact integral_abs_le_norm g

end KernelBoundAE

/-! ### The truncated law as a probability measure -/

/-- The kernel operator only depends on the hidden law (not on the proof that it is a
probability measure). -/
theorem kernelOp_congr_measure {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] {ν ν' : Measure Z}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (h : ν = ν') :
    kernelOp Φ P ν = kernelOp Φ P ν' := by
  subst h; rfl

/-- `ν_0^{(L)}` is a probability measure, as an instance under `Fact (0 < α)` and
`Fact (1 < L)`. -/
instance instIsProbabilityMeasureTruncatedLaw (α L : ℝ) [hα : Fact (0 < α)] [hL : Fact (1 < L)] :
    IsProbabilityMeasure (truncatedLaw α L) :=
  isProbabilityMeasure_truncatedLaw α L hα.out hL.out

/-- `ν_0^{[L]} = ν_0^{(L)}` for `L ≥ 2`. -/
theorem truncatedLawMax_eq (α : ℝ) {L : ℝ} (hL : 2 ≤ L) :
    truncatedLawMax α L = truncatedLaw α L := by
  rw [truncatedLawMax, max_eq_left hL]

/-- The clamped truncated law is a probability measure. -/
instance instIsProbabilityMeasureTruncatedLawMax (α L : ℝ) [hα : Fact (0 < α)] :
    IsProbabilityMeasure (truncatedLawMax α L) :=
  isProbabilityMeasure_truncatedLaw α _ hα.out (by
    have := le_max_right L 2; linarith)

/-! ### `thm:kernel-limit`, operator form (`eq:eps-L`) -/

section KernelLimitOperator

variable (α : ℝ) [Fact (0 < α)]

/-- `P_X`-almost every point lies in `[−1, 1]`. -/
theorem PX_ae_mem_Icc : ∀ᵐ x ∂PX, x ∈ Icc (-1 : ℝ) 1 :=
  ae_PX_iff.2 (ae_restrict_mem measurableSet_Icc)

omit [Fact (0 < α)] in
/-- The limit `ε_L = C_α L^{−min(1, 2α)} → 0` as `L → ∞`. -/
theorem tendsto_epsL (hα : 0 < α) :
    Tendsto (fun L : ℝ => Calpha α * L ^ (-min 1 (2 * α))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := min 1 (2 * α)) (lt_min one_pos (by linarith))).const_mul
    (Calpha α)
  rwa [mul_zero] at h

/-- **`thm:kernel-limit`, `eq:eps-L`, operator form.** For `0 < α < 1` and `L ≥ 2`,
`ε_L := ‖K^{(L)} − K^{(∞)}‖_{L²(P_X) → L²(P_X)} ≤ C_α L^{−min(1, 2α)}`, where `K^{(L)}` is the
kernel operator of the tanh feature under `ν_0^{(L)}` and `K^{(∞)}` that of the sign network
with the uniform threshold law. -/
@[blueprint "thm:kernel-limit-operator"
  (statement := /-- For $0<\alpha<1$ and $L\ge2$,
    $\eps_L:=\|K^{(L)}-K^{(\infty)}\|_{L^2(P_X)\to L^2(P_X)}
    \le\sup_{x,x'\in[-1,1]}|K^{(L)}(x,x')-K^{(\infty)}(x,x')|\le C_\alpha L^{-\min(1,2\alpha)}$
    \eqref{eq:eps-L}, where $K^{(L)}=S_{\nu_0^{(L)}}S^*_{\nu_0^{(L)}}$ is the kernel operator of
    the tanh feature and $K^{(\infty)}=S_\varpi S_\varpi^*$ that of the sign network
    (Remark~\ref{rem:sign-network}). (Theorem~\ref{thm:kernel-limit},
    Remark~\ref{rem:sign-network} and Lemma~\ref{lem:ht-kernel-to-operator-ae}, since
    $P_X$-a.e.\ $x$ lies in $[-1,1]$.) -/)]
theorem norm_kernelOp_truncatedLaw_sub_le (hα1 : α < 1) {L : ℝ} [Fact (1 < L)] (hL : 2 ≤ L) :
    ‖kernelOp tanhFeature1 PX (truncatedLaw α L) - kernelOp signFeature PX (uniformThreshold α)‖ ≤
      Calpha α * L ^ (-min 1 (2 * α)) := by
  have hα : 0 < α := Fact.out
  refine norm_kernelOp_sub_le_of_kernel_le_ae tanhFeature1 PX (truncatedLaw α L) signFeature
    (uniformThreshold α) ?_
  filter_upwards [PX_ae_mem_Icc] with x hx
  filter_upwards [PX_ae_mem_Icc] with x' hx'
  have h1 : (∫ z, tanhFeature1 z x * tanhFeature1 z x' ∂(truncatedLaw α L)) = KL α L x x' := rfl
  have h2 : (∫ z, signFeature z x * signFeature z x' ∂(uniformThreshold α)) = kernelInf α x x' :=
    kernelFun_signFeature α hα (abs_le.2 hx) (abs_le.2 hx')
  rw [h1, h2]
  exact abs_KL_sub_kernelInf_le α L x x' hα hα1 hL (abs_le.2 hx) (abs_le.2 hx')

/-- `eq:eps-L` for the clamped law: `‖K^{[L]} − K^{(∞)}‖ ≤ C_α L^{−min(1, 2α)}` for `L ≥ 2`. -/
theorem norm_kernelOp_truncatedLawMax_sub_le (hα1 : α < 1) {L : ℝ} (hL : 2 ≤ L) :
    ‖kernelOp tanhFeature1 PX (truncatedLawMax α L) -
        kernelOp signFeature PX (uniformThreshold α)‖ ≤ Calpha α * L ^ (-min 1 (2 * α)) := by
  haveI : Fact (1 < L) := ⟨by linarith⟩
  have h := norm_kernelOp_truncatedLaw_sub_le α hα1 hL
  rwa [kernelOp_congr_measure tanhFeature1 PX (truncatedLawMax_eq α hL)]

/-- **`thm:kernel-limit`, the limit.** `‖K^{(L)} − K^{(∞)}‖ → 0` as `L → ∞` along the real
numbers (with the law clamped at `L ≥ 2`). -/
@[blueprint "thm:kernel-limit-tendsto"
  (statement := /-- For $0<\alpha<1$, $\|K^{(L)}-K^{(\infty)}\|_{L^2(P_X)\to L^2(P_X)}\to0$ as
    $L\to\infty$ ($\eps_L\le C_\alpha L^{-\min(1,2\alpha)}\to0$,
    Theorem~\ref{thm:kernel-limit-operator}). -/)]
theorem tendsto_norm_kernelOp_truncatedLaw_sub (hα1 : α < 1) :
    Tendsto (fun L : ℝ => ‖kernelOp tanhFeature1 PX (truncatedLawMax α L) -
      kernelOp signFeature PX (uniformThreshold α)‖) atTop (𝓝 0) := by
  have hα : 0 < α := Fact.out
  refine squeeze_zero' (Eventually.of_forall fun L => norm_nonneg _) ?_ (tendsto_epsL α hα)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
  exact norm_kernelOp_truncatedLawMax_sub_le α hα1 hL

/-- The limit along the natural numbers `L ∈ ℕ`. -/
theorem tendsto_norm_kernelOp_truncatedLaw_sub_nat (hα1 : α < 1) :
    Tendsto (fun L : ℕ => ‖kernelOp tanhFeature1 PX (truncatedLawMax α L) -
      kernelOp signFeature PX (uniformThreshold α)‖) atTop (𝓝 0) :=
  (tendsto_norm_kernelOp_truncatedLaw_sub α hα1).comp tendsto_natCast_atTop_atTop

end KernelLimitOperator

/-! ### `thm:order-of-limits-L` (c): the order of the limits -/

section OrderOfLimits

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:order-of-limits-L` (c), the inner limit.** For fixed `λ > 0` and `f ∈ L²(P_X)`,
`Q^{(L)}_λ(f) → Q^{(∞)}_λ(f)` as `L → ∞` (along the reals, with the law clamped at `L ≥ 2`). -/
@[blueprint "thm:order-of-limits-L-c-inner"
  (statement := /-- For $0<\alpha<1$, $\lambda>0$ and $f\in L^2(P_X)$,
    $Q^{(L)}_\lambda(f)\to Q^{(\infty)}_\lambda(f)$ as $L\to\infty$, where
    $Q^{(L)}_\lambda(f)=\langle f,(K^{(L)}+\lambda)^{-1}f\rangle$ and
    $Q^{(\infty)}_\lambda(f)=\langle f,(K^{(\infty)}+\lambda)^{-1}f\rangle$
    (Theorem~\ref{thm:order-of-limits-L-a} with $\eps_L\to0$,
    Theorem~\ref{thm:kernel-limit-tendsto}). -/)]
theorem tendsto_Qlam_truncatedLaw (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (F : Lp ℝ 2 PX) :
    Tendsto (fun L : ℝ => Qlam tanhFeature1 PX (truncatedLawMax α L) lam F) atTop
      (𝓝 (Qlam signFeature PX (uniformThreshold α) lam F)) :=
  tendsto_Qlam_of_tendsto_norm_kernelOp_sub tanhFeature1 PX signFeature (uniformThreshold α)
    (fun L => truncatedLawMax α L) hlam (tendsto_norm_kernelOp_truncatedLaw_sub α hα1) F

/-- The inner limit along the natural numbers. -/
theorem tendsto_Qlam_truncatedLaw_nat (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (F : Lp ℝ 2 PX) :
    Tendsto (fun L : ℕ => Qlam tanhFeature1 PX (truncatedLawMax α L) lam F) atTop
      (𝓝 (Qlam signFeature PX (uniformThreshold α) lam F)) :=
  (tendsto_Qlam_truncatedLaw α hα1 hlam F).comp tendsto_natCast_atTop_atTop

/-- **`thm:order-of-limits-L` (b), concrete form, `f ∈ H¹`.** For `F ∈ L²(P_X)` with an
`H¹(−1, 1)` representative `f` (`f' = g`), `Q^{(∞)}_λ(F) → ‖f‖²_{ℋ_∞}` as `λ ↓ 0`. -/
@[blueprint "thm:order-of-limits-L-b-H1"
  (statement := /-- If $f\in H^1(-1,1)$, then $Q^{(\infty)}_\lambda(f)\to\|f\|^2_{\calH_\infty}$
    as $\lambda\downarrow0$ (Lemma~\ref{lem:range-sqrt-representable} and
    Theorem~\ref{thm:rkhs-H1}(ii),(iii): $f\in\ran S_\varpi$ and
    $\|S_\varpi^\dagger f\|^2=\|f\|^2_{\calH_\infty}$). -/)]
theorem tendsto_Qlam_signFeature_of_memH1 {f g : ℝ → ℝ} (h : MemH1 f g) {F : Lp ℝ 2 PX}
    (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    Tendsto (fun lam => Qlam signFeature PX (uniformThreshold α) lam F) (𝓝[>] 0)
      (𝓝 (h1NormSq α f g)) := by
  have hrep : Representable signFeature PX (uniformThreshold α) F :=
    (representable_iff_memH1 α F).2 ⟨f, g, h, hF⟩
  have := tendsto_Qlam_of_representable signFeature PX (uniformThreshold α) F hrep
  rwa [norm_canonicalRidgelet_sq_eq_h1NormSq α h hF] at this

/-- **`thm:order-of-limits-L` (b), concrete form, `f ∉ H¹`.** If `F` has no `H¹(−1, 1)`
representative, then `Q^{(∞)}_λ(F) → +∞` as `λ ↓ 0`. -/
@[blueprint "thm:order-of-limits-L-b-not-H1"
  (statement := /-- If $f\notin H^1(-1,1)$, then $Q^{(\infty)}_\lambda(f)\to+\infty$ as
    $\lambda\downarrow0$ (Lemma~\ref{lem:range-sqrt-not-representable} and
    Theorem~\ref{thm:rkhs-H1}(ii)). -/)]
theorem tendsto_Qlam_signFeature_atTop {F : Lp ℝ 2 PX}
    (hF : ¬ ∃ f g : ℝ → ℝ, MemH1 f g ∧ (F : ℝ → ℝ) =ᵐ[PX] f) :
    Tendsto (fun lam => Qlam signFeature PX (uniformThreshold α) lam F) (𝓝[>] 0) atTop :=
  tendsto_Qlam_atTop_of_not_representable signFeature PX (uniformThreshold α) F
    fun h => hF ((representable_iff_memH1 α F).1 h)

/-- **`Q^{(∞)}_λ(f) ≤ ‖f‖²_{ℋ_∞}`** for `f ∈ H¹(−1, 1)` and every `λ > 0`
(`lem:range-sqrt` and `thm:rkhs-H1` (iii)). -/
@[blueprint "lem:ht-Q-infty-le-H1"
  (statement := /-- For $f\in H^1(-1,1)$ and $\lambda>0$,
    $Q^{(\infty)}_\lambda(f)\le\|S_\varpi^\dagger f\|^2_{L^2(\varpi)}=\|f\|^2_{\calH_\infty}$
    (Lemma~\ref{lem:range-sqrt-le} and Theorem~\ref{thm:rkhs-H1-iii}). -/)]
theorem Qlam_signFeature_le_h1NormSq {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ} (h : MemH1 f g)
    {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    Qlam signFeature PX (uniformThreshold α) lam F ≤ h1NormSq α f g := by
  have hrep : Representable signFeature PX (uniformThreshold α) F :=
    (representable_iff_memH1 α F).2 ⟨f, g, h, hF⟩
  have := Qlam_le_norm_canonicalRidgelet_sq signFeature PX (uniformThreshold α) hlam F hrep
  rwa [norm_canonicalRidgelet_sq_eq_h1NormSq α h hF] at this

/-- The iterated limit `lim_{L→∞} Q^{(L)}_λ(f)` of `eq:R-H1` (as `Filter.limUnder`; it equals
`Q^{(∞)}_λ(f)` by `QlamLimitL_eq`). -/
@[blueprint "def:ht-Q-iterated"
  (statement := /-- For $\lambda>0$ and $f\in L^2(P_X)$, $\lim_{L\to\infty}Q^{(L)}_\lambda(f)$
    denotes the limit of $L\mapsto Q^{(L)}_\lambda(f)$ along $L\to\infty$
    (Theorem~\ref{thm:order-of-limits-L-c-inner}: it exists and equals
    $Q^{(\infty)}_\lambda(f)$). -/)]
noncomputable def QlamLimitL (lam : ℝ) (F : Lp ℝ 2 PX) : ℝ :=
  limUnder atTop fun L : ℝ => Qlam tanhFeature1 PX (truncatedLawMax α L) lam F

/-- `lim_{L→∞} Q^{(L)}_λ(f) = Q^{(∞)}_λ(f)`. -/
theorem QlamLimitL_eq (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (F : Lp ℝ 2 PX) :
    QlamLimitL α lam F = Qlam signFeature PX (uniformThreshold α) lam F :=
  (tendsto_Qlam_truncatedLaw α hα1 hlam F).limUnder_eq

/-- **`thm:order-of-limits-L` (c), `eq:R-H1`.** `lim_{λ↓0} lim_{L→∞} Q^{(L)}_λ(f) < ∞` (i.e. the
inner limits are bounded in `λ`, which by monotonicity is the finiteness of the outer limit) if
and only if `f ∈ H¹(−1, 1)`. -/
@[blueprint "thm:order-of-limits-L-c"
  (statement := /-- For $0<\alpha<1$ and $f\in L^2(P_X)$,
    \[
      \lim_{\lambda\downarrow0}\ \lim_{L\to\infty}Q^{(L)}_\lambda(f)<\infty\iff f\in H^1(-1,1),
    \]
    in the sense that $\lambda\mapsto\lim_{L\to\infty}Q^{(L)}_\lambda(f)=Q^{(\infty)}_\lambda(f)$
    (nonincreasing in $\lambda$) is bounded on $(0,\infty)$ if and only if $f$ has an
    $H^1(-1,1)$ representative. This is the precise meaning of ``in the limit $L\to\infty$, (R)
    is equivalent to $f\in H^1$''. (Theorems~\ref{thm:order-of-limits-L-c-inner},
    \ref{thm:order-of-limits-L-b-H1}, \ref{thm:order-of-limits-L-b-not-H1}.) -/)]
theorem iteratedLimit_finite_iff_memH1 (hα1 : α < 1) (F : Lp ℝ 2 PX) :
    (∃ f g : ℝ → ℝ, MemH1 f g ∧ (F : ℝ → ℝ) =ᵐ[PX] f) ↔
      ∃ M : ℝ, ∀ lam : ℝ, 0 < lam → QlamLimitL α lam F ≤ M := by
  constructor
  · rintro ⟨f, g, h, hF⟩
    exact ⟨h1NormSq α f g, fun lam hlam => by
      rw [QlamLimitL_eq α hα1 hlam F]; exact Qlam_signFeature_le_h1NormSq α hlam h hF⟩
  · rintro ⟨M, hM⟩
    refine (representable_iff_memH1 α F).1 ?_
    refine representable_of_bddAbove_Qlam signFeature PX (uniformThreshold α) F (M := M)
      fun lam hlam => ?_
    rw [← QlamLimitL_eq α hα1 hlam F]
    exact hM lam hlam

/-- **`thm:order-of-limits-L` (c), the value.** For `f ∈ H¹(−1, 1)`,
`lim_{λ↓0} lim_{L→∞} Q^{(L)}_λ(f) = ‖f‖²_{ℋ_∞}`. -/
@[blueprint "thm:order-of-limits-L-c-value"
  (statement := /-- For $f\in H^1(-1,1)$,
    $\lim_{\lambda\downarrow0}\lim_{L\to\infty}Q^{(L)}_\lambda(f)=\|f\|^2_{\calH_\infty}$; for
    $f\notin H^1(-1,1)$ the iterated limit is $+\infty$. -/)]
theorem tendsto_iteratedLimit_of_memH1 (hα1 : α < 1) {f g : ℝ → ℝ} (h : MemH1 f g)
    {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) :
    Tendsto (fun lam => QlamLimitL α lam F) (𝓝[>] 0) (𝓝 (h1NormSq α f g)) := by
  refine (tendsto_Qlam_signFeature_of_memH1 α h hF).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (QlamLimitL_eq α hα1 hlam F).symm

/-- For `f ∉ H¹(−1, 1)`, `lim_{L→∞} Q^{(L)}_λ(f) → +∞` as `λ ↓ 0`. -/
theorem tendsto_iteratedLimit_atTop (hα1 : α < 1) {F : Lp ℝ 2 PX}
    (hF : ¬ ∃ f g : ℝ → ℝ, MemH1 f g ∧ (F : ℝ → ℝ) =ᵐ[PX] f) :
    Tendsto (fun lam => QlamLimitL α lam F) (𝓝[>] 0) atTop := by
  refine (tendsto_Qlam_signFeature_atTop α hF).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (QlamLimitL_eq α hα1 hlam F).symm

end OrderOfLimits

/-! ### `cor:L-uniform`: `L`-uniform bounds for `H¹` targets -/

section LUniform

variable (α : ℝ) [Fact (0 < α)] (hα1 : α < 1) (F : Lp ℝ 2 PX) {lam β : ℝ} (hlam : 0 < lam)
  (hβ : 0 < β) (ρ : ℕ → Measure (ℝ × (ℝ × ℝ)))
  (hmin : ∀ L : ℕ, ∀ ρ' ∈ Domain lam β (truncatedLawMax α L),
    freeEnergy tanhFeature1 PX F lam β (truncatedLawMax α L) (ρ L) ≤
      freeEnergy tanhFeature1 PX F lam β (truncatedLawMax α L) ρ')
  {f g : ℝ → ℝ} (h : MemH1 f g) (hF : (F : ℝ → ℝ) =ᵐ[PX] f)
include hα1 hlam hβ hmin h hF

/-- **`cor:L-uniform`, `eq:L-uniform`.** Let `0 < α < 1`, `(λ, β)` be fixed, `F ∈ L²(P_X)` have
an `H¹(−1, 1)` representative `f` (`f' = g`), and `ρ*_L` be the minimizer of the free energy
with reference hidden law `ν_0^{(L)}` (`L ≥ 2`; the clamped law `truncatedLawMax`).  Then
`limsup_{L→∞} [L(ρ*_L) + β KL(ρ*_L‖μ_U^{(L)})] ≤ (λ/2) Q^{(∞)}_λ(F) ≤ (λ/2) ‖f‖²_{ℋ_∞}`. -/
@[blueprint "cor:L-uniform"
  (statement := /-- Let $0<\alpha<1$, $\nu_0=\nu_0^{(L)}$ ($L\ge2$), $(\lambda,\beta)$ fixed and
    $f\in H^1(-1,1)$, and let $\rho^*_L$ be the corresponding minimizer of the free energy.
    Then
    \[
      \limsup_{L\to\infty}\Bigl[L(\rho^*_L)+\beta\,\KL(\rho^*_L\|\mu_U^{(L)})\Bigr]
      \le\frac\lambda2Q^{(\infty)}_\lambda(f)\le\frac\lambda2\|f\|^2_{\calH_\infty}
    \]
    \eqref{eq:L-uniform}. (Corollary~\ref{cor:L-uniform-energy} with
    $\|K^{(L)}-K^{(\infty)}\|\le\eps_L\to0$, Theorem~\ref{thm:kernel-limit-tendsto}, and
    Lemma~\ref{lem:ht-Q-infty-le-H1}. In Lean the reference law is $\nu_0^{(L)}$ itself, so no
    smoothing $\tilde\nu_0^{(L)}$ and no correction $1/L$ of $\eps_L$ is needed.) -/)]
theorem limsup_energy_truncatedLaw_le :
    limsup (fun L : ℕ => populationRisk tanhFeature1 PX F (ρ L) +
        β * (klDiv (ρ L) (gibbsRef lam β (truncatedLawMax α L))).toReal) atTop ≤
      lam / 2 * Qlam signFeature PX (uniformThreshold α) lam F ∧
    lam / 2 * Qlam signFeature PX (uniformThreshold α) lam F ≤ lam / 2 * h1NormSq α f g := by
  refine ⟨limsup_energy_le tanhFeature1 PX F hlam hβ signFeature (uniformThreshold α)
    (fun L => truncatedLawMax α L) ρ hmin (tendsto_norm_kernelOp_truncatedLaw_sub_nat α hα1), ?_⟩
  gcongr
  exact Qlam_signFeature_le_h1NormSq α hlam h hF

variable [∀ L, IsProbabilityMeasure (ρ L)]
  (hρ : ∀ L, klDiv (ρ L) (gibbsRef lam β (truncatedLawMax α L)) ≠ ⊤)
include hρ

/-- **`cor:L-uniform`, the hidden marginals.** `limsup_L KL(ν*_L‖ν_0^{(L)}) ≤ (κ/2) ‖f‖²_{ℋ_∞}`,
`κ = λ/β`; the right-hand side does not depend on `λ`, `β`. -/
@[blueprint "cor:L-uniform-kl-H1"
  (statement := /-- Under the hypotheses of Corollary~\ref{cor:L-uniform}, with $\nu^*_L$ the
    hidden marginal of $\rho^*_L$ and $\kappa=\lambda/\beta$,
    $\limsup_L\KL(\nu^*_L\|\nu_0^{(L)})\le\frac\kappa2\|f\|^2_{\calH_\infty}$; the right-hand
    side does not depend on $\lambda,\beta$ (Corollary~\ref{cor:L-uniform-kl}). -/)]
theorem limsup_klDiv_hiddenMarginal_truncatedLaw_le :
    limsup (fun L : ℕ => (klDiv (hiddenMarginal (ρ L)) (truncatedLawMax α L)).toReal) atTop ≤
      lam / β / 2 * h1NormSq α f g := by
  refine (limsup_klDiv_hiddenMarginal_le tanhFeature1 PX F hlam hβ signFeature (uniformThreshold α)
    (fun L => truncatedLawMax α L) ρ hmin (tendsto_norm_kernelOp_truncatedLaw_sub_nat α hα1)
    hρ).trans ?_
  gcongr
  exact Qlam_signFeature_le_h1NormSq α hlam h hF

/-- **`cor:L-uniform`, the amplitudes.** `limsup_L ‖m*_L‖²_{L²(ν*_L)} ≤ ‖f‖²_{ℋ_∞}`. -/
@[blueprint "cor:L-uniform-amplitude-H1"
  (statement := /-- Under the hypotheses of Corollary~\ref{cor:L-uniform}, with $m^*_L$ the
    conditional mean amplitude of $\rho^*_L$,
    $\limsup_L\|m^*_L\|^2_{L^2(\nu^*_L)}\le\|f\|^2_{\calH_\infty}$: the bounds of
    Theorem~\ref{thm:m4-energy-comparison} hold asymptotically with $f\in H^1$ in place of (R)
    and $\|f\|_{\calH_\infty}$ in place of $\|u_0^\dagger\|$
    (Corollary~\ref{cor:L-uniform-amplitude}). -/)]
theorem limsup_norm_sq_meanAmpLp_truncatedLaw_le :
    limsup (fun L : ℕ => ‖meanAmpLp tanhFeature1 PX F lam (hiddenMarginal (ρ L)) (ρ L)‖ ^ 2)
      atTop ≤ h1NormSq α f g :=
  (limsup_norm_sq_meanAmpLp_le tanhFeature1 PX F hlam hβ signFeature (uniformThreshold α)
    (fun L => truncatedLawMax α L) ρ hmin (tendsto_norm_kernelOp_truncatedLaw_sub_nat α hα1)
    hρ).trans (Qlam_signFeature_le_h1NormSq α hlam h hF)

end LUniform

/-! ### The resolvent of a kernel operator on the closure of its range -/

section ResolventLimit

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P]
  (ν : Measure Z) [IsProbabilityMeasure ν]

/-- `(K + λ)⁻¹ K g = g − λ (K + λ)⁻¹ g`. -/
theorem kernelResolvent_kernelOp_eq {lam : ℝ} (hlam : 0 < lam) (g : Lp ℝ 2 P) :
    kernelResolvent Φ P ν lam (kernelOp Φ P ν g) = g - lam • kernelResolvent Φ P ν lam g := by
  have h := kernelResolvent_kernelOp_add_smul Φ P ν lam hlam g
  rw [kernelOp_add_smul_apply, map_add, map_smul] at h
  exact eq_sub_of_add_eq h

/-- **`λ (K + λ)⁻¹ x → 0` as `λ ↓ 0` for `x ∈ closure (ran K)`.** (Approximate `x` by `K w`:
`‖λ(K + λ)⁻¹(x − K w)‖ ≤ ‖x − K w‖` and `‖λ(K + λ)⁻¹ K w‖ ≤ λ ‖w‖`.) -/
@[blueprint "lem:ht-resolvent-closure-range"
  (statement := /-- Let $K\ge0$ be a bounded positive operator on a Hilbert space and
    $x\in\overline{\ran K}$. Then $\lambda(K+\lambda)^{-1}x\to0$ as $\lambda\downarrow0$.
    (For $\eps>0$ write $x=(x-Kw)+Kw$ with $\|x-Kw\|<\eps$; then
    $\|\lambda(K+\lambda)^{-1}(x-Kw)\|\le\eps$ and
    $\|\lambda(K+\lambda)^{-1}Kw\|\le\lambda\|w\|$, Lemma~\ref{lem:operators-contractions}.) -/)]
theorem tendsto_smul_kernelResolvent (x : Lp ℝ 2 P)
    (hx : x ∈ (LinearMap.range (kernelOp Φ P ν : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P)).topologicalClosure) :
    Tendsto (fun lam => lam • kernelResolvent Φ P ν lam x) (𝓝[>] 0) (𝓝 0) := by
  have hA := kernelOp_isPositive Φ P ν
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  /-- Step 1: approximate `x` by `K w` within `ε/2`. -/
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
  obtain ⟨b, hb, hxb⟩ := hx (ε / 2) (by positivity)
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hb
  refine ⟨ε / (2 * (‖w‖ + 1)), by positivity, fun lam hlam hdist => ?_⟩
  have hlam : 0 < lam := hlam
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam] at hdist
  set R := kernelResolvent Φ P ν lam with hR
  have hRid : ∀ y, kernelOp Φ P ν (R y) + lam • R y = y :=
    kernelOp_kernelResolvent_add_smul Φ P ν lam hlam
  /-- Step 2: `λ R x = λ R (x − K w) + λ R (K w)` with the two bounds. -/
  have hsplit : lam • R x = lam • R (x - kernelOp Φ P ν w) + lam • R (kernelOp Φ P ν w) := by
    rw [← smul_add, ← map_add, sub_add_cancel]
  have h1 : ‖lam • R (x - kernelOp Φ P ν w)‖ ≤ ‖x - kernelOp Φ P ν w‖ := by
    refine norm_le_of_add_smul_eq_smul_of_isPositive hA lam hlam ?_
    rw [map_smul, ← smul_add, hRid]
  have h2 : ‖lam • R (kernelOp Φ P ν w)‖ ≤ lam * ‖w‖ := by
    rw [← norm_neg]
    refine norm_le_of_add_smul_eq_neg_smul_of_isPositive hA lam hlam ?_
    rw [map_neg, map_smul, smul_neg, ← neg_add, ← smul_add, hRid, neg_smul]
  /-- Step 3: `‖λ R x‖ ≤ ε/2 + λ‖w‖ < ε`. -/
  have hw : lam * ‖w‖ < ε / 2 := by
    calc lam * ‖w‖ ≤ lam * (‖w‖ + 1) := by gcongr; linarith
      _ < ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm] at hxb
  rw [dist_zero_right, hsplit]
  calc ‖lam • R (x - kernelOp Φ P ν w) + lam • R (kernelOp Φ P ν w)‖
      ≤ ‖lam • R (x - kernelOp Φ P ν w)‖ + ‖lam • R (kernelOp Φ P ν w)‖ := norm_add_le _ _
    _ ≤ ‖x - kernelOp Φ P ν w‖ + lam * ‖w‖ := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add hxb hw
    _ = ε := by ring

/-- `(K + λ)⁻¹ K g → g` as `λ ↓ 0` for `g ∈ closure (ran K)`. -/
theorem tendsto_kernelResolvent_kernelOp (g : Lp ℝ 2 P)
    (hg : g ∈ (LinearMap.range (kernelOp Φ P ν : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P)).topologicalClosure) :
    Tendsto (fun lam => kernelResolvent Φ P ν lam (kernelOp Φ P ν g)) (𝓝[>] 0) (𝓝 g) := by
  have h := (tendsto_smul_kernelResolvent Φ P ν g hg).const_sub g
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (kernelResolvent_kernelOp_eq Φ P ν hlam g).symm

end ResolventLimit

/-! ### Injectivity of `K^{(∞)}` on `L²(P_X)` -/

section Injective

variable (α : ℝ) [Fact (0 < α)]

/-- **`K^{(∞)}` is injective on `L²(P_X)`** (`thm:rkhs-H1` (iv), `thm:limit-spectrum` (i)):
if `K^{(∞)} r = 0` then `S*_ϖ r = 0`, so `v = S* r` (an `H¹` function with `v' = −r`) vanishes
a.e. on `[−1, 1]`, hence everywhere there by continuity, hence `∫_{−1}^x r = 0` for all `x` and
`r = 0` a.e. -/
@[blueprint "thm:rkhs-H1-iv-injective"
  (statement := /-- $K^{(\infty)}$ is injective on $L^2(P_X)$: if $K^{(\infty)}r=0$ then
    $\|S_\varpi^*r\|^2=\langle K^{(\infty)}r,r\rangle=0$, so $v:=S^*r$ vanishes $\varpi$-a.e.;
    $v$ is continuous on $[-1,1]$ with $v'=-r$ (Lemma~\ref{lem:ht-sign-analysis}), so $v=0$ on
    $[-1,1]$, $\int_{-1}^xr=0$ for all $x$, and $r=0$ a.e.\ by Lebesgue differentiation. -/)]
theorem kernelOp_signFeature_injective (r : Lp ℝ 2 PX)
    (hr : kernelOp signFeature PX (uniformThreshold α) r = 0) : r = 0 := by
  have hα : 0 < α := Fact.out
  have hℓ := one_lt_ellAlpha hα
  /-- Step 1: `S*_ϖ r = 0` in `L²(ϖ)`, from `⟪K r, r⟫ = ‖S* r‖²`. -/
  have h1 : synthesisAdjoint signFeature PX (uniformThreshold α) r = 0 := by
    have := inner_kernelOp_eq_norm_sq signFeature PX (uniformThreshold α) r
    rw [hr, inner_zero_left] at this
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this.symm)
  /-- Step 2: `v = S* r` vanishes Lebesgue-a.e. on `[−1, 1]`. -/
  set v := analysis signFeature PX (r : ℝ → ℝ) with hvdef
  have h2 : v =ᵐ[uniformThreshold α] 0 := by
    have := coeFn_synthesisAdjoint signFeature PX (uniformThreshold α) r
    rw [h1] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  have h3 : v =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith) hℓ.le)
      ((ae_uniformThreshold_iff hα).1 h2)
  /-- Step 3: `v` is continuous on `[−1, 1]` (an `H¹` function), so `v = 0` on `[−1, 1]`. -/
  have hv : MemH1 v (fun x => -(r : ℝ → ℝ) x) := memH1_analysis_signFeature r
  have h4 : EqOn v 0 (Icc (-1 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num) h3 hv.continuousOn continuousOn_const
  /-- Step 4: `∫_{−1}^x r = v(−1) − v(x) = 0` for all `x ∈ [−1, 1]`. -/
  have h5 : ∀ x ∈ Icc (-1 : ℝ) 1, ∫ t in (-1 : ℝ)..x, (r : ℝ → ℝ) t = 0 := by
    intro x hx
    have := hv.sub_eq_integral le_rfl hx.2 hx.1
    rw [h4 hx, h4 ⟨le_rfl, by norm_num⟩, intervalIntegral.integral_neg] at this
    simpa using this
  have h6 := ae_eq_zero_of_integral_eq_zero (integrableOn_Icc_of_memLp_PX (Lp.memLp r)) h5
  /-- Step 5: `r = 0` a.e. on `(−1, 1)`, hence in `L²(P_X)`. -/
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  rw [EventuallyEq, ae_PX_iff, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact h6

/-- The range of `K^{(∞)}` is dense in `L²(P_X)` (`K^{(∞)}` is self-adjoint and injective). -/
@[blueprint "lem:ht-range-K-infty-dense"
  (statement := /-- $\overline{\ran K^{(\infty)}}=(\ker K^{(\infty)})^\perp=L^2(P_X)$, since
    $K^{(\infty)}$ is self-adjoint and injective (Theorem~\ref{thm:rkhs-H1-iv-injective}). -/)]
theorem mem_closure_range_kernelOp_signFeature (x : Lp ℝ 2 PX) :
    x ∈ (LinearMap.range (kernelOp signFeature PX (uniformThreshold α) :
      Lp ℝ 2 PX →ₗ[ℝ] Lp ℝ 2 PX)).topologicalClosure := by
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (kernelOp_isSelfAdjoint signFeature PX (uniformThreshold α))
  have h := ContinuousLinearMap.orthogonal_ker (kernelOp signFeature PX (uniformThreshold α))
  rw [hsa] at h
  rw [← h, Submodule.mem_orthogonal]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  rw [kernelOp_signFeature_injective α u hu, inner_zero_left]

end Injective

/-! ### `thm:limit-ridgelet` (b): the limiting regularized and canonical ridgelet transforms -/

section LimitRidgelet

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:limit-ridgelet` (b).** For `f = K^{(∞)} g ∈ ran K^{(∞)}`, `R^{(∞)}_λ f → u†_∞ = S* g`
uniformly on `Z = ℝ²` as `λ ↓ 0`. -/
@[blueprint "thm:limit-ridgelet-b"
  (statement := /-- If $f=K^{(\infty)}g$ with $g\in L^2(P_X)$, then
    $R^{(\infty)}_\lambda f\to u^\dagger_\infty=S^*g$ uniformly on $Z$ as $\lambda\downarrow0$.
    ($K^{(\infty)}$ is self-adjoint and injective, so $\overline{\ran K^{(\infty)}}=L^2(P_X)$ and
    $(K^{(\infty)}+\lambda)^{-1}f=g-\lambda(K^{(\infty)}+\lambda)^{-1}g\to g$ in $L^2$ by
    Lemma~\ref{lem:ht-resolvent-closure-range}; the bound $\|S^*r\|_\infty\le\|r\|$ of
    Lemma~\ref{lem:operators}(2) gives uniform convergence.) -/)]
theorem tendstoUniformly_RinfLam (G₀ : Lp ℝ 2 PX) :
    TendstoUniformly (fun lam => RinfLam α lam (kernelOp signFeature PX (uniformThreshold α) G₀))
      (uInf G₀) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h := tendsto_kernelResolvent_kernelOp signFeature PX (uniformThreshold α) G₀
    (mem_closure_range_kernelOp_signFeature α G₀)
  rw [Metric.tendsto_nhds] at h
  filter_upwards [h ε hε] with lam hlam z
  rw [dist_eq_norm] at hlam
  rw [Real.dist_eq, RinfLam, uInf, ← neg_sub, abs_neg, ← analysis_sub]
  exact (abs_analysis_le tanhFeature1 PX _ z).trans_lt hlam

/-- **`eq:limit-canonical`, the explicit formula.** If `g = −ℓ_α f''` a.e. (the case
`f = K^{(∞)} g` of `thm:range-K-limit` (i)), then
`u†_∞(w, b) = −((1+α)/(2α)) ∫_{−1}^1 tanh(wx − b) f''(x) dx`. -/
@[blueprint "thm:limit-ridgelet-b-formula"
  (statement := /-- If $g=-\frac{1+\alpha}\alpha f''$ $P_X$-a.e.\ (i.e.\ $f=K^{(\infty)}g$,
    \eqref{eq:range-K-limit}), then
    $u^\dagger_\infty(w,b)=-\frac{1+\alpha}{2\alpha}\int_{-1}^1\tanh(wx-b)f''(x)\,\dd x$
    \eqref{eq:limit-canonical}: the limiting canonical ridgelet transform is the ridgelet
    transform, with the activation itself as filter, of the target sharpened by $-\Delta$. -/)]
theorem uInf_eq_integral {h : ℝ → ℝ} {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) (w b : ℝ) :
    uInf G₀ (w, b) = -((1 + α) / (2 * α)) * ∫ x in (-1 : ℝ)..1, Real.tanh (w * x - b) * h x := by
  have hα : 0 < α := Fact.out
  rw [uInf, analysis_congr_ae tanhFeature1 PX hG]
  simp only [analysis, tanhFeature1_apply]
  rw [integral_PX]
  have e : ∀ x, Real.tanh (w * x - b) * (-ellAlpha α * h x) =
      -ellAlpha α * (Real.tanh (w * x - b) * h x) := fun x => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  unfold ellAlpha
  field_simp

/-- **`thm:limit-ridgelet` (b), for `H²` targets with the boundary conditions.** If `F` has a
representative `f ∈ H²(−1, 1)` (`f' = g`, `f'' = h`) with `f'(±1) = ∓(α/2)(f(1) + f(−1))`, and
`G₀ = −ℓ_α h` a.e., then `F = K^{(∞)} G₀`, `R^{(∞)}_λ F → u†_∞ = S* G₀` uniformly on `Z` as
`λ ↓ 0`, and `u†_∞(w, b) = −((1+α)/(2α)) ∫_{−1}^1 tanh(wx − b) f''(x) dx`. -/
@[blueprint "thm:limit-ridgelet-b-H2"
  (statement := /-- If $f\in H^2(-1,1)$ satisfies the boundary conditions
    \eqref{eq:range-K-limit} and $g:=-\frac{1+\alpha}\alpha f''$, then $f=K^{(\infty)}g$,
    $R^{(\infty)}_\lambda f\to u^\dagger_\infty$ uniformly on $Z$ as $\lambda\downarrow0$, and
    $u^\dagger_\infty(w,b)=-\frac{1+\alpha}{2\alpha}\int_{-1}^1\tanh(wx-b)f''(x)\dd x$
    (Theorems~\ref{thm:range-K-limit-i-supset}, \ref{thm:limit-ridgelet-b},
    \ref{thm:limit-ridgelet-b-formula}). -/)]
theorem tendstoUniformly_RinfLam_of_memH2 {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g) {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    kernelOp signFeature PX (uniformThreshold α) G₀ = F ∧
      TendstoUniformly (fun lam => RinfLam α lam F) (uInf G₀) (𝓝[>] 0) ∧
      ∀ w b : ℝ, uInf G₀ (w, b) =
        -((1 + α) / (2 * α)) * ∫ x in (-1 : ℝ)..1, Real.tanh (w * x - b) * h x := by
  have hK := kernelOp_eq_of_memH2 α h2 hb hF hG
  refine ⟨hK, ?_, fun w b => uInf_eq_integral α hG w b⟩
  rw [← hK]
  exact tendstoUniformly_RinfLam α G₀

end LimitRidgelet

/-! ### `thm:limit-ridgelet` (d): the approximate representer -/

section ApproximateRepresenter

variable (α : ℝ) [Fact (0 < α)]

/-- The class of `u†_∞ = S* G₀` in `L²(ν_0^{(L)})` is the adjoint `S*_{ν_0^{(L)}} G₀`. -/
theorem toLp_uInf_eq (L : ℝ) (G₀ : Lp ℝ 2 PX) :
    (memLp_analysis tanhFeature1 PX (truncatedLawMax α L) G₀).toLp (uInf G₀) =
      synthesisAdjoint tanhFeature1 PX (truncatedLawMax α L) G₀ :=
  (synthesisAdjoint_eq_toLp tanhFeature1 PX (truncatedLawMax α L) G₀).symm

/-- **`thm:limit-ridgelet` (d), `eq:approximate-representer`, first bound.** For
`f = K^{(∞)} g` and `L ≥ 2`, `‖S_{ν_0^{(L)}} u†_∞ − f‖ ≤ ε_L ‖g‖`. -/
@[blueprint "thm:limit-ridgelet-d-residual"
  (statement := /-- If $f=K^{(\infty)}g$ with $g\in L^2(P_X)$, then for $L\ge2$,
    $\|S_{\nu_0^{(L)}}u^\dagger_\infty-f\|_{L^2(P_X)}\le\eps_L\|g\|$
    $\le C_\alpha L^{-\min(1,2\alpha)}\|g\|$
    \eqref{eq:approximate-representer}, since $S_{\nu_0^{(L)}}S^*g=K^{(L)}g$ and
    $\|K^{(L)}g-K^{(\infty)}g\|\le\eps_L\|g\|$ (Theorem~\ref{thm:kernel-limit-operator}). -/)]
theorem norm_synthesis_uInf_sub_le (hα1 : α < 1) {L : ℝ} (hL : 2 ≤ L) (G₀ : Lp ℝ 2 PX) :
    ‖synthesis tanhFeature1 PX (truncatedLawMax α L)
        ((memLp_analysis tanhFeature1 PX (truncatedLawMax α L) G₀).toLp (uInf G₀)) -
      kernelOp signFeature PX (uniformThreshold α) G₀‖ ≤
        Calpha α * L ^ (-min 1 (2 * α)) * ‖G₀‖ := by
  rw [toLp_uInf_eq]
  have e : synthesis tanhFeature1 PX (truncatedLawMax α L)
      (synthesisAdjoint tanhFeature1 PX (truncatedLawMax α L) G₀) =
      kernelOp tanhFeature1 PX (truncatedLawMax α L) G₀ := rfl
  rw [e, ← sub_apply]
  calc ‖(kernelOp tanhFeature1 PX (truncatedLawMax α L) -
          kernelOp signFeature PX (uniformThreshold α)) G₀‖
      ≤ ‖kernelOp tanhFeature1 PX (truncatedLawMax α L) -
          kernelOp signFeature PX (uniformThreshold α)‖ * ‖G₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Calpha α * L ^ (-min 1 (2 * α)) * ‖G₀‖ := by
        gcongr; exact norm_kernelOp_truncatedLawMax_sub_le α hα1 hL

/-- **`thm:limit-ridgelet` (d), the norm identity.** `‖u†_∞‖²_{L²(ν_0^{(L)})} = ⟪K^{(L)} g, g⟫`. -/
@[blueprint "thm:limit-ridgelet-d-norm"
  (statement := /-- For $g\in L^2(P_X)$ and every $L$,
    $\|S^*g\|^2_{L^2(\nu_0^{(L)})}=\langle K^{(L)}g,g\rangle$
    \eqref{eq:approximate-representer}. -/)]
theorem norm_toLp_uInf_sq (L : ℝ) (G₀ : Lp ℝ 2 PX) :
    ‖(memLp_analysis tanhFeature1 PX (truncatedLawMax α L) G₀).toLp (uInf G₀)‖ ^ 2 =
      ⟪kernelOp tanhFeature1 PX (truncatedLawMax α L) G₀, G₀⟫ := by
  rw [toLp_uInf_eq, inner_kernelOp_eq_norm_sq]

/-- `⟪K^{(L)} g, g⟫ → ⟪K^{(∞)} g, g⟫ = ⟪f, g⟫` as `L → ∞`. -/
theorem tendsto_inner_kernelOp_truncatedLaw (hα1 : α < 1) (G₀ : Lp ℝ 2 PX) :
    Tendsto (fun L : ℝ => ⟪kernelOp tanhFeature1 PX (truncatedLawMax α L) G₀, G₀⟫) atTop
      (𝓝 ⟪kernelOp signFeature PX (uniformThreshold α) G₀, G₀⟫) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_norm_kernelOp_truncatedLaw_sub α hα1).mul_const (‖G₀‖ ^ 2)
  rw [zero_mul] at hlim
  refine squeeze_zero (fun L => norm_nonneg _) (fun L => ?_) hlim
  rw [← inner_sub_left, ← sub_apply, Real.norm_eq_abs]
  calc |⟪(kernelOp tanhFeature1 PX (truncatedLawMax α L) -
          kernelOp signFeature PX (uniformThreshold α)) G₀, G₀⟫|
      ≤ ‖(kernelOp tanhFeature1 PX (truncatedLawMax α L) -
          kernelOp signFeature PX (uniformThreshold α)) G₀‖ * ‖G₀‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖kernelOp tanhFeature1 PX (truncatedLawMax α L) -
          kernelOp signFeature PX (uniformThreshold α)‖ * ‖G₀‖ * ‖G₀‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖kernelOp tanhFeature1 PX (truncatedLawMax α L) -
          kernelOp signFeature PX (uniformThreshold α)‖ * ‖G₀‖ ^ 2 := by ring

/-- **`thm:limit-ridgelet` (d), the limit.** `‖u†_∞‖²_{L²(ν_0^{(L)})} → ⟪f, g⟫` as `L → ∞`, for
`f = K^{(∞)} g`. -/
@[blueprint "thm:limit-ridgelet-d-limit"
  (statement := /-- If $f=K^{(\infty)}g$, then
    $\|u^\dagger_\infty\|^2_{L^2(\nu_0^{(L)})}=\langle K^{(L)}g,g\rangle\to\langle f,g\rangle$
    as $L\to\infty$ \eqref{eq:approximate-representer}
    ($|\langle(K^{(L)}-K^{(\infty)})g,g\rangle|\le\eps_L\|g\|^2$). -/)]
theorem tendsto_norm_toLp_uInf_sq (hα1 : α < 1) (G₀ : Lp ℝ 2 PX) :
    Tendsto (fun L : ℝ =>
        ‖(memLp_analysis tanhFeature1 PX (truncatedLawMax α L) G₀).toLp (uInf G₀)‖ ^ 2) atTop
      (𝓝 ⟪kernelOp signFeature PX (uniformThreshold α) G₀, G₀⟫) := by
  simp_rw [norm_toLp_uInf_sq]
  exact tendsto_inner_kernelOp_truncatedLaw α hα1 G₀

/-- **`thm:limit-ridgelet` (d), the value of the limit.** For `f = K^{(∞)} g` with an `H²`
representative satisfying the boundary conditions, `⟪f, g⟫ = ‖f‖²_{ℋ_∞}`. -/
@[blueprint "thm:limit-ridgelet-d-value"
  (statement := /-- If $f=K^{(\infty)}g$ with $f\in H^2(-1,1)$ satisfying
    \eqref{eq:range-K-limit} and $g=-\frac{1+\alpha}\alpha f''$, then
    $\langle f,g\rangle=\langle K^{(\infty)}g,g\rangle=\|S_\varpi^*g\|^2
    =\|S_\varpi^\dagger f\|^2=\|f\|^2_{\calH_\infty}$ (Theorem~\ref{thm:rkhs-H1-iii}; $S_\varpi^*g$
    is the minimum-norm representer of $f=S_\varpi S_\varpi^*g$). -/)]
theorem inner_kernelOp_signFeature_eq_h1NormSq {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g) {F : Lp ℝ 2 PX} (hF : (F : ℝ → ℝ) =ᵐ[PX] f) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    ⟪F, G₀⟫ = h1NormSq α f g := by
  have hK := kernelOp_eq_of_memH2 α h2 hb hF hG
  rw [← hK, inner_kernelOp_eq_norm_sq,
    ← canonicalRidgelet_eq_synthesisAdjoint signFeature PX (uniformThreshold α) F hK,
    norm_canonicalRidgelet_sq_eq_h1NormSq α h2.memH1 hF]

end ApproximateRepresenter

/-! ### `thm:limit-ridgelet` (c): the ray limit -/

section RayLimit

/-- `P_X`-almost every point differs from a given `t`. -/
theorem PX_ae_ne (t : ℝ) : ∀ᵐ x ∂PX, x ≠ t := by
  rw [ae_PX_iff]
  exact ae_restrict_of_ae (by rw [ae_iff]; simp)

/-- **The ray limit of the tanh analysis map is the sign analysis map.** For `r ∈ L¹(P_X)` and
every `t`, `S* r (w, wt) = ∫ tanh(w(x − t)) r(x) P_X(dx) → ∫ sgn(x − t) r(x) P_X(dx)` as
`w → +∞` (dominated convergence, `tanh(w(x − t)) → sgn(x − t)` for `x ≠ t`). -/
@[blueprint "lem:ht-ray-limit"
  (statement := /-- For $r\in L^1(P_X)$ and $t\in\R$,
    $\lim_{w\to+\infty}(S^*r)(w,wt)=\lim_{w\to+\infty}\int\tanh(w(x-t))r(x)\,P_X(\dd x)
    =\int\operatorname{sgn}(x-t)r(x)\,P_X(\dd x)=(S_\varpi^*r)(t)$, and
    $\lim_{w\to-\infty}(S^*r)(w,wt)=-(S_\varpi^*r)(t)$ (dominated convergence of
    $\tanh(w(x-t))\to\operatorname{sgn}(w)\operatorname{sgn}(x-t)$ for $x\ne t$, with the
    dominating function $|r|$). -/)]
theorem tendsto_analysis_tanhFeature1_ray {r : ℝ → ℝ} (hr : Integrable r PX) (t : ℝ) :
    Tendsto (fun w : ℝ => analysis tanhFeature1 PX r (w, w * t)) atTop
      (𝓝 (analysis signFeature PX r t)) := by
  simp only [analysis, tanhFeature1_apply, signFeature_apply]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |r x|) ?_ ?_ hr.abs ?_
  · refine Eventually.of_forall fun w => ?_
    exact (Real.continuous_tanh.comp (by fun_prop)).aestronglyMeasurable.mul
      hr.aestronglyMeasurable
  · refine Eventually.of_forall fun w => Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Real.tanh (w * x - w * t)| * |r x| ≤ 1 * |r x| := by
          gcongr; exact Real.abs_tanh_le_one _
      _ = |r x| := one_mul _
  · filter_upwards [PX_ae_ne t] with x hx
    refine Tendsto.mul_const _ ?_
    have e : (fun w : ℝ => w * x - w * t) = fun w => (x - t) * w := by funext w; ring
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Real.sign_of_neg (by linarith)]
      refine tendsto_tanh_atBot.comp ?_
      rw [e]
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    · rw [Real.sign_of_pos (by linarith)]
      refine tendsto_tanh_atTop.comp ?_
      rw [e]
      exact tendsto_id.const_mul_atTop (by linarith)

/-- `S* r (−w, −wt) = −S* r (w, wt)` (`tanh` is odd). -/
theorem analysis_tanhFeature1_neg (r : ℝ → ℝ) (w b : ℝ) :
    analysis tanhFeature1 PX r (-w, -b) = -analysis tanhFeature1 PX r (w, b) := by
  simp only [analysis, tanhFeature1_apply]
  rw [← integral_neg]
  congr 1; funext x
  rw [show -w * x - -b = -(w * x - b) by ring, Real.tanh_neg]; ring

/-- The ray limit as `w → −∞`: `S* r (w, wt) → −(S*_ϖ r)(t)`. -/
theorem tendsto_analysis_tanhFeature1_ray_atBot {r : ℝ → ℝ} (hr : Integrable r PX) (t : ℝ) :
    Tendsto (fun w : ℝ => analysis tanhFeature1 PX r (w, w * t)) atBot
      (𝓝 (-analysis signFeature PX r t)) := by
  have h := ((tendsto_analysis_tanhFeature1_ray hr t).comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun w => ?_
  simp only [Function.comp]
  rw [show -w * t = -(w * t) by ring, analysis_tanhFeature1_neg, neg_neg]

variable (α : ℝ) [Fact (0 < α)]

/-- **`thm:limit-ridgelet` (c), the ray limit.** For `f = K^{(∞)} g`,
`u†_∞(w, wt) → ±(S*_ϖ g)(t)` as `w → ±∞`, for every `t ∈ ℝ`. -/
@[blueprint "thm:limit-ridgelet-c"
  (statement := /-- For $f=K^{(\infty)}g$ and every $t\in\R$,
    $\lim_{w\to\pm\infty}u^\dagger_\infty(w,wt)=\pm(S_\varpi^*g)(t)$; that is,
    $u^\dagger_\infty(w,wt)\to\operatorname{sgn}(w)\,u^\dagger_\varpi(t)$, where
    $S_\varpi^*g=u^\dagger_\varpi$ is the representer \eqref{eq:H1-representer} of the sign
    network (extended by the same formula to $|t|>\ell_\alpha$; the explicit values are
    Theorem~\ref{thm:limit-ridgelet-c-values}). (Lemma~\ref{lem:ht-ray-limit}.) -/)]
theorem tendsto_uInf_ray (G₀ : Lp ℝ 2 PX) (t : ℝ) :
    Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop (𝓝 (analysis signFeature PX G₀ t)) ∧
      Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atBot (𝓝 (-analysis signFeature PX G₀ t)) :=
  ⟨tendsto_analysis_tanhFeature1_ray ((Lp.memLp G₀).integrable one_le_two) t,
    tendsto_analysis_tanhFeature1_ray_atBot ((Lp.memLp G₀).integrable one_le_two) t⟩

/-- **The values of the ray limit** (`thm:limit-ridgelet` (c)). For `f ∈ H²(−1, 1)` with the
boundary conditions `eq:range-K-limit` and `G₀ = −ℓ_α f''` a.e.: `(S*_ϖ G₀)(t) = ((1+α)/α) f'(t)`
for `|t| < 1`, `= −(1+α)(f(1) + f(−1))/2` for `t > 1` and `= +(1+α)(f(1) + f(−1))/2` for
`t < −1`. -/
@[blueprint "thm:limit-ridgelet-c-values"
  (statement := /-- For $f\in H^2(-1,1)$ with the boundary conditions \eqref{eq:range-K-limit}
    and $g=-\frac{1+\alpha}\alpha f''$: $(S_\varpi^*g)(t)=\frac{1+\alpha}\alpha f'(t)$ for
    $|t|<1$, and $(S_\varpi^*g)(t)=\mp(1+\alpha)\frac{f(1)+f(-1)}2$ for $t\gtrless\pm1$; hence
    $\lim_{w\to\pm\infty}u^\dagger_\infty(w,wt)=\pm\frac{1+\alpha}\alpha f'(t)$ for $|t|<1$ and
    $\mp\operatorname{sgn}(t)(1+\alpha)\frac{f(1)+f(-1)}2$ for $|t|>1$.
    ($\int_{-1}^1\operatorname{sgn}(x-t)f''\dd x=f'(1)+f'(-1)-2f'(t)=-2f'(t)$ for $|t|<1$, using
    $f'(1)+f'(-1)=0$, and $\int\operatorname{sgn}(x-t)f''=-\operatorname{sgn}(t)(f'(1)-f'(-1))
    =\operatorname{sgn}(t)\alpha(f(1)+f(-1))$ for $|t|>1$.) -/)]
theorem analysis_signFeature_values {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    (∀ t ∈ Ioo (-1 : ℝ) 1, analysis signFeature PX G₀ t = ellAlpha α * g t) ∧
      (∀ t : ℝ, 1 < t → analysis signFeature PX G₀ t = -((1 + α) * ((f 1 + f (-1)) / 2))) ∧
      (∀ t : ℝ, t < -1 → analysis signFeature PX G₀ t = (1 + α) * ((f 1 + f (-1)) / 2)) := by
  have hα : 0 < α := Fact.out
  have hα' : α ≠ 0 := hα.ne'
  have hh : IntegrableOn (fun x => -ellAlpha α * h x) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_Icc_of_memLp_PX (h2.deriv_memH1.memLp.const_mul _)
  obtain ⟨hb1, hb2⟩ := hb
  rw [analysis_congr_ae signFeature PX hG]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · /-- `|t| < 1`: `½[−ℓ(g(1) − g(t)) + ℓ(g(t) − g(−1))] = ℓ g(t)` since `g(1) + g(−1) = 0`. -/
    rw [analysis_signFeature_eq hh ⟨ht.1.le, ht.2.le⟩, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← h2.deriv_memH1.sub_eq_integral ht.1.le le_rfl ht.2.le,
      ← h2.deriv_memH1.sub_eq_integral le_rfl ht.2.le ht.1.le, hb1, hb2]
    ring
  · /-- `t > 1`: `−½ ∫_{−1}^1 (−ℓ h) = (ℓ/2)(g(1) − g(−1)) = −(1+α) c₀`. -/
    rw [analysis_signFeature_of_gt ht, intervalIntegral.integral_const_mul,
      ← h2.deriv_memH1.sub_eq_integral le_rfl le_rfl (by norm_num), hb1, hb2]
    unfold ellAlpha
    field_simp
    ring
  · /-- `t < −1`: `½ ∫_{−1}^1 (−ℓ h) = −(ℓ/2)(g(1) − g(−1)) = (1+α) c₀`. -/
    rw [analysis_signFeature_of_lt ht, intervalIntegral.integral_const_mul,
      ← h2.deriv_memH1.sub_eq_integral le_rfl le_rfl (by norm_num), hb1, hb2]
    unfold ellAlpha
    field_simp
    ring

/-- **`thm:limit-ridgelet` (c), explicit form.** For `f ∈ H²(−1, 1)` with the boundary
conditions and `G₀ = −ℓ_α f''` a.e.: for `|t| < 1`, `u†_∞(w, wt) → ((1+α)/α) f'(t)` as `w → +∞`
(and `→ −((1+α)/α) f'(t)` as `w → −∞`); for `t > 1`, `u†_∞(w, wt) → −(1+α)(f(1) + f(−1))/2` as
`w → +∞`; for `t < −1`, `u†_∞(w, wt) → (1+α)(f(1) + f(−1))/2` as `w → +∞`. -/
@[blueprint "thm:limit-ridgelet-c-explicit"
  (statement := /-- For $f\in H^2(-1,1)$ with \eqref{eq:range-K-limit} and
    $g=-\frac{1+\alpha}\alpha f''$: for $|t|<1$,
    $\lim_{w\to\pm\infty}u^\dagger_\infty(w,wt)=\pm\frac{1+\alpha}\alpha f'(t)$, and for
    $|t|>1$,
    $\lim_{w\to+\infty}u^\dagger_\infty(w,wt)=-\operatorname{sgn}(t)(1+\alpha)\frac{f(1)+f(-1)}2$
    (Theorems~\ref{thm:limit-ridgelet-c}, \ref{thm:limit-ridgelet-c-values}). -/)]
theorem tendsto_uInf_ray_explicit {f g h : ℝ → ℝ} (h2 : MemH2 f g h)
    (hb : RangeKInfBoundary α f g) {G₀ : Lp ℝ 2 PX}
    (hG : (G₀ : ℝ → ℝ) =ᵐ[PX] fun x => -ellAlpha α * h x) :
    (∀ t ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop (𝓝 (ellAlpha α * g t)) ∧
        Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atBot (𝓝 (-(ellAlpha α * g t)))) ∧
      (∀ t : ℝ, 1 < t → Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop
        (𝓝 (-((1 + α) * ((f 1 + f (-1)) / 2))))) ∧
      (∀ t : ℝ, t < -1 → Tendsto (fun w : ℝ => uInf G₀ (w, w * t)) atTop
        (𝓝 ((1 + α) * ((f 1 + f (-1)) / 2)))) := by
  obtain ⟨hv1, hv2, hv3⟩ := analysis_signFeature_values α h2 hb hG
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := tendsto_uInf_ray G₀ t
    rw [hv1 t ht] at this
    exact this
  · have := (tendsto_uInf_ray G₀ t).1
    rwa [hv2 t ht] at this
  · have := (tendsto_uInf_ray G₀ t).1
    rwa [hv3 t ht] at this

end RayLimit

end LeanTends2Ridgelet
