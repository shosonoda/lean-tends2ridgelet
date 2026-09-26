import Mathlib
import Architect
import LeanTends2Ridgelet.Basic.Minimizer
import LeanTends2Ridgelet.ToMathlib.GaussianCompleteSquare

/-!
# Structure of the Gibbs minimizer

Theorem `thm:m1` of the paper (Section 3), for the minimizer `ρ*` of the free energy
(`lem:minimizer`), with `r* = F_{ρ*} − f`, `s* = S* r*`, `ν* = ν_{ρ*}` the hidden marginal,
`m* = m_{ρ*}` the conditional mean amplitude, `K* = K_{ν*}` and `(K* + λ)⁻¹`:

* (a) the decomposition `ρ*(da dz) = ν*(dz) 𝒩(−s*(z)/λ, β/λ)(da)` and
  `ν* ∝ e^{s*(z)²/(2λβ)} ν₀` (`map_swap_eq_compProd_of_isMinimizer`,
  `hiddenMarginal_eq_of_isMinimizer`), and the equivalence `ν* ∼ ν₀`;
* (b) `m* = −s*/λ` (`ν*`-a.e.), `Πρ* = m* ν*` and `m* = −λ⁻¹ S_{ν*}* r* ∈ ran S_{ν*}*`;
* (c) `r* = −λ (K* + λ)⁻¹ f`, `F_{ρ*} = K* (K* + λ)⁻¹ f`, `m* = R_{λ,ν*} f` and
  `s* = −λ R_{λ,ν*} f` (`krr_of_isMinimizer`);
* (d) the bounds `‖r*‖ ≤ ‖f‖`, `|s*| ≤ ‖f‖`, `|m*| ≤ ‖f‖/λ`, `‖m*‖_{L²(ν*)} ≤ ‖f‖/(2√λ)`, the
  moment bounds, and the two-sided density bound `e^{−c} ≤ dν*/dν₀ ≤ e^{c}`,
  `c = ‖f‖²/(2λβ)`;
* (e) uniqueness of the bounded measurable solution of the self-consistency equation
  `s = −λ R_{λ,ν[s]} f`, and `L(ρ*) = (λ²/2)‖(K* + λ)⁻¹ f‖² ≤ ½‖f‖²`.

All of (a)–(d) are first proved for the Gibbs measure `ρ_s = gibbs μ_U β (a s(z))` of an
arbitrary bounded measurable `s : Z → ℝ` (section `LinearGibbs`): completing the square in `a`
(`ToMathlib/GaussianCompleteSquare`) gives `ρ_s(da dz) = ν[s](dz) 𝒩(−s(z)/λ, β/λ)(da)` with
`ν[s] = gibbs ν₀ 1 (−s²/(2λβ))`, and everything else is Fubini through this disintegration.
The theorem is then the case `s = s*`, by the Gibbs form `ρ* = ρ_{s*}` of `lem:minimizer`.
The conditional amplitude kernel `κ_s(z) = 𝒩(−s(z)/λ, β/λ)` (`ampKernel`) is defined in
`LeanTends2Ridgelet.Setting.FreeEnergy`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### The Gibbs measure of a bounded linear amplitude potential, disintegrated -/

section LinearGibbs

variable {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

omit [MeasurableSpace Z] in
/-- The exponent `−(−s(z)²/(2λβ))/1` of the hidden Gibbs law simplifies. -/
theorem neg_neg_sq_div_div_one (lam β : ℝ) (s : Z → ℝ) (z : Z) :
    -(-(s z ^ 2) / (2 * lam * β)) / 1 = s z ^ 2 / (2 * lam * β) := by
  rw [div_one, neg_div, neg_neg]

/-- **The key Fubini computation.** For measurable `s` and measurable `g : Z × ℝ → ℝ≥0∞`,
`∫ e^{−a s(z)/β} g(z, a) μ_U(da dz) = ∫ e^{s(z)²/(2λβ)} (∫ g(z, a) κ_s(z, da)) ν₀(dz)`. -/
theorem lintegral_exp_neg_linear_mul_gibbsRef (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {g : Z × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (-(θ.1 * s θ.2) / β)) * g (θ.2, θ.1) ∂gibbsRef lam β ν₀ =
      ∫⁻ z, ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) *
        ∫⁻ a, g (z, a) ∂ampKernel lam β s z ∂ν₀ := by
  unfold gibbsRef
  have hmeas : Measurable fun p : Z × ℝ =>
      ENNReal.ofReal (Real.exp (-(p.2 * s p.1) / β)) * g p := by
    refine Measurable.mul ?_ hg
    exact ((measurable_snd.mul (hs.comp measurable_fst)).neg.div_const β).exp.ennreal_ofReal
  /-- Step 1: swap the factors and integrate in `a` first. -/
  have hswap := lintegral_prod_swap (μ := gaussianReal 0 (β / lam).toNNReal) (ν := ν₀)
    fun θ : ℝ × Z => ENNReal.ofReal (Real.exp (-(θ.1 * s θ.2) / β)) * g (θ.2, θ.1)
  simp only [Prod.fst_swap, Prod.snd_swap, Prod.mk.eta] at hswap
  calc ∫⁻ θ : ℝ × Z, ENNReal.ofReal (Real.exp (-(θ.1 * s θ.2) / β)) * g (θ.2, θ.1)
        ∂(gaussianReal 0 (β / lam).toNNReal).prod ν₀
      = ∫⁻ p : Z × ℝ, ENNReal.ofReal (Real.exp (-(p.2 * s p.1) / β)) * g p
          ∂ν₀.prod (gaussianReal 0 (β / lam).toNNReal) := hswap.symm
    _ = ∫⁻ z, ∫⁻ a, ENNReal.ofReal (Real.exp (-(a * s z) / β)) * g (z, a)
          ∂gaussianReal 0 (β / lam).toNNReal ∂ν₀ := lintegral_prod _ hmeas.aemeasurable
    _ = ∫⁻ z, ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) *
          ∫⁻ a, g (z, a) ∂ampKernel lam β s z ∂ν₀ := by
        /-- Step 2: for fixed `z`, complete the square in `a`. -/
        congr 1; funext z
        have hD : Measurable fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * s z) / β)) := by
          fun_prop
        have hgz : Measurable fun a : ℝ => g (z, a) := hg.comp measurable_prodMk_left
        have h := lintegral_withDensity_eq_lintegral_mul (gaussianReal 0 (β / lam).toNNReal) hD hgz
        simp only [Pi.mul_apply] at h
        rw [← h, gaussianReal_withDensity_exp_neg_mul hlam hβ (s z), lintegral_smul_measure,
          ampKernel_apply hs, smul_eq_mul]

/-- The normalizing constants agree: `Z_{W_s} = ∫ e^{−a s(z)/β} dμ_U = ∫ e^{s²/(2λβ)} dν₀`. -/
theorem lintegral_exp_neg_linear_gibbsRef (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (-(θ.1 * s θ.2) / β)) ∂gibbsRef lam β ν₀ =
      ∫⁻ z, ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) ∂ν₀ := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have h := lintegral_exp_neg_linear_mul_gibbsRef ν₀ hlam hβ hs (g := fun _ => 1) measurable_const
  simpa using h

/-- **Disintegration of the Gibbs measure of a bounded linear potential.** For bounded
measurable `s`, with `ν[s] = gibbs ν₀ 1 (−s²/(2λβ)) ∝ e^{s²/(2λβ)} ν₀`,
`(gibbs μ_U β (a s(z))).map swap = ν[s] ⊗ κ_s`, i.e.
`ρ_s(da dz) = ν[s](dz) 𝒩(−s(z)/λ, β/λ)(da)`. -/
@[blueprint "lem:gibbs-linear-disintegration"
  (statement := /-- Let $s$ be measurable with $|s|\le C$, $W_s(\theta)=a\,s(z)$ and
    $\rho_s:=\hat\mu_{W_s}$ relative to $\mu_U$. Then
    $\rho_s(\dd a\dd z)=\nu[s](\dd z)\,\calN(-s(z)/\lambda,\beta/\lambda)(\dd a)$ with
    $\nu[s](\dd z)=Z_*^{-1}e^{s(z)^2/(2\lambda\beta)}\nu_0(\dd z)$,
    $Z_*=\int e^{s^2/(2\lambda\beta)}\dd\nu_0$. (Completing the square,
    $a s+\frac\lambda2a^2=\frac\lambda2(a+s/\lambda)^2-\frac{s^2}{2\lambda}$.) -/)]
theorem gibbs_linear_map_swap (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ} (hs : Measurable s) :
    (gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2).map Prod.swap =
      gibbs ν₀ 1 (fun z => -(s z ^ 2) / (2 * lam * β)) ⊗ₘ ampKernel lam β s := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hD : Measurable fun θ : ℝ × Z => ENNReal.ofReal (Real.exp (-(θ.1 * s θ.2) / β)) :=
    ((measurable_fst.mul (hs.comp measurable_snd)).neg.div_const β).exp.ennreal_ofReal
  have hE : Measurable fun z => ENNReal.ofReal (Real.exp (s z ^ 2 / (2 * lam * β))) := by
    fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg measurable_swap, Measure.lintegral_compProd hg]
  simp only [gibbs, neg_neg_sq_div_div_one]
  have h1 := lintegral_withDensity_eq_lintegral_mul (gibbsRef lam β ν₀) hD
    (hg.comp measurable_swap)
  have h2 := lintegral_withDensity_eq_lintegral_mul ν₀ hE
    (hg.lintegral_kernel_prod_right' (κ := ampKernel lam β s))
  simp only [Pi.mul_apply, Function.comp_apply] at h1 h2
  rw [lintegral_smul_measure, lintegral_smul_measure, h1, h2,
    lintegral_exp_neg_linear_gibbsRef ν₀ hlam hβ hs]
  congr 1
  exact lintegral_exp_neg_linear_mul_gibbsRef ν₀ hlam hβ hs hg

/-- The hidden marginal of `ρ_s = gibbs μ_U β (a s(z))` is `ν[s] = gibbs ν₀ 1 (−s²/(2λβ))`. -/
@[blueprint "lem:gibbs-linear-hidden-marginal"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-linear-disintegration},
    $\nu_{\rho_s}=\nu[s]$, i.e.
    $\nu_{\rho_s}(\dd z)=Z_*^{-1}e^{s(z)^2/(2\lambda\beta)}\nu_0(\dd z)$. -/)]
theorem hiddenMarginal_gibbs_linear (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) (ρ : Measure (ℝ × Z))
    (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) :
    hiddenMarginal ρ = gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β) := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have h : hiddenMarginal ρ = (ρ.map Prod.swap).fst := by
    rw [Measure.fst_map_swap]; rfl
  rw [h, hρ, gibbs_linear_map_swap ν₀ hlam hβ hs, Measure.fst_compProd]

/-- The disintegration of `ρ_s` through its own hidden marginal:
`ρ_s.map swap = ν_{ρ_s} ⊗ κ_s`. -/
theorem map_swap_gibbs_linear (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ} (hs : Measurable s)
    (ρ : Measure (ℝ × Z)) (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) :
    ρ.map Prod.swap = hiddenMarginal ρ ⊗ₘ ampKernel lam β s := by
  rw [hiddenMarginal_gibbs_linear ν₀ hlam hβ hs ρ hρ, hρ, gibbs_linear_map_swap ν₀ hlam hβ hs]

/-- The conditional mean amplitude of `ρ_s` is `−s/λ`, `ν_{ρ_s}`-a.e. (uniqueness of the
disintegration and the mean of `𝒩(−s(z)/λ, β/λ)`). -/
@[blueprint "lem:gibbs-linear-conditional-mean"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-linear-disintegration},
    $m_{\rho_s}(z)=-s(z)/\lambda$ for $\nu_{\rho_s}$-a.e.\ $z$. -/)]
theorem condMeanAmp_gibbs_linear (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2) :
    condMeanAmp ρ =ᵐ[hiddenMarginal ρ] fun z => -s z / lam := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hdis : ρ.map Prod.swap = (ρ.map Prod.swap).fst ⊗ₘ ampKernel lam β s := by
    rw [Measure.fst_map_swap]
    exact map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ
  have h := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (ampKernel lam β s) hdis
  rw [Measure.fst_map_swap] at h
  filter_upwards [h] with z hz
  unfold condMeanAmp
  rw [← hz, ampKernel_apply hs, integral_id_gaussianReal]

/-- The realization of `ρ_s` is the synthesis of `−s/λ` against `ν_{ρ_s}`:
`F_{ρ_s}(x) = ∫ (−s(z)/λ) φ_z(x) ν_{ρ_s}(dz)` (Fubini through the disintegration). -/
@[blueprint "lem:gibbs-linear-realization"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-linear-disintegration},
    $F_{\rho_s}(x)=\int_Z\bigl(-s(z)/\lambda\bigr)\varphi_z(x)\,\nu_{\rho_s}(\dd z)
    =(S_{\nu_{\rho_s}}(-s/\lambda))(x)$ for every $x$. -/)]
theorem realization_gibbs_linear (Φ : Feature X Z) (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2)
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    realization Φ ρ = synthesisFun Φ (hiddenMarginal ρ) fun z => -s z / lam := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  funext x
  have hmeas : Measurable fun p : Z × ℝ => p.2 * Φ p.1 x :=
    measurable_snd.mul ((Φ.measurable_swap x).comp measurable_fst)
  have hint : Integrable (fun p : Z × ℝ => p.2 * Φ p.1 x) (ρ.map Prod.swap) := by
    rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_swap.aemeasurable]
    exact integrable_fst_mul_feature Φ ρ hfst x
  rw [map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ] at hint
  calc realization Φ ρ x = ∫ p, p.2 * Φ p.1 x ∂ρ.map Prod.swap := by
        rw [integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable]; rfl
    _ = ∫ z, ∫ a, a * Φ z x ∂ampKernel lam β s z ∂hiddenMarginal ρ := by
        rw [map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ]
        exact Measure.integral_compProd hint
    _ = synthesisFun Φ (hiddenMarginal ρ) (fun z => -s z / lam) x := by
        unfold synthesisFun
        congr 1; funext z
        rw [integral_mul_const, ampKernel_apply hs, integral_id_gaussianReal]

/-- For bounded measurable `s`, `e^{s²/(2λβ)} ∈ L¹(ν₀)` (in the form of the normalizing constant
of `gibbs ν₀ 1 (−s²/(2λβ))`). -/
theorem integrable_exp_hiddenGibbs (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    Integrable (fun z => Real.exp (-(-(s z ^ 2) / (2 * lam * β)) / 1)) ν₀ := by
  refine Integrable.of_bound (by fun_prop) (Real.exp (C ^ 2 / (2 * lam * β)))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_neg_sq_div_div_one]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2

/-- The hidden Gibbs law `ν[s] = gibbs ν₀ 1 (−s²/(2λβ))` of a bounded measurable `s` is a
probability measure. -/
theorem isProbabilityMeasure_hiddenGibbs (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    IsProbabilityMeasure (gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β)) :=
  isProbabilityMeasure_gibbs (integrable_exp_hiddenGibbs ν₀ hlam hβ hs hC)

/-- The hidden Gibbs law and `ν₀` are mutually absolutely continuous. -/
theorem hiddenGibbs_absolutelyContinuous (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    (gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β)) ≪ ν₀ ∧
      ν₀ ≪ gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β) :=
  ⟨gibbs_absolutelyContinuous (integrable_exp_hiddenGibbs ν₀ hlam hβ hs hC),
    absolutelyContinuous_gibbs (integrable_exp_hiddenGibbs ν₀ hlam hβ hs hC)⟩

/-- **The two-sided density bound.** For `|s| ≤ C` and `c = C²/(2λβ)`, the hidden Gibbs law
has a density `w` with respect to `ν₀` with `e^{−c} ≤ w ≤ e^{c}` everywhere. -/
@[blueprint "lem:gibbs-linear-density-ratio"
  (statement := /-- Let $s$ be measurable with $|s|\le C$ and $c:=C^2/(2\lambda\beta)$. Then
    $\nu[s]=w\,\nu_0$ with $w=Z_*^{-1}e^{s^2/(2\lambda\beta)}$, $1\le Z_*\le e^c$, hence
    $e^{-c}\le w\le e^{c}$ everywhere; in particular $\nu[s]$ and $\nu_0$ are mutually
    absolutely continuous. -/)]
theorem hiddenGibbs_eq_withDensity (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) :
    ∃ w : Z → ℝ, Measurable w ∧
      (∀ z, Real.exp (-(C ^ 2 / (2 * lam * β))) ≤ w z ∧
        w z ≤ Real.exp (C ^ 2 / (2 * lam * β))) ∧
      (gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β)) =
        ν₀.withDensity fun z => ENNReal.ofReal (w z) := by
  have hexp := integrable_exp_hiddenGibbs ν₀ hlam hβ hs hC
  set c := C ^ 2 / (2 * lam * β) with hc
  set e : Z → ℝ := fun z => Real.exp (-(-(s z ^ 2) / (2 * lam * β)) / 1) with he
  set Zs := ∫ z, e z ∂ν₀ with hZs
  have h1 : ∀ z, 1 ≤ e z := fun z => by
    simp only [he, neg_neg_sq_div_div_one]
    exact Real.one_le_exp (by positivity)
  have h2 : ∀ z, e z ≤ Real.exp c := fun z => by
    simp only [he, neg_neg_sq_div_div_one]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
  have hZ1 : 1 ≤ Zs := by
    calc (1 : ℝ) = ∫ _z, (1 : ℝ) ∂ν₀ := by simp
      _ ≤ Zs := integral_mono (integrable_const _) hexp h1
  have hZ2 : Zs ≤ Real.exp c := by
    calc Zs ≤ ∫ _z, Real.exp c ∂ν₀ := integral_mono hexp (integrable_const _) h2
      _ = Real.exp c := by simp
  have hZpos : 0 < Zs := by linarith
  have hec : 0 ≤ Real.exp c := (Real.exp_pos _).le
  refine ⟨fun z => e z / Zs, by fun_prop, fun z => ⟨?_, ?_⟩, gibbs_eq_withDensity hexp⟩
  · calc Real.exp (-c) = 1 / Real.exp c := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / Zs := one_div_le_one_div_of_le hZpos hZ2
      _ ≤ e z / Zs := by gcongr; exact h1 z
  · calc e z / Zs ≤ Real.exp c / Zs := by gcongr; exact h2 z
      _ ≤ Real.exp c / 1 := by gcongr
      _ = Real.exp c := div_one _

/-- The first absolute moment of `ρ_s`: `∫ |a| dρ_s ≤ C/λ + √(2β/(πλ))`. -/
@[blueprint "lem:gibbs-linear-abs-moment"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-linear-disintegration},
    $\int|a|\dd\rho_s\le\int|s/\lambda|\dd\nu_{\rho_s}+\sqrt{2\beta/(\pi\lambda)}
    \le C/\lambda+\sqrt{2\beta/(\pi\lambda)}$ (the Gaussian bound
    $\E|X|\le|\mu|+\sigma\sqrt{2/\pi}$ for $X\sim\calN(\mu,\sigma^2)$). -/)]
theorem integral_abs_fst_gibbs_linear_le (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) (ρ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ] (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2)
    (hfst : Integrable (fun θ : ℝ × Z => θ.1) ρ) :
    ∫ θ, |θ.1| ∂ρ ≤ C / lam + √(2 * β / (π * lam)) := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  have hmeas : Measurable fun p : Z × ℝ => |p.2| := measurable_snd.abs
  have hint : Integrable (fun p : Z × ℝ => |p.2|) (ρ.map Prod.swap) := by
    rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_swap.aemeasurable]
    exact hfst.abs
  rw [map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ] at hint
  have hsw : ∫ θ, |θ.1| ∂ρ = ∫ p, |p.2| ∂ρ.map Prod.swap := by
    rw [integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable]; rfl
  rw [hsw, map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ, Measure.integral_compProd hint]
  have hsqrt : √(2 * (β / lam) / π) = √(2 * β / (π * lam)) := by
    congr 1; field_simp
  /-- Step 1: the inner Gaussian moment bound. -/
  have hinner : ∀ z, ∫ a, |a| ∂ampKernel lam β s z ≤ |-s z / lam| + √(2 * β / (π * lam)) := by
    intro z
    rw [ampKernel_apply hs, ← hsqrt]
    have := integral_abs_gaussianReal_le (-s z / lam) (β / lam).toNNReal
    rwa [hvc] at this
  /-- Step 2: integrate against the hidden marginal. -/
  have hF : Integrable (fun z => ∫ a, |a| ∂ampKernel lam β s z) (hiddenMarginal ρ) := by
    have := ((Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint).2
    simpa only [Real.norm_eq_abs, abs_abs] using this
  have hbound : ∀ z, |-s z / lam| + √(2 * β / (π * lam)) ≤ C / lam + √(2 * β / (π * lam)) := by
    intro z
    rw [abs_div, abs_neg, abs_of_pos hlam]
    gcongr
    exact hC z
  have hG : Integrable (fun z => |-s z / lam| + √(2 * β / (π * lam))) (hiddenMarginal ρ) :=
    Integrable.of_bound (by fun_prop) (C / lam + √(2 * β / (π * lam)))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hbound z)
  calc ∫ z, ∫ a, |a| ∂ampKernel lam β s z ∂hiddenMarginal ρ
      ≤ ∫ z, (|-s z / lam| + √(2 * β / (π * lam))) ∂hiddenMarginal ρ :=
        integral_mono hF hG hinner
    _ ≤ ∫ _z, (C / lam + √(2 * β / (π * lam))) ∂hiddenMarginal ρ :=
        integral_mono hG (integrable_const _) hbound
    _ = C / lam + √(2 * β / (π * lam)) := by simp

/-- The second moment of `ρ_s`: `∫ a² dρ_s = ∫ (s/λ)² dν_{ρ_s} + β/λ`. -/
@[blueprint "lem:gibbs-linear-sq-moment"
  (statement := /-- Under the hypotheses of Lemma~\ref{lem:gibbs-linear-disintegration},
    $\int a^2\dd\rho_s=\int(s/\lambda)^2\dd\nu_{\rho_s}+\beta/\lambda$ (the Gaussian identity
    $\E X^2=\mu^2+\sigma^2$). -/)]
theorem integral_fst_sq_gibbs_linear (hlam : 0 < lam) (hβ : 0 < β) {s : Z → ℝ}
    (hs : Measurable s) {C : ℝ} (hC : ∀ z, |s z| ≤ C) (ρ : Measure (ℝ × Z))
    [IsProbabilityMeasure ρ] (hρ : ρ = gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2)
    (hsq : Integrable (fun θ : ℝ × Z => θ.1 ^ 2) ρ) :
    ∫ θ, θ.1 ^ 2 ∂ρ = ∫ z, (s z / lam) ^ 2 ∂hiddenMarginal ρ + β / lam := by
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hvc : (((β / lam).toNNReal : ℝ≥0) : ℝ) = β / lam := Real.coe_toNNReal _ (by positivity)
  have hmeas : Measurable fun p : Z × ℝ => p.2 ^ 2 := measurable_snd.pow_const 2
  have hint : Integrable (fun p : Z × ℝ => p.2 ^ 2) (ρ.map Prod.swap) := by
    rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_swap.aemeasurable]
    exact hsq
  rw [map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ] at hint
  have hsw : ∫ θ, θ.1 ^ 2 ∂ρ = ∫ p, p.2 ^ 2 ∂ρ.map Prod.swap := by
    rw [integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable]; rfl
  rw [hsw, map_swap_gibbs_linear ν₀ hlam hβ hs ρ hρ, Measure.integral_compProd hint]
  have hinner : ∀ z, ∫ a, a ^ 2 ∂ampKernel lam β s z = (s z / lam) ^ 2 + β / lam := by
    intro z
    rw [ampKernel_apply hs, integral_sq_gaussianReal, hvc, neg_div, neg_sq]
  simp_rw [hinner]
  have hm : Integrable (fun z => (s z / lam) ^ 2) (hiddenMarginal ρ) :=
    Integrable.of_bound (by fun_prop) ((C / lam) ^ 2) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_div, abs_of_pos hlam]
      gcongr
      exact hC z)
  rw [integral_add hm (integrable_const _)]
  simp

end LinearGibbs

/-! ### Theorem `thm:m1`: the minimizer -/

section Theorem

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- The norm bound `‖toLp g‖_{L²(ν)} ≤ C` for a probability measure `ν` and `|g| ≤ C`. -/
theorem norm_toLp_le_of_bound (ν : Measure Z) [IsProbabilityMeasure ν] {g : Z → ℝ}
    (hg : MemLp g 2 ν) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ z ∂ν, |g z| ≤ C) : ‖hg.toLp g‖ ≤ C := by
  rw [Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal hC0
  calc eLpNorm g 2 ν ≤ ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C :=
        eLpNorm_le_of_ae_bound (hC.mono fun z hz => by rwa [Real.norm_eq_abs])
    _ = ENNReal.ofReal C := by simp

variable (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
  (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤)
  (hmin : ∀ ρ' ∈ Domain lam β ν₀, freeEnergy Φ P f lam β ν₀ ρ ≤ freeEnergy Φ P f lam β ν₀ ρ')

include hlam hβ hρ hmin

/-- **`thm:m1` (a), decomposition.** `ρ*(da dz) = ν*(dz) 𝒩(−s*(z)/λ, β/λ)(da)`, as
`ρ*.map swap = ν* ⊗ κ_{s*}` and `ρ* = (ν* ⊗ κ_{s*}).map swap`. -/
@[blueprint "thm:m1-decomposition"
  (statement := /-- Let $\rho^*$ be the minimizer of $\calF$ on $\calD$, $s^*:=S^*r_{\rho^*}$ and
    $\nu^*:=\nu_{\rho^*}$. Then
    $\rho^*(\dd a\dd z)=\nu^*(\dd z)\,\calN\bigl(-s^*(z)/\lambda,\beta/\lambda\bigr)(\dd a)$. -/)]
theorem map_swap_eq_compProd_of_isMinimizer :
    ρ.map Prod.swap =
        hiddenMarginal ρ ⊗ₘ ampKernel lam β (analysis Φ P (residualLp Φ P f ρ)) ∧
      ρ = (hiddenMarginal ρ ⊗ₘ ampKernel lam β (analysis Φ P (residualLp Φ P f ρ))).map
        Prod.swap := by
  have hs : Measurable (analysis Φ P (residualLp Φ P f ρ)) :=
    measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have h := map_swap_gibbs_linear ν₀ hlam hβ hs ρ
    (eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin)
  refine ⟨h, ?_⟩
  rw [← h, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- **`thm:m1` (a), the hidden marginal.** `ν* = gibbs ν₀ 1 (−s*²/(2λβ))`, i.e.
`ν*(dz) ∝ e^{s*(z)²/(2λβ)} ν₀(dz)` (with `ν₀ ∝ e^{−V/β} dz` this is the paper's
`Z_*⁻¹ exp(s*(z)²/(2λβ) − V(z)/β) dz`). -/
@[blueprint "thm:m1-hidden-marginal"
  (statement := /-- With the notation of Theorem~\ref{thm:m1-decomposition},
    $\nu^*(\dd z)=Z_*^{-1}\exp\bigl(\frac{s^*(z)^2}{2\lambda\beta}\bigr)\nu_0(\dd z)$ with
    $Z_*=\int_Z\exp\bigl(\frac{s^*(z)^2}{2\lambda\beta}\bigr)\nu_0(\dd z)<\infty$; with
    $\nu_0=Z_0^{-1}e^{-V/\beta}\dd z$ this is
    $\nu^*(\dd z)\propto\exp\bigl(\frac{s^*(z)^2}{2\lambda\beta}-\frac{V(z)}\beta\bigr)\dd z$. -/)]
theorem hiddenMarginal_eq_of_isMinimizer :
    hiddenMarginal ρ =
      gibbs ν₀ 1 fun z => -(analysis Φ P (residualLp Φ P f ρ) z ^ 2) / (2 * lam * β) :=
  hiddenMarginal_gibbs_linear ν₀ hlam hβ (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable)
    ρ (eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin)

/-- **`thm:m1` (a)/(d), equivalence.** `ν* ≪ ν₀` and `ν₀ ≪ ν*`. -/
@[blueprint "thm:m1-equivalence"
  (statement := /-- The measures $\nu^*$ and $\nu_0$ are mutually absolutely continuous. -/)]
theorem hiddenMarginal_equiv_of_isMinimizer :
    hiddenMarginal ρ ≪ ν₀ ∧ ν₀ ≪ hiddenMarginal ρ := by
  rw [hiddenMarginal_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin]
  exact hiddenGibbs_absolutelyContinuous ν₀ hlam hβ
    (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable) (abs_analysis_le Φ P _)

/-- **`thm:m1` (b), the conditional mean amplitude.** `m* = −s*/λ`, `ν*`-a.e. -/
@[blueprint "thm:m1-conditional-mean"
  (statement := /-- $m_{\rho^*}(z)=-s^*(z)/\lambda$ for $\nu^*$-a.e.\ $z$ (the conditional law
    of $a$ given $z$ is $\calN(-s^*(z)/\lambda,\beta/\lambda)$). -/)]
theorem condMeanAmp_eq_of_isMinimizer :
    condMeanAmp ρ =ᵐ[hiddenMarginal ρ] fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam :=
  condMeanAmp_gibbs_linear ν₀ hlam hβ (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable)
    ρ (eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin)

/-- `m* ∈ L²(ν*)`. -/
theorem memLp_condMeanAmp_of_isMinimizer : MemLp (condMeanAmp ρ) 2 (hiddenMarginal ρ) :=
  (memLp_neg_analysis_div Φ P (hiddenMarginal ρ) (residualLp Φ P f ρ)).ae_eq
    (condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).symm

/-- **`thm:m1` (b), the coefficient measure.** `Πρ* = m* ν*`, with `m* = −s*/λ`. -/
@[blueprint "thm:m1-coefficient"
  (statement := /-- $\Pi\rho^*=m_{\rho^*}\,\nu^*$ with $m_{\rho^*}=-s^*/\lambda$, i.e.
    $\Pi\rho^*(A)=\int_A\bigl(-s^*(z)/\lambda\bigr)\nu^*(\dd z)$ for measurable $A\subseteq Z$. -/)]
theorem coeffMeasure_eq_of_isMinimizer :
    coeffMeasure ρ = (hiddenMarginal ρ).withDensityᵥ
      fun z => -analysis Φ P (residualLp Φ P f ρ) z / lam := by
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |s z| ≤ ‖residualLp Φ P f ρ‖ := abs_analysis_le Φ P _
  have hgibbs := eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hm : Integrable (fun z => -s z / lam) (hiddenMarginal ρ) :=
    Integrable.of_bound (by fun_prop) (‖residualLp Φ P f ρ‖ / lam) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hlam]
      gcongr
      exact hC z)
  have hmeas : Measurable fun p : Z × ℝ => p.2 := measurable_snd
  have hint : Integrable (fun p : Z × ℝ => p.2) (ρ.map Prod.swap) := by
    rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_swap.aemeasurable]
    exact hfst
  rw [map_swap_gibbs_linear ν₀ hlam hβ hs ρ hgibbs] at hint
  refine VectorMeasure.ext fun A hA => ?_
  rw [coeffMeasure, VectorMeasure.map_apply _ measurable_snd hA,
    withDensityᵥ_apply hfst (measurable_snd hA), withDensityᵥ_apply hm hA]
  /-- Step 1: transport the set integral through the disintegration. -/
  have h1 : ∫ θ in Prod.snd ⁻¹' A, θ.1 ∂ρ = ∫ p in A ×ˢ Set.univ, p.2 ∂ρ.map Prod.swap := by
    rw [setIntegral_map (hA.prod MeasurableSet.univ) hmeas.aestronglyMeasurable
      measurable_swap.aemeasurable]
    have hset : Prod.swap ⁻¹' (A ×ˢ (Set.univ : Set ℝ)) = (Prod.snd ⁻¹' A : Set (ℝ × Z)) := by
      ext θ; simp
    rw [hset]; rfl
  rw [h1, map_swap_gibbs_linear ν₀ hlam hβ hs ρ hgibbs,
    Measure.setIntegral_compProd hA MeasurableSet.univ hint.integrableOn]
  /-- Step 2: the inner integral is the Gaussian mean `−s(z)/λ`. -/
  refine setIntegral_congr_fun hA fun z _ => ?_
  simp only [Measure.restrict_univ]
  rw [ampKernel_apply hs, integral_id_gaussianReal]

/-- **`thm:m1` (b), the null-space statement.** In `L²(ν*)`, `m* = −λ⁻¹ S_{ν*}* r*`, so
`m* ∈ ran S_{ν*}* ⊆ (ker S_{ν*})^⊥`. -/
@[blueprint "thm:m1-nullspace"
  (statement := /-- In $L^2(\nu^*)$, $m_{\rho^*}=-\lambda^{-1}S_{\nu^*}^*r^*\in\ran S_{\nu^*}^*
    \subseteq(\ker S_{\nu^*})^\perp$. -/)]
theorem toLp_condMeanAmp_eq_of_isMinimizer :
    (memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).toLp (condMeanAmp ρ) =
      -(1 / lam) • synthesisAdjoint Φ P (hiddenMarginal ρ) (residualLp Φ P f ρ) := by
  rw [← toLp_neg_analysis_div]
  exact MemLp.toLp_congr _ _ (condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin)

/-- **`thm:m1` (c), kernel ridge regression.** `r* = −λ (K* + λ)⁻¹ f`,
`F_{ρ*} = K* (K* + λ)⁻¹ f`, `m* = R_{λ,ν*} f` (`ν*`-a.e.) and `s* = −λ R_{λ,ν*} f`. -/
@[blueprint "thm:m1-krr"
  (statement := /-- With $K^*:=K_{\nu^*}$,
    \[
      r^*=-\lambda(K^*+\lambda)^{-1}f,\qquad F_{\rho^*}=K^*(K^*+\lambda)^{-1}f,\qquad
      m_{\rho^*}=S^*(K^*+\lambda)^{-1}f=\Rlam{\nu^*}f\ (\nu^*\text{-a.e.}),\qquad
      s^*=-\lambda\Rlam{\nu^*}f .
    \]
    (Proof: $F_{\rho^*}=S_{\nu^*}m_{\rho^*}=-\lambda^{-1}K^*r^*$ by
    Lemma~\ref{lem:gibbs-linear-realization} and Theorem~\ref{thm:m1-nullspace}, so
    $(K^*+\lambda)r^*=-\lambda f$, and $K^*+\lambda$ is invertible.) -/)]
theorem krr_of_isMinimizer :
    residualLp Φ P f ρ = -lam • kernelResolvent Φ P (hiddenMarginal ρ) lam f ∧
      realizationLp Φ P ρ =
        kernelOp Φ P (hiddenMarginal ρ) (kernelResolvent Φ P (hiddenMarginal ρ) lam f) ∧
      condMeanAmp ρ =ᵐ[hiddenMarginal ρ] regRidgelet Φ P (hiddenMarginal ρ) lam f ∧
      analysis Φ P (residualLp Φ P f ρ) =
        fun z => -lam * regRidgelet Φ P (hiddenMarginal ρ) lam f z := by
  set ν := hiddenMarginal ρ with hν_def
  set r := residualLp Φ P f ρ with hr_def
  set F := realizationLp Φ P ρ with hF_def
  set s := analysis Φ P r with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hgibbs := eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hr : r = F - f := rfl
  /-- Step 1: `F_{ρ*} = S_{ν*} (−s*/λ) = −λ⁻¹ K* r*`. -/
  have hF : F = synthesis Φ P ν ((memLp_neg_analysis_div Φ P ν r).toLp fun z => -s z / lam) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_realizationLp Φ P ρ hfst, coeFn_synthesis Φ P ν
      ((memLp_neg_analysis_div Φ P ν r).toLp fun z => -s z / lam)] with x h1 h2
    rw [h1, h2, synthesisFun_congr_ae Φ (MemLp.coeFn_toLp _),
      realization_gibbs_linear ν₀ Φ hlam hβ hs ρ hgibbs hfst]
  rw [toLp_neg_analysis_div, map_smul] at hF
  have hFK : F = -(1 / lam) • kernelOp Φ P ν r := hF
  /-- Step 2: `(K* + λ) r* = −λ f`, hence `r* = −λ (K* + λ)⁻¹ f`. -/
  have h1 : kernelOp Φ P ν r + lam • r = -lam • f := by
    have hc : lam * -(1 / lam) = -1 := by field_simp
    calc kernelOp Φ P ν r + lam • r = kernelOp Φ P ν r + lam • (F - f) := by rw [← hr]
      _ = kernelOp Φ P ν r + (lam • F - lam • f) := by rw [smul_sub]
      _ = kernelOp Φ P ν r + ((lam * -(1 / lam)) • kernelOp Φ P ν r - lam • f) := by
          rw [hFK, smul_smul]
      _ = -lam • f := by rw [hc, neg_one_smul, neg_smul]; abel
  have h2 : r = -lam • kernelResolvent Φ P ν lam f := by
    have := kernelResolvent_kernelOp_add_smul Φ P ν lam hlam r
    rw [kernelOp_add_smul_apply, h1, map_smul] at this
    exact this.symm
  /-- Step 3: `F_{ρ*} = f + r* = K* (K* + λ)⁻¹ f`. -/
  have h3 : F = kernelOp Φ P ν (kernelResolvent Φ P ν lam f) := by
    have hKR := eq_sub_of_add_eq (kernelOp_kernelResolvent_add_smul Φ P ν lam hlam f)
    rw [hKR, sub_eq_iff_eq_add.mp hr.symm, h2, neg_smul]
    abel
  /-- Step 4: `s* = −λ R f` and `m* = R f`. -/
  have h4 : s = fun z => -lam * regRidgelet Φ P ν lam f z := by
    rw [hs_def, h2, analysis_smul]
    rfl
  refine ⟨h2, h3, ?_, h4⟩
  filter_upwards [condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] with z hz
  rw [hz]
  change -s z / lam = regRidgelet Φ P ν lam f z
  rw [h4]
  field_simp

/-- **`thm:m1` (d), the bounds.** `‖r*‖ ≤ ‖f‖`, `|s*| ≤ ‖f‖`, `|m*| ≤ ‖f‖/λ` (pointwise for the
version `−s*/λ`, `ν*`-a.e. for `m*`) and `‖m*‖_{L²(ν*)} ≤ ‖f‖/(2√λ)`. -/
@[blueprint "thm:m1-bounds"
  (statement := /-- With $\|f\|:=\|f\|_{L^2(P_X)}$,
    $\|r^*\|\le\|f\|$, $\sup_z|s^*(z)|\le\|f\|$, $|m_{\rho^*}|\le\|f\|/\lambda$ and
    $\|m_{\rho^*}\|_{L^2(\nu^*)}\le\|f\|/(2\sqrt\lambda)$. -/)]
theorem bounds_of_isMinimizer :
    ‖residualLp Φ P f ρ‖ ≤ ‖f‖ ∧
      (∀ z, |analysis Φ P (residualLp Φ P f ρ) z| ≤ ‖f‖) ∧
      (∀ z, |-analysis Φ P (residualLp Φ P f ρ) z / lam| ≤ ‖f‖ / lam) ∧
      (∀ᵐ z ∂hiddenMarginal ρ, |condMeanAmp ρ z| ≤ ‖f‖ / lam) ∧
      ‖(memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).toLp (condMeanAmp ρ)‖ ≤
        ‖f‖ / (2 * √lam) := by
  obtain ⟨hr, -, hm, hs⟩ := krr_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  set ν := hiddenMarginal ρ with hν_def
  /-- `‖r*‖ = ‖λ (K* + λ)⁻¹ f‖ ≤ ‖f‖` by `lem:operators` (5). -/
  have h1 : ‖residualLp Φ P f ρ‖ ≤ ‖f‖ := by
    rw [hr, neg_smul, norm_neg]
    have := (lam • kernelResolvent Φ P ν lam).le_opNorm f
    rw [smul_apply] at this
    calc ‖lam • kernelResolvent Φ P ν lam f‖ ≤ ‖lam • kernelResolvent Φ P ν lam‖ * ‖f‖ := this
      _ ≤ 1 * ‖f‖ := by gcongr; exact norm_smul_kernelResolvent_le Φ P ν lam hlam
      _ = ‖f‖ := one_mul _
  have h2 : ∀ z, |analysis Φ P (residualLp Φ P f ρ) z| ≤ ‖f‖ := fun z =>
    (abs_analysis_le Φ P _ z).trans h1
  have h3 : ∀ z, |-analysis Φ P (residualLp Φ P f ρ) z / lam| ≤ ‖f‖ / lam := fun z => by
    rw [abs_div, abs_neg, abs_of_pos hlam]
    gcongr
    exact h2 z
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · filter_upwards [condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] with z hz
    rw [hz]
    exact h3 z
  · /-- `‖m*‖_{L²(ν*)} = ‖S_{ν*}* (K* + λ)⁻¹ f‖ ≤ ‖f‖/(2√λ)` by `lem:operators` (4). -/
    have heq : (memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).toLp (condMeanAmp ρ) =
        (memLp_regRidgelet Φ P ν lam f).toLp (regRidgelet Φ P ν lam f) :=
      MemLp.toLp_congr _ _ hm
    rw [heq, toLp_regRidgelet_eq]
    exact norm_synthesisAdjoint_kernelResolvent_le Φ P ν lam hlam f

/-- **`thm:m1` (d), the moment bounds.** `∫ |a| dρ* ≤ ‖f‖/λ + √(2β/(πλ))` and
`∫ a² dρ* = ‖m*‖²_{L²(ν*)} + β/λ ≤ min(‖f‖²/λ², ‖f‖²/(4λ)) + β/λ`. -/
@[blueprint "thm:m1-moments"
  (statement := /-- $\int|a|\dd\rho^*\le\frac{\|f\|}\lambda+\sqrt{\frac{2\beta}{\pi\lambda}}$ and
    $\int a^2\dd\rho^*=\|m_{\rho^*}\|_{L^2(\nu^*)}^2+\frac\beta\lambda
    \le\min\bigl\{\frac{\|f\|^2}{\lambda^2},\frac{\|f\|^2}{4\lambda}\bigr\}+\frac\beta\lambda$. -/)]
theorem moments_of_isMinimizer :
    ∫ θ, |θ.1| ∂ρ ≤ ‖f‖ / lam + √(2 * β / (π * lam)) ∧
      ∫ θ, θ.1 ^ 2 ∂ρ =
        ‖(memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).toLp (condMeanAmp ρ)‖ ^ 2
          + β / lam ∧
      ∫ θ, θ.1 ^ 2 ∂ρ ≤ min (‖f‖ ^ 2 / lam ^ 2) (‖f‖ ^ 2 / (4 * lam)) + β / lam := by
  obtain ⟨-, -, h3, -, h5⟩ := bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  have hs : Measurable s := measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable
  have hC : ∀ z, |s z| ≤ ‖f‖ := (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2.1
  have hgibbs := eq_gibbs_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  obtain ⟨hfst, hsq⟩ := integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ
  set m := (memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).toLp (condMeanAmp ρ)
    with hm_def
  /-- `‖m*‖² = ∫ (s*/λ)² dν*`. -/
  have hmsq : ‖m‖ ^ 2 = ∫ z, (s z / lam) ^ 2 ∂hiddenMarginal ρ := by
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_condMeanAmp_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin),
      condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] with z h1 h2
    rw [h1, h2, neg_div, neg_sq]
  have hsqeq := integral_fst_sq_gibbs_linear ν₀ hlam hβ hs hC ρ hgibbs hsq
  rw [← hmsq] at hsqeq
  refine ⟨integral_abs_fst_gibbs_linear_le ν₀ hlam hβ hs hC ρ hgibbs hfst, hsqeq, ?_⟩
  /-- The two bounds on `‖m*‖`: `‖f‖/λ` (sup bound) and `‖f‖/(2√λ)`. -/
  have hb1 : ‖m‖ ≤ ‖f‖ / lam := by
    rw [hm_def]
    refine norm_toLp_le_of_bound (hiddenMarginal ρ) _ (by positivity) ?_
    filter_upwards [condMeanAmp_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin] with z hz
    rw [hz]; exact h3 z
  have hb1' : ‖m‖ ^ 2 ≤ ‖f‖ ^ 2 / lam ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb1 2
  have hb2' : ‖m‖ ^ 2 ≤ ‖f‖ ^ 2 / (4 * lam) := by
    have := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rwa [div_pow, mul_pow, Real.sq_sqrt hlam.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  rw [hsqeq]
  gcongr
  exact le_min hb1' hb2'

/-- **`thm:m1` (d), the density ratio.** With `c = ‖f‖²/(2λβ)`, `ν* = w ν₀` for a measurable `w`
with `e^{−c} ≤ w ≤ e^{c}` everywhere. -/
@[blueprint "thm:m1-density-ratio"
  (statement := /-- With $c:=\|f\|^2/(2\lambda\beta)$,
    $\frac{\dd\nu^*}{\dd\nu_0}(z)=\frac{Z_0}{Z_*}\exp\bigl(\frac{s^*(z)^2}{2\lambda\beta}\bigr)$
    and $e^{-c}\le\frac{\dd\nu^*}{\dd\nu_0}(z)\le e^{c}$ for all $z$. -/)]
theorem density_ratio_of_isMinimizer :
    ∃ w : Z → ℝ, Measurable w ∧
      (∀ z, Real.exp (-(‖f‖ ^ 2 / (2 * lam * β))) ≤ w z ∧
        w z ≤ Real.exp (‖f‖ ^ 2 / (2 * lam * β))) ∧
      hiddenMarginal ρ = ν₀.withDensity fun z => ENNReal.ofReal (w z) := by
  rw [hiddenMarginal_eq_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin]
  exact hiddenGibbs_eq_withDensity ν₀ hlam hβ
    (measurable_analysis Φ P (Lp.memLp _).aestronglyMeasurable)
    (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).2.1

/-- **`thm:m1` (e), the value of the risk.**
`L(ρ*) = (λ²/2) ‖(K* + λ)⁻¹ f‖² ≤ ½‖f‖²`. -/
@[blueprint "thm:m1-risk"
  (statement := /-- $L(\rho^*)=\frac{\lambda^2}2\|(K^*+\lambda)^{-1}f\|_{L^2(P_X)}^2
    \le\frac12\|f\|^2$. -/)]
theorem populationRisk_of_isMinimizer :
    populationRisk Φ P f ρ = lam ^ 2 / 2 * ‖kernelResolvent Φ P (hiddenMarginal ρ) lam f‖ ^ 2 ∧
      populationRisk Φ P f ρ ≤ 1 / 2 * ‖f‖ ^ 2 := by
  obtain ⟨hr, -, -, -⟩ := krr_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin
  have h1 := (bounds_of_isMinimizer Φ P f ν₀ hlam hβ ρ hρ hmin).1
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  constructor
  · rw [hL, hr, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
    ring
  · rw [hL]
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith

/-- **`thm:m1` (e), uniqueness of the self-consistent solution.** If a bounded measurable
`s : Z → ℝ` satisfies the self-consistency equation `s = −λ R_{λ,ν[s]} f` with
`ν[s] = gibbs ν₀ 1 (−s²/(2λβ))`, then `s = s*`.  (The instance hypothesis on `ν[s]` is
automatic for bounded `s`, `isProbabilityMeasure_hiddenGibbs`, and only serves to state the
equation; the existence half is `thm:m1-krr` together with `thm:m1-hidden-marginal`.) -/
@[blueprint "thm:m1-uniqueness"
  (statement := /-- The self-consistency equation
    $s=-\lambda\,S^*(K_{\nu[s]}+\lambda)^{-1}f$,
    $\nu[s](\dd z)\propto\exp\bigl(\frac{s(z)^2}{2\lambda\beta}\bigr)\nu_0(\dd z)$,
    has exactly one bounded measurable solution, namely $s^*$: $s^*$ solves it by
    Theorems~\ref{thm:m1-hidden-marginal} and~\ref{thm:m1-krr}, and any bounded measurable
    solution $s$ satisfies $s=s^*$. (Proof: $\rho_s:=\hat\mu_{W_s}$ with $W_s=a\,s(z)$ has
    $\nu_{\rho_s}=\nu[s]$, $F_{\rho_s}=K_{\nu[s]}(K_{\nu[s]}+\lambda)^{-1}f$ and
    $S^*r_{\rho_s}=s$, so $\rho_s$ solves the self-consistency equation of
    Lemma~\ref{lem:minimizer-selfconsistent} and is the minimizer.) -/)]
theorem selfconsistent_unique_of_isMinimizer {s : Z → ℝ} (hs : Measurable s) {C : ℝ}
    (hC : ∀ z, |s z| ≤ C)
    [IsProbabilityMeasure (gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β))]
    (hsol : s = fun z =>
      -lam * regRidgelet Φ P (gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β)) lam f z) :
    s = analysis Φ P (residualLp Φ P f ρ) := by
  set νs : Measure Z := gibbs ν₀ 1 fun z => -(s z ^ 2) / (2 * lam * β) with hνs
  set ρs : Measure (ℝ × Z) := gibbs (gibbsRef lam β ν₀) β fun θ => θ.1 * s θ.2 with hρs
  haveI : IsProbabilityMeasure ρs := isProbabilityMeasure_gibbs_linear ν₀ lam hβ hs hC
  have hρskl : klDiv ρs (gibbsRef lam β ν₀) ≠ ⊤ := klDiv_gibbs_linear_ne_top ν₀ lam hβ hs hC
  have hfst := (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρs hρskl).1
  have hν : hiddenMarginal ρs = νs := hiddenMarginal_gibbs_linear ν₀ hlam hβ hs ρs rfl
  have hsz : ∀ z, -s z / lam = regRidgelet Φ P νs lam f z := fun z => by
    have h := congrFun hsol z
    beta_reduce at h
    rw [h]
    generalize regRidgelet Φ P νs lam f z = t
    field_simp
  /-- Step 1: `F_{ρ_s} = S_{ν[s]} R_{λ,ν[s]} f = K_{ν[s]} (K_{ν[s]} + λ)⁻¹ f`. -/
  have hF : realizationLp Φ P ρs =
      kernelOp Φ P νs (kernelResolvent Φ P νs lam f) := by
    change realizationLp Φ P ρs =
      synthesis Φ P νs (synthesisAdjoint Φ P νs (kernelResolvent Φ P νs lam f))
    rw [← toLp_regRidgelet_eq]
    refine Lp.ext ?_
    filter_upwards [coeFn_realizationLp Φ P ρs hfst, coeFn_synthesis Φ P νs
      ((memLp_regRidgelet Φ P νs lam f).toLp (regRidgelet Φ P νs lam f))] with x h1 h2
    rw [h1, h2, synthesisFun_congr_ae Φ (MemLp.coeFn_toLp _),
      realization_gibbs_linear ν₀ Φ hlam hβ hs ρs rfl hfst, hν]
    congr 1
    funext z
    rw [hsz z]
  /-- Step 2: `r_{ρ_s} = −λ (K_{ν[s]} + λ)⁻¹ f` and `S* r_{ρ_s} = s`. -/
  have hr : residualLp Φ P f ρs = -lam • kernelResolvent Φ P νs lam f := by
    have hKR := eq_sub_of_add_eq (kernelOp_kernelResolvent_add_smul Φ P νs lam hlam f)
    change realizationLp Φ P ρs - f = _
    rw [hF, hKR, neg_smul]
    abel
  have hself : s = analysis Φ P (residualLp Φ P f ρs) := by
    rw [hr, analysis_smul]
    funext z
    rw [congrFun hsol z]
    rfl
  /-- Step 3: `ρ_s` solves the self-consistency equation, hence is the minimizer. -/
  have hmin' := isMinimizer_of_eq_gibbs Φ P f ν₀ hlam hβ ρs hρskl (by rw [← hself])
  have heq := freeEnergy_minimizer_unique Φ P f ν₀ hlam hβ ρ ρs hρ hρskl hmin hmin'
  rw [hself, ← heq]

end Theorem

end LeanTends2Ridgelet
