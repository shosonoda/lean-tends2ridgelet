import Mathlib
import Architect
import LeanTends2Ridgelet.Setting.Dynamics
import LeanTends2Ridgelet.Dynamics.EntropySandwich
import LeanTends2Ridgelet.Structure.GibbsMinimizer
import LeanTends2Ridgelet.ToMathlib.LogSobolev.HolleyStroock
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Tensorization
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Transport

/-!
# Log-Sobolev inequality for the proximal Gibbs measures

Lemma `lem:lsi` and Corollary `cor:uniform-lsi` of the paper (Section 4), under the Gaussian
confinement (A8), `ν₀ = 𝒩(0, (β/λ_z) I)` on a finite-dimensional inner product space `Z`:

* (i) decomposition: `μ̂_ρ(da dz) = ν̂_ρ(dz) 𝒩(−s_ρ(z)/λ, β/λ)(da)` with
  `ν̂_ρ ∝ e^{s_ρ²/(2λβ)} ν₀` (`map_swap_proximalGibbs`, `hiddenMarginal_proximalGibbs`; this is
  `lem:gibbs-linear-disintegration` with `s = s_ρ`);
* (ii) transport: the shear `T_ρ(a, z) = (a + s_ρ(z)/λ, z)` pushes `μ̂_ρ` to
  `𝒩(0, β/λ) ⊗ ν̂_ρ` (`map_shear_proximalGibbs`) and is Lipschitz with constant `1 + ℓ_ρ/λ`,
  both for the sup metric of `ℝ × Z` (`lipschitzWith_shear`) and for the Euclidean metric
  (`lipschitzWith_toEuclideanMap_shear_symm`), where `ℓ_ρ ≤ L c_ρ` for a feature that is
  `L`-Lipschitz in the hidden parameter;
* (iii) `ν̂_ρ` satisfies `LSI((λ_z/β) e^{−c_ρ²/(2λβ)})`
  (`satisfiesLSI_hiddenMarginal_proximalGibbs`; Gaussian LSI and Holley–Stroock);
* (iv) `μ̂_ρ` satisfies `LSI(α(c_ρ))` with
  `α(c) = min{λ, λ_z e^{−c²/(2λβ)}} / (β (1 + L c/λ)²)` (`satisfiesLSIParam_proximalGibbs`;
  tensorization and transport by the inverse shear, a proper `C¹` map when `s_ρ` is `C¹`);
* `cor:uniform-lsi`: `c_ρ² = 2 L(ρ) ≤ 2 ℱ(ρ)` (`norm_residualLp_sq_le_two_mul_freeEnergy`), hence
  `LSI(α_*(E))` uniformly on the sublevel set `{ℱ ≤ E}` (`satisfiesLSIParam_proximalGibbs_of_le`),
  and for `ρ₀ = μ_U`: `ℱ(μ_U) = ‖f‖²/2` and `α_* = α(‖f‖)` (`freeEnergy_gibbsRef`,
  `alphaStar_freeEnergy_gibbsRef`).

The four standard facts (F1)–(F4) of the paper (cited from Bakry–Gentil–Ledoux): the Gaussian
LSI (F1) (`satisfiesLSI_gaussianReal`, `satisfiesLSI_gaussianHidden`) is stated with `sorry`
(not in Mathlib); tensorization (F2) (`satisfiesLSI_prod`), Holley–Stroock (F3)
(`satisfiesLSI_gibbs_of_bounded`) and the transport (F4) (`SatisfiesLSI.map_lipschitz`) are
proved in `ToMathlib/LogSobolev/` and restated here.  The transport is proved for proper `C¹`
Lipschitz maps (the paper's (F4) is stated for Lipschitz maps; the `C¹` version is what the
shear needs): this is why (iv) assumes that the analysis map `S* r` is `C¹` for every
`r ∈ L²(P)`.  For a smooth feature with bounded derivatives (`Feature.SmoothBounded`) this
follows from differentiation under the integral sign (`Feature.SmoothBounded.contDiff_analysis`).
(iii), (iv) and the corollary are proved from these facts.  The shear `shear` and the transport
of maps to the Euclidean product `toEuclideanMap` are defined in `Setting/Dynamics`.
-/

namespace LeanTends2Ridgelet

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal NNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Elementary properties of the log-Sobolev inequality -/

section Elementary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- `LSI(α)` implies `LSI(α')` for `0 < α' ≤ α`. -/
@[blueprint "lem:lsi-mono"
  (statement := /-- If $\mu$ satisfies $\mathrm{LSI}(\alpha)$ and $0<\alpha'\le\alpha$, then $\mu$
    satisfies $\mathrm{LSI}(\alpha')$. -/)]
theorem SatisfiesLSI.mono {μ : Measure E} {α α' : ℝ} (h : SatisfiesLSI μ α) (hα' : 0 < α')
    (hle : α' ≤ α) : SatisfiesLSI μ α' := by
  intro g hg hsupp
  refine (h g hg hsupp).trans ?_
  have hI : 0 ≤ ∫ x, ‖gradient g x‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  have h2 : 2 / α ≤ 2 / α' := div_le_div_of_nonneg_left (by norm_num) hα' hle
  exact mul_le_mul_of_nonneg_right h2 hI

end Elementary

/-! ### The standard facts (F1)–(F4) -/

section StandardFacts

/-- **(F1), the Gaussian log-Sobolev inequality (Gross).** `𝒩(m, v)` on `ℝ` satisfies
`LSI(1/v)`. -/
@[blueprint "lem:gaussian-lsi-real"
  (statement := /-- \emph{(F1, Gross.)} For $m\in\R$ and $v>0$, $\calN(m,v)$ satisfies
    $\mathrm{LSI}(1/v)$. -/)]
theorem satisfiesLSI_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    SatisfiesLSI (gaussianReal m v) (1 / v) := by
  -- TODO(lem:gaussian-lsi-real): Gaussian log-Sobolev inequality (Gross; Bakry–Émery
  -- criterion), not in Mathlib
  sorry

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **(F1) for the Gaussian hidden law.** `ν₀ = 𝒩(0, (β/λ_z) I)` satisfies `LSI(λ_z/β)`. -/
@[blueprint "lem:gaussian-lsi-hidden"
  (statement := /-- \emph{(F1, Gross.)} Under (A8), $\nu_0=\calN(0,(\beta/\lambda_z)I)$
    satisfies $\mathrm{LSI}(\lambda_z/\beta)$. -/)]
theorem satisfiesLSI_gaussianHidden [FiniteDimensional ℝ Z] [BorelSpace Z] {lam_z β : ℝ}
    (hlam_z : 0 < lam_z) (hβ : 0 < β) :
    SatisfiesLSI (gaussianHidden Z lam_z β) (lam_z / β) := by
  -- TODO(lem:gaussian-lsi-hidden): Gaussian log-Sobolev inequality (Gross; Bakry–Émery
  -- criterion), not in Mathlib
  sorry

/-- **(F2), tensorization.** If `μ₁` (on `ℝ`) satisfies `LSI(α₁)` and `μ₂` (on `Z`) satisfies
`LSI(α₂)`, then `μ₁ ⊗ μ₂`, as a measure on the Euclidean space `Θ = ℝ × Z`, satisfies
`LSI(min α₁ α₂)`.  (Proved in `ToMathlib/LogSobolev/Tensorization`.) -/
@[blueprint "lem:lsi-tensorization"
  (statement := /-- \emph{(F2, tensorization.)} If $\mu_1$ satisfies $\mathrm{LSI}(\alpha_1)$ and
    $\mu_2$ satisfies $\mathrm{LSI}(\alpha_2)$, then $\mu_1\otimes\mu_2$ satisfies
    $\mathrm{LSI}(\min\{\alpha_1,\alpha_2\})$. -/)]
theorem satisfiesLSI_prod [OpensMeasurableSpace Z] {μ₁ : Measure ℝ} {μ₂ : Measure Z}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (h₁ : SatisfiesLSI μ₁ α₁) (h₂ : SatisfiesLSI μ₂ α₂) :
    SatisfiesLSI (toEuclidean (μ₁.prod μ₂)) (min α₁ α₂) :=
  LogSobolev.satisfiesLSI_prod hα₁ hα₂ h₁ h₂

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- **(F3), Holley–Stroock.** If `μ` satisfies `LSI(α)`, `α > 0`, and `m ≤ ψ ≤ M` is
measurable, then `ν = Z⁻¹ e^{−ψ} μ` (`gibbs μ 1 ψ`) satisfies `LSI(α e^{−(M − m)})`.  (Proved in
`ToMathlib/LogSobolev/HolleyStroock`.) -/
@[blueprint "lem:holley-stroock"
  (statement := /-- \emph{(F3, Holley--Stroock.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$,
    $\psi$ is bounded measurable and $\nu:=Z^{-1}e^{-\psi}\mu$, then $\nu$ satisfies
    $\mathrm{LSI}(\alpha e^{-\osc\psi})$, $\osc\psi:=\sup\psi-\inf\psi$. -/)]
theorem satisfiesLSI_gibbs_of_bounded [OpensMeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) (hμ : SatisfiesLSI μ α) {ψ : E → ℝ}
    (hψ : Measurable ψ) {m M : ℝ} (hm : ∀ x, m ≤ ψ x) (hM : ∀ x, ψ x ≤ M) :
    SatisfiesLSI (gibbs μ 1 ψ) (α * Real.exp (-(M - m))) :=
  LogSobolev.satisfiesLSI_gibbs_of_bounded hα hμ hψ hm hM

/-- **(F4), transport by a Lipschitz `C¹` map.** If `μ` satisfies `LSI(α)`, `α > 0`, and `T` is
a proper `C¹` map which is `L`-Lipschitz, then `T_# μ` satisfies `LSI(α/L²)`.  (The paper states
it for `C^∞` diffeomorphisms, or for Lipschitz maps; the `C¹` version proved in
`ToMathlib/LogSobolev/Transport` is the one used by the shear.  Properness is needed because
the test functions of `SatisfiesLSI` have compact support.) -/
@[blueprint "lem:lsi-transport"
  (statement := /-- \emph{(F4, transport.)} If $\mu$ satisfies $\mathrm{LSI}(\alpha)$ and
    $T$ is a proper $C^1$ map which is Lipschitz with constant $L_T$, then $T_\#\mu$ satisfies
    $\mathrm{LSI}(\alpha/L_T^2)$. -/)]
theorem SatisfiesLSI.map_lipschitz {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [CompleteSpace E'] [MeasurableSpace E'] [OpensMeasurableSpace E'] {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) (hμ : SatisfiesLSI μ α) {T : E → E'}
    (hT : Measurable T) (hTd : ContDiff ℝ 1 T) (hTp : IsProperMap T) {L : ℝ≥0}
    (hL : LipschitzWith L T) : SatisfiesLSI (μ.map T) (α / (L : ℝ) ^ 2) :=
  LogSobolev.SatisfiesLSI.map_lipschitz_contDiff hα hμ hT hTd hTp hL

end StandardFacts

/-! ### The shear transport -/

section Shear

omit [MeasurableSpace Z] in
/-- **The Lipschitz bound of the shear (sup metric).** If `|s(z) − s(z')| ≤ ℓ d(z, z')` then
`T_s` and `T_s⁻¹` are Lipschitz with constant `1 + ℓ/λ` for the product (sup) metric of
`ℝ × Z`. -/
@[blueprint "lem:lsi-shear-lipschitz"
  (statement := /-- If $|s(z)-s(z')|\le\ell\,d(z,z')$ for all $z,z'$, then $T_s$ and $T_s^{-1}$
    are Lipschitz with constant $1+\ell/\lambda$ for the metric
    $d((a,z),(a',z'))=\max\{|a-a'|,d(z,z')\}$ on $\Theta$. -/)]
theorem lipschitzWith_shear [PseudoMetricSpace Z] {lam : ℝ} (hlam : 0 < lam) {s : Z → ℝ}
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hs : ∀ z z', |s z - s z'| ≤ ℓ * dist z z') :
    LipschitzWith ⟨1 + ℓ / lam, by positivity⟩ (shear s lam) ∧
      LipschitzWith ⟨1 + ℓ / lam, by positivity⟩ (shear s lam).symm := by
  have hk : 0 ≤ ℓ / lam := by positivity
  have key : ∀ (θ θ' : ℝ × Z) (σ : ℝ), |σ| = 1 →
      max |θ.1 + σ * (s θ.2 / lam) - (θ'.1 + σ * (s θ'.2 / lam))| (dist θ.2 θ'.2) ≤
        (1 + ℓ / lam) * max |θ.1 - θ'.1| (dist θ.2 θ'.2) := by
    intro θ θ' σ hσ
    have h1 : |θ.1 + σ * (s θ.2 / lam) - (θ'.1 + σ * (s θ'.2 / lam))| ≤
        |θ.1 - θ'.1| + ℓ / lam * dist θ.2 θ'.2 := by
      have e : θ.1 + σ * (s θ.2 / lam) - (θ'.1 + σ * (s θ'.2 / lam)) =
          (θ.1 - θ'.1) + σ * ((s θ.2 - s θ'.2) / lam) := by ring
      rw [e]
      calc |(θ.1 - θ'.1) + σ * ((s θ.2 - s θ'.2) / lam)|
          ≤ |θ.1 - θ'.1| + |σ * ((s θ.2 - s θ'.2) / lam)| := abs_add_le _ _
        _ = |θ.1 - θ'.1| + |s θ.2 - s θ'.2| / lam := by
            rw [abs_mul, hσ, one_mul, abs_div, abs_of_pos hlam]
        _ ≤ |θ.1 - θ'.1| + ℓ * dist θ.2 θ'.2 / lam := by gcongr; exact hs _ _
        _ = |θ.1 - θ'.1| + ℓ / lam * dist θ.2 θ'.2 := by ring
    have hm1 : |θ.1 - θ'.1| ≤ max |θ.1 - θ'.1| (dist θ.2 θ'.2) := le_max_left _ _
    have hm2 : dist θ.2 θ'.2 ≤ max |θ.1 - θ'.1| (dist θ.2 θ'.2) := le_max_right _ _
    have hm0 : 0 ≤ max |θ.1 - θ'.1| (dist θ.2 θ'.2) := (abs_nonneg _).trans hm1
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  constructor
  · refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    change dist _ _ ≤ (1 + ℓ / lam) * dist θ θ'
    simp only [shear_apply, Prod.dist_eq, Real.dist_eq]
    have := key θ θ' 1 (by simp)
    simpa only [one_mul] using this
  · refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    change dist _ _ ≤ (1 + ℓ / lam) * dist θ θ'
    simp only [shear_symm_apply, Prod.dist_eq, Real.dist_eq]
    have := key θ θ' (-1) (by simp)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] in
/-- The image of a measure on `Θ` under `T`, seen on the Euclidean space:
`toEuclidean (μ.map T) = (toEuclidean μ).map (toEuclideanMap T)`. -/
theorem toEuclidean_map {T : ℝ × Z → ℝ × Z} (hT : Measurable T) (μ : Measure (ℝ × Z)) :
    toEuclidean (μ.map T) = (toEuclidean μ).map (toEuclideanMap T) := by
  unfold toEuclidean
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) hT,
    Measure.map_map (measurable_toEuclideanMap hT) (WithLp.measurable_toLp 2 _)]
  rfl

omit [MeasurableSpace Z] [InnerProductSpace ℝ Z] in
/-- **The Lipschitz bound of the inverse shear (Euclidean metric).** If
`|s(z) − s(z')| ≤ ℓ ‖z − z'‖`, then `T_s⁻¹` is Lipschitz with constant `1 + ℓ/λ` for the
Euclidean metric `|θ|² = a² + ‖z‖²` of `Θ` (the paper's
`‖DT_ρ⁻¹‖_op ≤ κ₀(ℓ/λ) ≤ 1 + ℓ/λ`). -/
@[blueprint "lem:lsi-shear-lipschitz-euclidean"
  (statement := /-- If $|s(z)-s(z')|\le\ell\,|z-z'|$ for all $z,z'$, then $T_s^{-1}$ is Lipschitz
    with constant $1+\ell/\lambda$ for the Euclidean metric of $\Theta$
    (Lemma~\ref{lem:lsi}(ii):
    $\|DT_s^{-1}\|_{\mathrm{op}}\le\kappa_0(\ell/\lambda)\le1+\ell/\lambda$). -/)]
theorem lipschitzWith_toEuclideanMap_shear_symm {lam : ℝ} (hlam : 0 < lam) {s : Z → ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hs : ∀ z z', |s z - s z'| ≤ ℓ * dist z z') :
    LipschitzWith ⟨1 + ℓ / lam, by positivity⟩ (toEuclideanMap (shear s lam).symm) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist _ _ ≤ (1 + ℓ / lam) * dist x y
  simp only [dist_eq_norm]
  set k := ℓ / lam with hk_def
  have hk : 0 ≤ k := by positivity
  /-- Step 1: it suffices to compare the squared norms. -/
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  /-- Step 2: the components of `T⁻¹x − T⁻¹y` are `(a − a') − (s z − s z')/λ` and `z − z'`. -/
  have e1 : (toEuclideanMap (shear s lam).symm x - toEuclideanMap (shear s lam).symm y).fst =
      (x.fst - y.fst) - (s x.snd - s y.snd) / lam := by
    simp only [toEuclideanMap, WithLp.fst, WithLp.ofLp_sub, shear_symm_apply, Prod.fst_sub,
      WithLp.snd]
    ring
  have e2 : (toEuclideanMap (shear s lam).symm x - toEuclideanMap (shear s lam).symm y).snd =
      x.snd - y.snd := by
    simp only [toEuclideanMap, WithLp.snd, WithLp.ofLp_sub, shear_symm_apply, Prod.snd_sub]
  have e3 : (x - y).fst = x.fst - y.fst := rfl
  have e4 : (x - y).snd = x.snd - y.snd := rfl
  rw [e1, e2, e3, e4]
  /-- Step 3: with `u = |a − a'|`, `w = ‖z − z'‖`, the first component is bounded by
  `u + k w`, and `(u + k w)² + w² ≤ (1 + k)² (u² + w²)`. -/
  have h1 : ‖(x.fst - y.fst) - (s x.snd - s y.snd) / lam‖ ≤
      ‖x.fst - y.fst‖ + k * ‖x.snd - y.snd‖ := by
    calc ‖(x.fst - y.fst) - (s x.snd - s y.snd) / lam‖
        ≤ ‖x.fst - y.fst‖ + ‖(s x.snd - s y.snd) / lam‖ := norm_sub_le _ _
      _ = ‖x.fst - y.fst‖ + |s x.snd - s y.snd| / lam := by
          rw [Real.norm_eq_abs ((s x.snd - s y.snd) / lam), abs_div, abs_of_pos hlam]
      _ ≤ ‖x.fst - y.fst‖ + ℓ * dist x.snd y.snd / lam := by gcongr; exact hs _ _
      _ = ‖x.fst - y.fst‖ + k * ‖x.snd - y.snd‖ := by rw [dist_eq_norm, hk_def]; ring
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  set u := ‖x.fst - y.fst‖ with hu
  set w := ‖x.snd - y.snd‖ with hw
  have hu0 : 0 ≤ u := norm_nonneg _
  have hw0 : 0 ≤ w := norm_nonneg _
  nlinarith [mul_nonneg hk (sq_nonneg (u - w)), mul_nonneg hk (sq_nonneg u),
    mul_nonneg hk (sq_nonneg w), sq_nonneg (k * u)]

end Shear

/-! ### Decomposition and transport of the proximal Gibbs measure -/

section ProximalGibbs

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  {lam β : ℝ} (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]

/-- **`lem:lsi` (i), decomposition.** `μ̂_ρ.map swap = ν̂_ρ ⊗ 𝒩(−s_ρ(z)/λ, β/λ)`, i.e.
`μ̂_ρ(da dz) = ν̂_ρ(dz) 𝒩(−s_ρ(z)/λ, β/λ)(da)`, with `ν̂_ρ` the hidden marginal of `μ̂_ρ`. -/
@[blueprint "lem:lsi-decomposition"
  (statement := /-- For $\rho\in\calD$ (indeed for any $\rho$ with $\int|a|\dd\rho<\infty$),
    $\hat\mu_\rho(\dd a\dd z)=\hat\nu_\rho(\dd z)\,\calN(-s_\rho(z)/\lambda,\beta/\lambda)(\dd a)$,
    where $\hat\nu_\rho$ is the hidden marginal of $\hat\mu_\rho$. -/)]
theorem map_swap_proximalGibbs (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) :
    (proximalGibbs Φ P f lam β ν₀ ρ).map Prod.swap =
      hiddenMarginal (proximalGibbs Φ P f lam β ν₀ ρ) ⊗ₘ
        ampKernel lam β (analysis Φ P (residualLp Φ P f ρ)) :=
  map_swap_gibbs_linear ν₀ hlam hβ (measurable_analysis_residualLp Φ P f ρ) _ rfl

/-- **`lem:lsi` (i), the hidden marginal.** `ν̂_ρ ∝ e^{s_ρ²/(2λβ)} ν₀`, as the Gibbs measure
`gibbs ν₀ 1 (−s_ρ²/(2λβ))`. -/
@[blueprint "lem:lsi-hidden-marginal"
  (statement := /-- The hidden marginal of $\hat\mu_\rho$ is
    $\hat\nu_\rho(\dd z)
    =\hat Z_\rho^{-1}\exp\bigl(\frac{s_\rho(z)^2}{2\lambda\beta}\bigr)\nu_0(\dd z)$, with
    $\hat Z_\rho=\int e^{s_\rho^2/(2\lambda\beta)}\dd\nu_0
    \in[1,e^{c_\rho^2/(2\lambda\beta)}]$. -/)]
theorem hiddenMarginal_proximalGibbs (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) :
    hiddenMarginal (proximalGibbs Φ P f lam β ν₀ ρ) =
      gibbs ν₀ 1 fun z => -(analysis Φ P (residualLp Φ P f ρ) z ^ 2) / (2 * lam * β) :=
  hiddenMarginal_gibbs_linear ν₀ hlam hβ (measurable_analysis_residualLp Φ P f ρ) _ rfl

/-- **`lem:lsi` (ii), transport.** The shear `T_ρ(a, z) = (a + s_ρ(z)/λ, z)` pushes `μ̂_ρ`
forward to the product `𝒩(0, β/λ) ⊗ ν̂_ρ`. -/
@[blueprint "lem:lsi-shear-transport"
  (statement := /-- For $T_\rho(a,z):=(a+s_\rho(z)/\lambda,\ z)$,
    $(T_\rho)_\#\hat\mu_\rho=\calN(0,\beta/\lambda)\otimes\hat\nu_\rho$. -/)
  (proof := /-- By Lemma~\ref{lem:lsi-decomposition}, under $\hat\mu_\rho$ one has
    $z\sim\hat\nu_\rho$ and $a\mid z\sim\calN(-s_\rho(z)/\lambda,\beta/\lambda)$, so
    $a+s_\rho(z)/\lambda\mid z\sim\calN(0,\beta/\lambda)$ does not depend on $z$. -/)]
theorem map_shear_proximalGibbs (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) :
    (proximalGibbs Φ P f lam β ν₀ ρ).map (shear (analysis Φ P (residualLp Φ P f ρ)) lam) =
      (gaussianReal 0 (β / lam).toNNReal).prod
        (hiddenMarginal (proximalGibbs Φ P f lam β ν₀ ρ)) := by
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  have hs : Measurable s := measurable_analysis_residualLp Φ P f ρ
  set μhat := proximalGibbs Φ P f lam β ν₀ ρ with hμhat
  haveI := isMarkovKernel_ampKernel (lam := lam) (β := β) hs
  have hT : Measurable (shear s lam) := measurable_shear hs lam
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  /-- Step 1: integrate `g ∘ T` against the disintegration `ν̂_ρ ⊗ κ_{s_ρ}` of `μ̂_ρ`. -/
  have hgT : Measurable fun p : Z × ℝ => g (shear s lam p.swap) :=
    hg.comp (hT.comp measurable_swap)
  have h1 : ∫⁻ θ, g (shear s lam θ) ∂μhat =
      ∫⁻ p, g (shear s lam p.swap) ∂(μhat.map Prod.swap) := by
    rw [lintegral_map hgT measurable_swap]
    rfl
  rw [lintegral_map hg hT, h1, map_swap_proximalGibbs Φ P f ν₀ hlam hβ ρ,
    Measure.lintegral_compProd hgT, lintegral_prod_symm _ hg.aemeasurable]
  /-- Step 2: for fixed `z`, `a ↦ a + s(z)/λ` maps `𝒩(−s(z)/λ, β/λ)` to `𝒩(0, β/λ)`. -/
  congr 1
  funext z
  rw [ampKernel_apply hs]
  have h2 : ∫⁻ a, g (a, z) ∂((gaussianReal (-s z / lam) (β / lam).toNNReal).map
        fun a => a + s z / lam) =
      ∫⁻ a, g (a + s z / lam, z) ∂gaussianReal (-s z / lam) (β / lam).toNNReal :=
    lintegral_map (f := fun a => g (a, z)) (g := fun a => a + s z / lam)
      (hg.comp (measurable_id.prodMk measurable_const)) (by fun_prop)
  have h3 : -s z / lam + s z / lam = 0 := by ring
  change ∫⁻ b, g (b + s z / lam, z) ∂gaussianReal (-s z / lam) (β / lam).toNNReal = _
  rw [← h2, gaussianReal_map_add_const, h3]

end ProximalGibbs

/-! ### Differentiability of the analysis map -/

section Analysis

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- For a feature which is `C¹` in the hidden parameter, the derivative
`x ↦ ∇_z φ_z(x)` (at a fixed `z`) is measurable: it is the limit of the difference quotients
along a basis of `Z`, which are measurable in `x`. -/
@[blueprint "lem:analysis-fderiv-measurable"
  (statement := /-- If $z\mapsto\varphi_z(x)$ is $C^1$ for every $x$ and $Z$ is finite
    dimensional, then $x\mapsto D_z\varphi_z(x)$ is measurable for every $z$ (a limit of
    difference quotients along a basis). -/)]
theorem Feature.measurable_fderiv (Φ : Feature X Z) (hsm : ∀ x, ContDiff ℝ 1 fun z => Φ z x)
    (z : Z) : Measurable fun x => fderiv ℝ (fun z => Φ z x) z := by
  set b := Module.finBasis ℝ Z with hb
  let e : Fin (Module.finrank ℝ Z) → Z →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  /-- Step 1: the difference quotients along the basis are measurable in `x`. -/
  let A : ℕ → X → Z →L[ℝ] ℝ := fun n x =>
    ∑ i, ((n : ℝ) * (Φ (z + (n : ℝ)⁻¹ • b i) x - Φ z x)) • e i
  have hA : ∀ n, Measurable (A n) := fun n =>
    Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul ((Φ.measurable_curry _).sub (Φ.measurable_curry z))).smul_const _
  refine measurable_of_tendsto_metrizable hA ?_
  rw [tendsto_pi_nhds]
  intro x
  have hf : HasFDerivAt (fun z => Φ z x) (fderiv ℝ (fun z => Φ z x) z) z :=
    (((hsm x).differentiable one_ne_zero) z).hasFDerivAt
  /-- Step 2: a linear form is the sum of its values on the basis times the coordinates. -/
  have hrepr : fderiv ℝ (fun z => Φ z x) z =
      ∑ i, (fderiv ℝ (fun z => Φ z x) z (b i)) • e i := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, e,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  /-- Step 3: the difference quotients converge to the derivative. -/
  rw [hrepr]
  refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ _
  have := hf.lim (b i) (c := fun n : ℕ => (n : ℝ)) (l := atTop)
    (by simpa using tendsto_natCast_atTop_atTop)
  simpa [smul_eq_mul] using this

/-- **Differentiation under the integral sign for the analysis map.** For a smooth feature with
bounded derivatives (`Feature.SmoothBounded`) and an integrable `r`, the analysis map
`S* r (z) = ∫ φ_z(x) r(x) dP(x)` is `C¹`, with derivative `∫ r(x) ∇_z φ_z(x) dP(x)`. -/
@[blueprint "lem:analysis-contdiff"
  (statement := /-- If the feature map is smooth with bounded derivatives
    (Definition~\ref{def:feature-smooth-bounded}), $Z$ is finite dimensional and
    $r\in L^1(P_X)$, then $S^*r\colon z\mapsto\int\varphi_z(x)r(x)P_X(\dd x)$ is $C^1$ with
    $D(S^*r)(z)=\int r(x)D_z\varphi_z(x)P_X(\dd x)$. -/)
  (proof := /-- Differentiation under the integral sign: $|r(x)D_z\varphi_z(x)|\le L|r(x)|$ with
    $L=\sup\|\nabla_z\varphi\|$ is an integrable bound, $x\mapsto D_z\varphi_z(x)$ is measurable
    (Lemma~\ref{lem:analysis-fderiv-measurable}), and the derivative is continuous by dominated
    convergence. -/)]
theorem Feature.SmoothBounded.contDiff_analysis {Φ : Feature X Z} (hΦ : Φ.SmoothBounded)
    (P : Measure X) {r : X → ℝ} (hr : Integrable r P) : ContDiff ℝ 1 (analysis Φ P r) := by
  obtain ⟨hsm, hbd⟩ := hΦ
  have hsm1 : ∀ x, ContDiff ℝ 1 fun z => Φ z x := fun x =>
    (hsm x).of_le (by exact_mod_cast le_top)
  obtain ⟨L, hL⟩ := hbd 1
  have hD : ∀ x z, ‖fderiv ℝ (fun z => Φ z x) z‖ ≤ L := fun x z => by
    have := hL x z
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have hmeas : ∀ z, AEStronglyMeasurable (fun x => r x • fderiv ℝ (fun z => Φ z x) z) P :=
    fun z => hr.aestronglyMeasurable.smul (Φ.measurable_fderiv hsm1 z).aestronglyMeasurable
  have hbound : ∀ z x, ‖r x • fderiv ℝ (fun z => Φ z x) z‖ ≤ L * |r x| := fun z x => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD x z) (abs_nonneg _)
  have hbint : Integrable (fun x => L * |r x|) P := hr.abs.const_mul L
  /-- Step 1: the derivative at every point, by dominated differentiation. -/
  have hderiv : ∀ z₀, HasFDerivAt (analysis Φ P r)
      (∫ x, r x • fderiv ℝ (fun z => Φ z x) z₀ ∂P) z₀ := by
    intro z₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z x => Φ z x * r x)
      (F' := fun z x => r x • fderiv ℝ (fun z => Φ z x) z) (bound := fun x => L * |r x|)
      (s := Set.univ) univ_mem (Eventually.of_forall fun z => ?_) ?_ (hmeas z₀)
      (ae_of_all _ fun x z _ => hbound z x) hbint (ae_of_all _ fun x z _ => ?_)
    · exact (Φ.measurable_curry z).aestronglyMeasurable.mul hr.aestronglyMeasurable
    · exact hr.bdd_mul (Φ.measurable_curry z₀).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Φ.abs_le_one z₀ x)
    · exact (((hsm1 x).differentiable one_ne_zero) z).hasFDerivAt.mul_const (r x)
  /-- Step 2: the derivative is continuous, by dominated convergence. -/
  refine contDiff_one_iff_fderiv.mpr ⟨fun z => (hderiv z).differentiableAt, ?_⟩
  have : fderiv ℝ (analysis Φ P r) = fun z₀ => ∫ x, r x • fderiv ℝ (fun z => Φ z x) z₀ ∂P :=
    funext fun z₀ => (hderiv z₀).fderiv
  rw [this]
  exact continuous_of_dominated hmeas (fun z => ae_of_all _ fun x => hbound z x) hbint
    (ae_of_all _ fun x => ((hsm1 x).continuous_fderiv one_ne_zero).const_smul (r x))

/-- The analysis map of an `L²(P)` function is `C¹` for a smooth feature with bounded
derivatives (`P` finite): the hypothesis of `lem:lsi` (iv). -/
theorem Feature.SmoothBounded.contDiff_analysis_Lp {Φ : Feature X Z} (hΦ : Φ.SmoothBounded)
    (P : Measure X) [IsFiniteMeasure P] (r : Lp ℝ 2 P) : ContDiff ℝ 1 (analysis Φ P r) :=
  hΦ.contDiff_analysis P ((Lp.memLp r).integrable one_le_two)

end Analysis

/-! ### Log-Sobolev inequalities of the proximal Gibbs measures under (A8) -/

section LSI

variable (Φ : Feature X Z) (P : Measure X) [IsProbabilityMeasure P] (f : Lp ℝ 2 P)
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [FiniteDimensional ℝ Z]
  [BorelSpace Z] {lam lam_z β : ℝ}

/-- **`lem:lsi` (iii), LSI of the hidden marginal.** Under (A8), `ν̂_ρ` satisfies
`LSI((λ_z/β) e^{−c_ρ²/(2λβ)})`, `c_ρ = ‖r_ρ‖`. -/
@[blueprint "lem:lsi-hidden"
  (statement := /-- Under (A8), $\hat\nu_\rho$ satisfies $\mathrm{LSI}(\hat\alpha_\rho)$ with
    $\hat\alpha_\rho\ge\frac{\lambda_z}\beta\exp\bigl(-\frac{\osc(s_\rho^2)}{2\lambda\beta}\bigr)
    \ge\frac{\lambda_z}\beta\exp\bigl(-\frac{c_\rho^2}{2\lambda\beta}\bigr)$. -/)
  (proof := /-- $\nu_0=\calN(0,(\beta/\lambda_z)I)$ satisfies $\mathrm{LSI}(\lambda_z/\beta)$ by
    (F1), and $\hat\nu_\rho=Z^{-1}e^{-\psi}\nu_0$ with $\psi=-s_\rho^2/(2\lambda\beta)$,
    $-c_\rho^2/(2\lambda\beta)\le\psi\le0$; apply (F3). -/)]
theorem satisfiesLSI_hiddenMarginal_proximalGibbs (hlam : 0 < lam) (hlam_z : 0 < lam_z)
    (hβ : 0 < β) (ρ : Measure (ℝ × Z)) :
    SatisfiesLSI (hiddenMarginal (proximalGibbs Φ P f lam β (gaussianHidden Z lam_z β) ρ))
      (lam_z / β * Real.exp (-(‖residualLp Φ P f ρ‖ ^ 2 / (2 * lam * β)))) := by
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  set c := ‖residualLp Φ P f ρ‖ with hc_def
  have hs : Measurable s := measurable_analysis_residualLp Φ P f ρ
  have hC : ∀ z, |s z| ≤ c := abs_analysis_residualLp_le Φ P f ρ
  rw [hiddenMarginal_proximalGibbs Φ P f _ hlam hβ ρ]
  /-- Step 1: the perturbation `ψ = −s²/(2λβ)` takes values in `[−c²/(2λβ), 0]`. -/
  have hm : ∀ z, -(c ^ 2 / (2 * lam * β)) ≤ -(s z ^ 2) / (2 * lam * β) := fun z => by
    rw [neg_div]
    have : s z ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs (s z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
    exact neg_le_neg (div_le_div_of_nonneg_right this (by positivity))
  have hM : ∀ z, -(s z ^ 2) / (2 * lam * β) ≤ 0 := fun z => by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  /-- Step 2: Holley–Stroock from the Gaussian LSI. -/
  have h := satisfiesLSI_gibbs_of_bounded (by positivity) (satisfiesLSI_gaussianHidden hlam_z hβ)
    (ψ := fun z => -(s z ^ 2) / (2 * lam * β)) (by fun_prop) hm hM
  convert h using 3
  ring

/-- **`lem:lsi` (iv), LSI of the proximal Gibbs measure.** Under (A8) and for a feature that is
`L`-Lipschitz in the hidden parameter and whose analysis map `S* r` is `C¹` for every
`r ∈ L²(P)` (for a smooth feature with bounded derivatives:
`Feature.SmoothBounded.contDiff_analysis_Lp`), `μ̂_ρ` satisfies `LSI(α(c_ρ))` with
`α(c) = min{λ, λ_z e^{−c²/(2λβ)}} / (β (1 + L c/λ)²)` (`lsiRate`); the constant does not depend
on the dimension of `Z`. -/
@[blueprint "lem:lsi-proximal"
  (statement := /-- Under (A1), (A3), (A5), (A8), and assuming that $S^*r$ is $C^1$ for every
    $r\in L^2(P_X)$ (Lemma~\ref{lem:analysis-contdiff}), $\hat\mu_\rho$ satisfies
    $\mathrm{LSI}(\alpha_\rho)$ with
    \[
      \alpha_\rho\ \ge\ \frac{\min\{\lambda,\ \lambda_z e^{-c_\rho^2/(2\lambda\beta)}\}}
      {\beta\,(1+\ell_\rho/\lambda)^2}
      \ \ge\ \frac{\min\{\lambda,\ \lambda_z e^{-c_\rho^2/(2\lambda\beta)}\}}
      {\beta\,(1+\sqrt{R_X^2+1}\,c_\rho/\lambda)^2},
    \]
    where $\ell_\rho=\sup|\nabla s_\rho|\le\sqrt{R_X^2+1}\,c_\rho$. The right-hand side does
    not depend on the dimension $m$. -/)
  (proof := /-- $\calN(0,\beta/\lambda)$ satisfies $\mathrm{LSI}(\lambda/\beta)$ (F1), so by (F2)
    and Lemma~\ref{lem:lsi-hidden} the product $\pi_\rho=\calN(0,\beta/\lambda)\otimes\hat\nu_\rho$
    satisfies $\mathrm{LSI}(\min\{\lambda/\beta,\hat\alpha_\rho\})$. By
    Lemma~\ref{lem:lsi-shear-transport}, $\hat\mu_\rho=(T_\rho^{-1})_\#\pi_\rho$, and $T_\rho^{-1}$
    is Lipschitz with constant $1+\ell_\rho/\lambda$
    (Lemma~\ref{lem:lsi-shear-lipschitz-euclidean}, with $\ell_\rho\le\sqrt{R_X^2+1}\,c_\rho$ by
    Lemma~\ref{lem:operators-analysis-lipschitz}); it is $C^1$ since $s_\rho$ is, and proper
    since it is a homeomorphism (its inverse is $T_\rho$); conclude by (F4). -/)]
theorem satisfiesLSIParam_proximalGibbs (hlam : 0 < lam) (hlam_z : 0 < lam_z) (hβ : 0 < β)
    {L : ℝ} (hL : 0 ≤ L) (hΦL : ∀ x z z', |Φ z x - Φ z' x| ≤ L * dist z z')
    (hΦd : ∀ r : Lp ℝ 2 P, ContDiff ℝ 1 (analysis Φ P r)) (ρ : Measure (ℝ × Z)) :
    SatisfiesLSIParam (proximalGibbs Φ P f lam β (gaussianHidden Z lam_z β) ρ)
      (lsiRate L lam lam_z β ‖residualLp Φ P f ρ‖) := by
  set ν₀ := gaussianHidden Z lam_z β with hν₀
  set s := analysis Φ P (residualLp Φ P f ρ) with hs_def
  set c := ‖residualLp Φ P f ρ‖ with hc_def
  have hs : Measurable s := measurable_analysis_residualLp Φ P f ρ
  set μhat := proximalGibbs Φ P f lam β ν₀ ρ with hμhat
  haveI : IsProbabilityMeasure μhat := isProbabilityMeasure_proximalGibbs Φ P f ν₀ hβ ρ
  set prodMeas := (gaussianReal 0 (β / lam).toNNReal).prod (hiddenMarginal μhat) with hprod
  /-- Step 1: the product `π = 𝒩(0, β/λ) ⊗ ν̂_ρ` satisfies `LSI(min {λ/β, α̂_ρ})`. -/
  have hv : (0 : ℝ≥0) < (β / lam).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  have hG : SatisfiesLSI (gaussianReal 0 (β / lam).toNNReal) (lam / β) := by
    have h := satisfiesLSI_gaussianReal 0 hv
    rwa [Real.coe_toNNReal _ (by positivity), one_div_div] at h
  have hν := satisfiesLSI_hiddenMarginal_proximalGibbs Φ P f hlam hlam_z hβ ρ
  have hπL : SatisfiesLSI (toEuclidean prodMeas)
      (min (lam / β) (lam_z / β * Real.exp (-(c ^ 2 / (2 * lam * β))))) :=
    satisfiesLSI_prod (by positivity) (by positivity) hG hν
  /-- Step 2: `μ̂_ρ = (T_ρ⁻¹)_# π`. -/
  have hmap : μhat = prodMeas.map (shear s lam).symm := by
    rw [hprod, ← map_shear_proximalGibbs Φ P f ν₀ hlam hβ ρ,
      Measure.map_map (measurable_shear_symm hs lam) (measurable_shear hs lam)]
    simp only [Equiv.symm_comp_self, Measure.map_id]
    exact hμhat
  /-- Step 3: `T_ρ⁻¹` is `(1 + L c_ρ/λ)`-Lipschitz for the Euclidean metric, since
  `|s_ρ(z) − s_ρ(z')| ≤ L c_ρ ‖z − z'‖`. -/
  have hsL : ∀ z z', |s z - s z'| ≤ L * c * dist z z' := fun z z' =>
    abs_analysis_sub_le Φ P L hΦL (residualLp Φ P f ρ) z z'
  have hlip := lipschitzWith_toEuclideanMap_shear_symm hlam (by positivity) hsL
  /-- Step 4: `T_ρ⁻¹` and `T_ρ` are `C¹` (since `s_ρ` is), hence `T_ρ⁻¹` is proper. -/
  have hsd : ContDiff ℝ 1 s := hΦd (residualLp Φ P f ρ)
  have hTd : ContDiff ℝ 1 (toEuclideanMap (shear s lam).symm) := by
    change ContDiff ℝ 1 fun x : WithLp 2 (ℝ × Z) =>
      WithLp.toLp 2 ((WithLp.ofLp x).1 - s (WithLp.ofLp x).2 / lam, (WithLp.ofLp x).2)
    exact WithLp.contDiff_toLp.comp
      (((contDiff_fst.sub ((hsd.comp contDiff_snd).div_const lam)).prodMk contDiff_snd).comp
        WithLp.contDiff_ofLp)
  have hSd : ContDiff ℝ 1 (toEuclideanMap (shear s lam)) := by
    change ContDiff ℝ 1 fun x : WithLp 2 (ℝ × Z) =>
      WithLp.toLp 2 ((WithLp.ofLp x).1 + s (WithLp.ofLp x).2 / lam, (WithLp.ofLp x).2)
    exact WithLp.contDiff_toLp.comp
      (((contDiff_fst.add ((hsd.comp contDiff_snd).div_const lam)).prodMk contDiff_snd).comp
        WithLp.contDiff_ofLp)
  have hTp : IsProperMap (toEuclideanMap (shear s lam).symm) :=
    LogSobolev.isProperMap_of_inverse (S := toEuclideanMap (shear s lam)) hTd.continuous
      hSd.continuous (fun x => by simp [toEuclideanMap]; rfl)
      (fun y => by simp [toEuclideanMap]; rfl)
  /-- Step 5: transport (F4). -/
  have hαpos : 0 < min (lam / β) (lam_z / β * Real.exp (-(c ^ 2 / (2 * lam * β)))) :=
    lt_min (by positivity) (by positivity)
  have h := hπL.map_lipschitz hαpos (measurable_toEuclideanMap (measurable_shear_symm hs lam))
    hTd hTp hlip
  unfold SatisfiesLSIParam
  rw [hmap, toEuclidean_map (measurable_shear_symm hs lam)]
  convert h using 1
  change lsiRate L lam lam_z β c =
    min (lam / β) (lam_z / β * Real.exp (-(c ^ 2 / (2 * lam * β)))) / (1 + L * c / lam) ^ 2
  unfold lsiRate
  rw [div_mul_eq_mul_div, min_div_div_right hβ.le, div_div]

/-! ### Uniform LSI on sublevel sets -/

/-- **`cor:uniform-lsi` (a), the bound on the residual.** For `ρ ∈ 𝒟`,
`c_ρ² = 2 L(ρ) ≤ 2 ℱ(ρ)` (the paper's `2(ℱ(ρ) + β log Z_U)`, the constant being dropped). -/
@[blueprint "cor:uniform-lsi-residual"
  (statement := /-- For $\rho\in\calD$, $c_\rho^2=2L(\rho)\le2\bigl(\calF(\rho)+\beta\log Z_U\bigr)$
    (here $c_\rho^2\le2\calF(\rho)$, the constant of the free energy being dropped). -/)]
theorem norm_residualLp_sq_le_two_mul_freeEnergy (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
    (hlam : 0 < lam) (hβ : 0 < β) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hρ : klDiv ρ (gibbsRef lam β ν₀) ≠ ⊤) :
    ‖residualLp Φ P f ρ‖ ^ 2 = 2 * populationRisk Φ P f ρ ∧
      ‖residualLp Φ P f ρ‖ ^ 2 ≤ 2 * freeEnergy Φ P f lam β ν₀ ρ := by
  have hL := populationRisk_eq Φ P f ρ (integrable_fst_of_klDiv_ne_top hlam hβ ν₀ ρ hρ).1
  have hK : 0 ≤ β * (klDiv ρ (gibbsRef lam β ν₀)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  unfold freeEnergy
  constructor <;> linarith

/-- The LSI constant `α(c)` is nonincreasing in `c ≥ 0`. -/
@[blueprint "lem:lsi-rate-antitone"
  (statement := /-- The map $c\mapsto\alpha(c)$ of Definition~\ref{def:lsi-rate} is
    nonincreasing on $[0,\infty)$. -/)]
theorem lsiRate_antitone {L : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hlam_z : 0 < lam_z)
    (hβ : 0 < β) {c c' : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c') :
    lsiRate L lam lam_z β c' ≤ lsiRate L lam lam_z β c := by
  unfold lsiRate
  have hc' : 0 ≤ c' := hc.trans hcc'
  have hnum : min lam (lam_z * Real.exp (-(c' ^ 2 / (2 * lam * β)))) ≤
      min lam (lam_z * Real.exp (-(c ^ 2 / (2 * lam * β)))) := by
    refine min_le_min_left _ ?_
    gcongr
  have hden : β * (1 + L * c / lam) ^ 2 ≤ β * (1 + L * c' / lam) ^ 2 := by gcongr
  have hpos : 0 < β * (1 + L * c / lam) ^ 2 := by positivity
  have hnum0 : 0 ≤ min lam (lam_z * Real.exp (-(c' ^ 2 / (2 * lam * β)))) :=
    le_min hlam.le (by positivity)
  calc min lam (lam_z * Real.exp (-(c' ^ 2 / (2 * lam * β)))) / (β * (1 + L * c' / lam) ^ 2)
      ≤ min lam (lam_z * Real.exp (-(c' ^ 2 / (2 * lam * β)))) / (β * (1 + L * c / lam) ^ 2) :=
        div_le_div_of_nonneg_left hnum0 hpos hden
    _ ≤ min lam (lam_z * Real.exp (-(c ^ 2 / (2 * lam * β)))) / (β * (1 + L * c / lam) ^ 2) :=
        div_le_div_of_nonneg_right hnum hpos.le

/-- `α(c) > 0` for `c ≥ 0`. -/
theorem lsiRate_pos {L : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hlam_z : 0 < lam_z) (hβ : 0 < β)
    {c : ℝ} (hc : 0 ≤ c) : 0 < lsiRate L lam lam_z β c := by
  unfold lsiRate
  exact div_pos (lt_min hlam (by positivity)) (by positivity)

/-- `α_*(E) > 0`. -/
theorem alphaStar_pos {L : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hlam_z : 0 < lam_z) (hβ : 0 < β)
    (E : ℝ) : 0 < alphaStar L lam lam_z β E :=
  lsiRate_pos hL hlam hlam_z hβ (Real.sqrt_nonneg _)

/-- **`cor:uniform-lsi` (a), the uniform LSI on sublevel sets.** Under (A8) and for a feature
`L`-Lipschitz in the hidden parameter with `C¹` analysis maps, every `ρ ∈ 𝒟` with `ℱ(ρ) ≤ E`
has a proximal Gibbs measure satisfying `LSI(α_*(E))`. -/
@[blueprint "cor:uniform-lsi-sublevel"
  (statement := /-- For $E\in\R$, on the sublevel set $\calD_E:=\{\rho\in\calD:\calF(\rho)\le E\}$
    and with $c_E:=\sqrt{2(E+\beta\log Z_U)}$,
    \[
      \inf_{\rho\in\calD_E}\alpha_\rho\ \ge\ \alpha_*(E)
      =\frac{\min\{\lambda,\ \lambda_z\,e^{-c_E^2/(2\lambda\beta)}\}}
      {\beta\,(1+\sqrt{R_X^2+1}\,c_E/\lambda)^2}>0,
    \]
    i.e.\ $\hat\mu_\rho$ satisfies $\mathrm{LSI}(\alpha_*(E))$ for every $\rho\in\calD_E$. -/)
  (proof := /-- $c_\rho\le c_E$ on $\calD_E$ by Corollary~\ref{cor:uniform-lsi-residual}, and
    the constant of Lemma~\ref{lem:lsi-proximal} is nonincreasing in $c_\rho$
    (Lemma~\ref{lem:lsi-rate-antitone}); conclude by Lemma~\ref{lem:lsi-mono}. -/)]
theorem satisfiesLSIParam_proximalGibbs_of_le (hlam : 0 < lam) (hlam_z : 0 < lam_z)
    (hβ : 0 < β) {L : ℝ} (hL : 0 ≤ L) (hΦL : ∀ x z z', |Φ z x - Φ z' x| ≤ L * dist z z')
    (hΦd : ∀ r : Lp ℝ 2 P, ContDiff ℝ 1 (analysis Φ P r))
    (E : ℝ) (ρ : Measure (ℝ × Z)) [IsProbabilityMeasure ρ]
    (hρ : klDiv ρ (gibbsRef lam β (gaussianHidden Z lam_z β)) ≠ ⊤)
    (hE : freeEnergy Φ P f lam β (gaussianHidden Z lam_z β) ρ ≤ E) :
    SatisfiesLSIParam (proximalGibbs Φ P f lam β (gaussianHidden Z lam_z β) ρ)
      (alphaStar L lam lam_z β E) := by
  have h := satisfiesLSIParam_proximalGibbs Φ P f hlam hlam_z hβ hL hΦL hΦd ρ
  /-- Step 1: `c_ρ ≤ c_E = √(2E)`. -/
  have hc : ‖residualLp Φ P f ρ‖ ≤ Real.sqrt (2 * E) := by
    have h1 := (norm_residualLp_sq_le_two_mul_freeEnergy Φ P f _ hlam hβ ρ hρ).2
    have h2 : ‖residualLp Φ P f ρ‖ ^ 2 ≤ 2 * E := by linarith
    exact (Real.le_sqrt (norm_nonneg _) (by nlinarith [sq_nonneg ‖residualLp Φ P f ρ‖])).mpr h2
  /-- Step 2: monotonicity of the constant and of the LSI. -/
  exact h.mono (alphaStar_pos hL hlam hlam_z hβ E)
    (lsiRate_antitone hL hlam hlam_z hβ (norm_nonneg _) hc)

omit [IsProbabilityMeasure P] in
/-- **`cor:uniform-lsi` (b), the Gaussian initialization.** The realization of `μ_U` vanishes
and `ℱ(μ_U) = ‖f‖²/2` (the paper's `‖f‖²/2 − β log Z_U`). -/
@[blueprint "cor:uniform-lsi-init"
  (statement := /-- For $\rho_0=\mu_U=\calN(0,\beta/\lambda)\otimes\nu_0$, $F_{\mu_U}=0$,
    $L(\mu_U)=\|f\|^2/2$ and $\calF(\mu_U)=\|f\|^2/2-\beta\log Z_U$ (here $\|f\|^2/2$). -/)]
theorem freeEnergy_gibbsRef (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (lam β : ℝ) :
    realization Φ (gibbsRef lam β ν₀) = 0 ∧
      populationRisk Φ P f (gibbsRef lam β ν₀) = 1 / 2 * ‖f‖ ^ 2 ∧
      freeEnergy Φ P f lam β ν₀ (gibbsRef lam β ν₀) = 1 / 2 * ‖f‖ ^ 2 := by
  /-- Step 1: `F_{μ_U}(x) = (∫ a d𝒩(0, β/λ)) (∫ φ_z(x) dν₀) = 0`. -/
  have hF : realization Φ (gibbsRef lam β ν₀) = 0 := by
    funext x
    unfold realization gibbsRef
    rw [integral_prod_mul (fun a : ℝ => a) (fun z => Φ z x), integral_id_gaussianReal]
    simp
  refine ⟨hF, ?_, ?_⟩
  · /-- Step 2: `L(μ_U) = ½ ∫ f² dP = ½ ‖f‖²`. -/
    unfold populationRisk
    rw [hF, norm_sq_eq_integral_sq]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp
  · /-- Step 3: `KL(μ_U‖μ_U) = 0`. -/
    unfold freeEnergy populationRisk
    rw [hF, norm_sq_eq_integral_sq, klDiv_self]
    simp

omit [IsProbabilityMeasure P] in
/-- **`cor:uniform-lsi` (b), the constant `α_*`.** For `ρ₀ = μ_U`, `c_{ℱ(μ_U)} = ‖f‖` and
`α_* = α_*(ℱ(μ_U)) = min{λ, λ_z e^{−‖f‖²/(2λβ)}} / (β (1 + L ‖f‖/λ)²)`. -/
@[blueprint "cor:uniform-lsi-alpha-star"
  (statement := /-- For $\rho_0=\mu_U$, $c_{\calF(\mu_U)}=\|f\|$ and
    \[
      \alpha_*:=\alpha_*(\calF(\mu_U))
      =\frac{\min\{\lambda,\ \lambda_z\,e^{-\|f\|^2/(2\lambda\beta)}\}}
      {\beta\,(1+\sqrt{R_X^2+1}\,\|f\|/\lambda)^2}.
    \] -/)]
theorem alphaStar_freeEnergy_gibbsRef (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
    (L lam lam_z β : ℝ) :
    alphaStar L lam lam_z β (freeEnergy Φ P f lam β ν₀ (gibbsRef lam β ν₀)) =
      min lam (lam_z * Real.exp (-(‖f‖ ^ 2 / (2 * lam * β)))) /
        (β * (1 + L * ‖f‖ / lam) ^ 2) := by
  rw [(freeEnergy_gibbsRef Φ P f ν₀ lam β).2.2]
  unfold alphaStar lsiRate
  have h : Real.sqrt (2 * (1 / 2 * ‖f‖ ^ 2)) = ‖f‖ := by
    rw [show 2 * (1 / 2 * ‖f‖ ^ 2) = ‖f‖ ^ 2 by ring]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [h]

/-- **`cor:uniform-lsi` (b), the minimizer.** Under (A8), the minimizer `ρ* = μ̂_{ρ*}` satisfies
`LSI(α_*(E))` for every `E ≥ ℱ(μ_U)`, in particular for `α_* = α_*(ℱ(μ_U))`. -/
@[blueprint "cor:uniform-lsi-minimizer"
  (statement := /-- Since $\rho^*\in\calD_{\calF(\mu_U)}$, $\rho^*=\hat\mu_{\rho^*}$ satisfies
    $\mathrm{LSI}(\alpha_*)$. -/)]
theorem satisfiesLSIParam_minimizer (hlam : 0 < lam) (hlam_z : 0 < lam_z) (hβ : 0 < β)
    {L : ℝ} (hL : 0 ≤ L) (hΦL : ∀ x z z', |Φ z x - Φ z' x| ≤ L * dist z z')
    (hΦd : ∀ r : Lp ℝ 2 P, ContDiff ℝ 1 (analysis Φ P r))
    (ρs : Measure (ℝ × Z)) [IsProbabilityMeasure ρs]
    (hρs : klDiv ρs (gibbsRef lam β (gaussianHidden Z lam_z β)) ≠ ⊤)
    (hmin : ∀ ρ' ∈ Domain lam β (gaussianHidden Z lam_z β),
      freeEnergy Φ P f lam β (gaussianHidden Z lam_z β) ρs ≤
        freeEnergy Φ P f lam β (gaussianHidden Z lam_z β) ρ') :
    SatisfiesLSIParam ρs (alphaStar L lam lam_z β
      (freeEnergy Φ P f lam β (gaussianHidden Z lam_z β)
        (gibbsRef lam β (gaussianHidden Z lam_z β)))) := by
  have hgibbs := eq_gibbs_of_isMinimizer Φ P f (gaussianHidden Z lam_z β) hlam hβ ρs hρs hmin
  have hle := hmin _ ⟨inferInstance, by rw [klDiv_self]; exact ENNReal.zero_ne_top⟩
  have h := satisfiesLSIParam_proximalGibbs_of_le Φ P f hlam hlam_z hβ hL hΦL hΦd _ ρs hρs hle
  unfold proximalGibbs at h
  rwa [← hgibbs] at h

end LSI

end LeanTends2Ridgelet
