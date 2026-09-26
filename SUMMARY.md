# 形式化の現状

更新日：2026-09-27。対象：`../draft-BP/07continuous/`（有限ニューラルネットの連続 ridgelet 変換への収束）。
Lean 4 v4.32.0、Mathlib v4.32.0、LeanArchitect v4.32.0、依存：lean-operator-ridgelet（+ vendored lean-ridgelet、FoML）。計画は `PLAN.md`。

## 未解決の `sorry`（意図的に後回し；埋もれさせない）

2026-09-27 時点で 7 宣言（主鎖 4 + Phase F 3）。いずれも原稿では引用または低優先の結果で、当初目標（有限ネット → 連続 ridgelet）の主鎖
（M1 → M3 → M4、static chaos、§10）には**依存しない**（主定理の `#print axioms` は標準 3 公理のみ、Comparator 116 定理で検証）。

| 宣言 | 原稿 | 内容 | 解消に要るもの |
|---|---|---|---|
| `satisfiesLSI_gaussianReal`, `satisfiesLSI_gaussianHidden` (`Dynamics/LSI`) | `lem:lsi`(iii) の (F1) | Gaussian の LSI（Gross） | Bakry–Émery（OU 半群）か two-point LSI + CLT；Mathlib になし。**当初目標に関係する唯一の `sorry`**（`cor:mfld-unconditional` の LSI 定数） |
| `exists_isMFLDFlow` (`Dynamics/Convergence`) | `thm:mfld-wellposed`, `thm:energy-identity` | (A9) の下の MFLD の well-posedness と energy identity | SDE の強解、Girsanov、放物型正則性（Mathlib になし） |
| `gradientFlow_convergence` (`Structure/GradientFlow`) | `thm:m1prime`(c) | 解析的目的関数の勾配流の収束 | Łojasiewicz 不等式（Mathlib になし）；(a)(a′)(b) と有界性・単調性は証明済み |
| `zonalKernel_erf` (`ExplicitGeometry/Circle`) | `lem:erf-hermite`(2) | erf の arcsine 核の閉形式 | $\arcsin$ の Taylor 級数（Mathlib になし）；固有値の減衰は級数なしで証明済み |
| `hasSum_mu`, `minmaxEigen_kernelOp_eq_mu` (`HeavyTail/Spectrum`) | `thm:limit-spectrum`(v), `thm:finite-L-window`(a) | $\sum\mu_k=1$、min–max 値＝固有値 | Hadamard 因数分解；コンパクト自己共役作用素のスペクトル定理（Mathlib になし） |

## 状態の一覧

| 節 | 主結果 | Lean | 状態 |
|---|---|---|---|
| §2 設定 | 定義（`def:feature` … `def:fixed-feature-synthesis`） | `Setting/*` | 完了 |
| §2 | `lem:moment` | `integral_fst_sq_le_of_klDiv_ne_top` (`Basic/Moment`) | 証明済み |
| §2 | `lem:operators` (1)–(5) | `norm_synthesis_le`, `coeFn_synthesisAdjoint`, `kernelOp_isPositive`, `kernelOp_add_smul_comp_kernelResolvent`, `norm_toLp_regRidgelet_le`, `abs_regRidgelet_le`, `push_through`, `tikhonov_isMin`, `norm_smul_kernelResolvent_le` (`Setting/Operators`, `Basic/Operators`) | 証明済み（trace class 性は省略） |
| §2 | `lem:gibbs-variational` | `gibbs_variational`, `toReal_klDiv_gibbs_of_isProbabilityMeasure`, `gibbs_variational_min_of_isProbabilityMeasure` (`Basic/GibbsVariational`) | 証明済み |
| §2 | `lem:minimizer` (1) 展開・凸性 | `populationRisk_sub_eq`, `populationRisk_ge` (`Basic/Minimizer`) | 証明済み |
| §2 | `lem:minimizer` (2) 存在 | `exists_freeEnergy_minimizer` (`Basic/Existence`；KL の部分レベル集合の tightness と弱 lsc は `ToMathlib/KLTight`, `KLLowerSemicontinuous`) | 証明済み（$Z$ Polish、$\varphi$ の $z$ 連続性を仮定） |
| §2 | `lem:minimizer` (2) 一意性 | `freeEnergy_minimizer_unique` | 証明済み |
| §2 | `lem:minimizer` (3) Gibbs 形と逆 | `eq_gibbs_of_isMinimizer`, `isMinimizer_of_eq_gibbs` | 証明済み |
| §2 | `lem:minimizer` (4) 強凸性 | `freeEnergy_sub_eq` | 証明済み |
| §2 | `lem:minimizer` (5) empirical 版 | — | 未着手（$P$ を標本の経験測度にして得る予定） |
| §3 | `thm:m1` (a)–(e) | `map_swap_eq_compProd_of_isMinimizer`, `hiddenMarginal_eq_of_isMinimizer`, `condMeanAmp_eq_of_isMinimizer`, `coeffMeasure_eq_of_isMinimizer`, `toLp_condMeanAmp_eq_of_isMinimizer`, `krr_of_isMinimizer`, `bounds_of_isMinimizer`, `moments_of_isMinimizer`, `density_ratio_of_isMinimizer`, `populationRisk_of_isMinimizer`, `selfconsistent_unique_of_isMinimizer` (`Structure/GibbsMinimizer`) | 証明済み（極小点の存在を仮定に取る） |
| §3 | `lem:gradient` | `fderiv_finiteObjective_apply'` (`Structure/GradientFlow`) | 証明済み |
| §3 | `thm:m1prime` (a),(a′),(b) | `stationary_amplitude`, `stationary_coeffMeasure`, `stationary_hidden`, `stationary_residual_eq`, `stationary_realization_eq`, `stationary_amplitude_eq_empAnalysis`, `stationary_predictor`, `stationary_loss` | 証明済み |
| §3 | `thm:m1prime` (c) 収束 | `gradientFlow_convergence`（単調性 `IsGradientFlow.finiteObjective_antitoneOn`・有界性 `IsGradientFlow.energy_le` は証明済み） | **`sorry`**（Łojasiewicz） |
| §3 | `prop:no-regularization` (1)–(3), `cor:necessity-amplitude` | `IsFixedFeatureFlow.closed_form_zero`, `.tendsto_endpoint`, `.norm_sub_endpoint_le`, `endpoint_sub_pseudoInverse`, `.closed_form`, `.norm_sub_ridgeSolution_le`, `ridgeSolution_sub_pseudoInverse_le`, `finrank_ker_synthE_ge`, `integral_norm_sq_ker_projection`, `necessity_amplitude` (`Structure/NoRegularization`) | 証明済み |
| §5 | `lem:empirical-gibbs` (a)–(d), `lem:quadratic-expansion` | `map_swap_eq_compProd_of_isEmpMinimizer`, `empKrr_of_isEmpMinimizer`, `bounds_of_isEmpMinimizer`, `moments_of_isEmpMinimizer`, `tails_of_isEmpMinimizer`, `tildeFreeEnergy_sub_eq`, `sampleFreeEnergy_sub_eq` (`SampleThreshold/EmpiricalGibbs`) | 証明済み |
| §5 | `lem:uniform-deviation`, `lem:GN`, `lem:HN` | `uniformDev_tail_bound`, `residualDev_tail_bound_ae`, `productDev_tail_bound` (`SampleThreshold/UniformDeviation`; FoML の symmetrization・McDiarmid を利用) | 証明済み |
| §5 | `lem:tanh-complexity`(a) 擬次元 $\le m+1$ | `tanhFeature_pdimLE`, `pdimLE_tanhRidgeClass` (`ToFoML/PseudoDimension`, `ToMathlib/HalfspaceVC`) | 証明済み（原稿の主張どおり $m+1$） |
| §5 | `lem:tanh-complexity`(b), `lem:psi-complexity`（対数因子付き） | `tanh_featureRademacher_le_log` ($18\sqrt{(m+1)\log(N+1)/N}$), `tanh_productRademacher_le_log` ($26\sqrt{\cdots}$) (`ToFoML/SauerShelahCovering`, `Complexity`) | 証明済み（Sauer–Shelah + Dudley） |
| §5 | `lem:tanh-complexity`(b), `lem:psi-complexity`（原稿の $\log$ なし） | `tanh_featureRademacher_le`, `tanh_productRademacher_le`（`ToFoML/HausslerCovering`：Pollard の部分標本化で $\mathcal N(\varepsilon)\le(8/\varepsilon)^{6d}$；`SampleThreshold/TanhHaussler`） | 証明済み（$C_P\le69$、$C'_P\le101$；原稿の 43／63 は未再現） |
| §5 | `thm:m3`, `cor:m3-threshold`, `cor:m3-convergence` | `main_bound`, `klDiv_le_of_sampleThreshold_le`, `convergence_bound` (`SampleThreshold/Main`；Rademacher 複雑度の評価は仮定 `hRad` として明示) | 証明済み |
| §5 | `lem:symmetric-identity`, `lem:linearization`, `lem:coefficient-tv`, `thm:m3-double-prime`, `cor:m3-convergence-prime` | `symmetric_identity`, `self_bounding`, `coeffTV_le`, `m3_double_prime`, `m3_double_prime_rate`, `m3_convergence_prime`, `crude_linearization` (`SampleThreshold/Linearization`) | 証明済み（定数は原稿より鋭い） |
| §5 | `lem:truncation-A`, `thm:m3-prime`, `prop:crude-linearization`（truncation 経路） | —（2026-09-27 に削除） | 枝刈り（係数測度経路 `thm:m3-double-prime` が上位互換；原稿からも削除） |
| §6 | `ass:representability`, `lem:minimum-norm-representer` | `Representable`, `canonicalRidgelet`, `canonicalRidgelet_eq`, `norm_sq_representer_eq`, `eq_canonicalRidgelet_of_norm_le` (`RegularizationLimit/Representer`) | 証明済み |
| §6 | `lem:kl-gaussian-conditional`, `thm:m4-energy` (a)–(d) | `klDiv_gaussianConditional_pair`, `energy_comparison_of_isMinimizer`, `energy_consequences_of_isMinimizer`, `energy_chain_of_isMinimizer`, `pythagoras_of_isMinimizer`, `normalizing_of_isMinimizer` (`RegularizationLimit/Energy`) | 証明済み |
| §6 | `lem:quadratic-functional-I` | —（`ToMathlib/QuadraticFunctional` は 2026-09-27 に削除） | 不要（compact 性なしの経路；原稿から枝刈り） |
| §6 | `lem:density-transfer`, `thm:m4-strong`, `thm:m4-weak`, `cor:m4-little-o` | `tendsto_integral_abs_meanAmpFun_mul_abs_hiddenDensity_sub_one`, `tendsto_norm_meanAmpLp_sub_canonicalRidgelet`, `norms_tendsto`, `tendsto_massNorm_coeffMeasure_sub`, `coeffMeasure_tendsto_weak`, `little_o` (`RegularizationLimit/Convergence`) | 証明済み（Prokhorov 不要の経路） |
| §6 | `thm:order-of-limits` (1),(2) | `order_of_limits_stage_one`, `order_of_limits_stage_two`, `order_of_limits_two_stages` (`RegularizationLimit/OrderOfLimits`) | 証明済み |
| §6 | `thm:order-of-limits` (3)（$t\to\infty$ を先）, `cor:order-of-limits-static` | `order_of_limits_stage_three`, `order_of_limits_three_stages`, `order_of_limits_three_stages_eps` (`RegularizationLimit/OrderOfLimitsStage3`；仮定 (E) `IsErgodicToParticleGibbs`) | 証明済み（static chaos 経由）；(3′)（`thm:reachability-fixed`、SDE）は未着手 |
| §6 | `lem:amplitude-energy`, `prop:tv-reduction` | `isLeast_amplitude_energy`, `sInf_zeroTempEnergy_eq_iInf_tvEnergy`, `isMinOn_tvEnergy_coeffMeasure`, `convexOn_tvEnergy` (`RegularizationLimit/TVReduction`) | 証明済み |
| §4 | `lem:entropy-sandwich` | `entropy_sandwich` (`Dynamics/EntropySandwich`) | 証明済み |
| §4 | `thm:mfld-convergence`（`hyp:W` を満たす流れ + KL 形の一様 LSI の下で） | `freeEnergy_sub_le_exp_mul_of_isMFLDFlow`, `klDiv_le_exp_mul_of_isMFLDFlow`, `norm_realizationLp_sub_sq_le_of_isMFLDFlow` (`Dynamics/Convergence`) | 証明済み（離散 Grönwall） |
| §4 | `lem:lsi` (i)(ii) 分解・shear 輸送 | `map_swap_proximalGibbs`, `map_shear_proximalGibbs`, `lipschitzWith_toEuclideanMap_shear_symm` (`Dynamics/LSI`) | 証明済み |
| §4 | `lem:lsi` (iii)(iv), `cor:uniform-lsi` | `satisfiesLSI_hiddenMarginal_proximalGibbs`, `satisfiesLSIParam_proximalGibbs`, `satisfiesLSIParam_proximalGibbs_of_le` | 証明済み；Holley–Stroock・テンソル化・$C^1$ 輸送・KL 形は `ToMathlib/LogSobolev/` で証明、**Gaussian LSI（Gross）のみ `sorry`** |
| §4 | `thm:mfld-wellposed` + `thm:energy-identity`（(A9) の下の well-posedness） | `exists_isMFLDFlow` | **`sorry`**（確率解析） |
| §4 | `cor:mfld-unconditional` | `mfld_unconditional` | 上記の `sorry` を継承 |
| §4 | **static chaos（原稿の未解決部分、`notes-14`）** | `particleFreeEnergy_sub_eq`, `static_chaos`, `toReal_klDiv_map_eval_particleGibbs_le`, `integral_abs_avg_sub_le_of_isMinimizer_constant`, `eventually_integral_abs_avg_sub_le_of_isErgodic` (`Dynamics/StaticChaos`；`IsErgodicToParticleGibbs` は仮定 (E)) | 証明済み |
| §4 | `def:feature-smooth-bounded` の tanh instance（`lem:tanh-smooth-bounded`, `lem:tanh-gradient-bound`） | `tanhFeatureL2_smoothBounded`, `norm_iteratedFDeriv_one_tanhFeatureL2_le` (`Dynamics/TanhSmoothBounded`；`Feature.restrict`, `Feature.comap`, `tanhFeatureL2` は `Setting/`) | 証明済み（$\|\tanh^{(n)}\|_\infty(R_X^2+1)^{n/2}$、Euclid 積 `WithLp 2` 上） |
| §4 | `lem:particle-wellposed`, `prop:particle-invariant-structure`, propagation of chaos (`thm:finite-time-poc` 等) | — | 未着手（SDE 依存） |
| §10 | `lem:weighted-normal-equation`, `lem:weight-deviation`, `lem:sqrt-lambda-sup`, `lem:tikhonov-rate`, `thm:m4-rate`, `cor:rate-sinf`, `cor:rate-high-temperature`, `prop:finite-dim-sinf` | `weighted_normal_equation`, `weightDeviation_le`, `abs_meanAmpFun_le_sqrt`, `tikhonov_rate`, `rate_coefficient`/`rate_measure`/`rate_realization`, `rates_of_supNormBound`, `rates_highTemp`, `abs_meanAmpFun_le_of_coercive_kernelOp` (`Rates/*`) | 証明済み（source condition は $a\in\{1/2,1\}$） |
| §10 | (SC$_a$) 一般の $a$：`lem:tikhonov-rate`, `thm:m4-rate` | `sourcePower`（固有基底による $T_0^a$）, `tikhonov_rate_pow`, `rate_*_pow` (`Rates/SourcePower`, `ToOperatorRidgelet/SpectralPower`) | 証明済み（$Z$ 可算生成を仮定） |
| §10 | `thm:joint-schedule` (i)(ii) | `joint_schedule_sinf`, `joint_schedule_highTemp` (`Rates/JointSchedule`) | 証明済み（原稿の定数） |
| §5/§10 | `cor:joint-schedule-improved` | `joint_schedule_improved_highTemp`, `joint_schedule_improved_sinf` | (i)(ii)(iii) すべて証明済み（(i)(ii) は `joint_schedule_improved_sinf'`, `joint_schedule_improved_highTemp'`、$M_*$ 一般化版 `cOne'` 経由） |
| §9 零温度 | `thm:gamma-convergence`, `prop:weighted-reduction`, `thm:representer`, `prop:zero-temperature-gibbs` | — | 未着手（Phase E） |
| §11 | `thm:sphere`（円周 $m=2$）(i) zonal 核・三角関数系での対角化、$\mu_\ell$ の級数、(ii) $\mu_\ell>0$、(iii) (R) の Fourier 係数による特徴付けと $u_0^\dagger$ の級数、(iv) source condition（$a=1/2,1$）、(v) 収束 | `kernelFun_eq_zonalKernel`, `kernelOp_cosModeLp`, `trigBasis`, `mercerEigenvalue_eq_tsum`, `mercerEigenvalue_pos`, `representable_iff_summable_of_pos`, `hasSum_canonicalRidgelet`, `exists_sourceCondition_half_iff_summable`, `sphere_convergence` (`ExplicitGeometry/Circle`) | 証明済み（(iv) の一般 $a$ は spectral power の固有基底独立性 `lem:spectral-power-basis-independent` 経由） |
| §11 | `lem:hermite-kernel`, `lem:erf-hermite`(1), `prop:eigen-decay`（erf の幾何減衰、tanh の超多項式減衰） | `zonalKernel_eq_zonalSeries`, `hermiteCoeff_erf`, `mercerEigenvalue_erf_le`, `mercerEigenvalue_tanh_le` (`ExplicitGeometry/CircleHermite`；基盤 `ToMathlib/HermiteExpansion`) | 証明済み（Mehler なし：相関 Gaussian + Hermite 基底）；arcsine 核 `lem:erf-hermite`(2) は $\arcsin$ の級数が Mathlib になく **`sorry`** |
| §11 | `prop:dictionary`, `lem:tanh-fourier`, `prop:tanh-nonadmissible`, `prop:no-min-norm`, 切断の障害、$S^{m-1}$（Funk–Hecke） | — | 未着手（超関数 Fourier 変換・球面調和関数が Mathlib になし） |
| §12 | `lem:normalizing-L`, `lem:bias-integral`, `lem:bias-truncation`, `rem:sign-network`, `prop:kernel-decomposition`, `thm:kernel-limit` | `integral_boxL`, `integral_one_sub_tanh_mul_tanh`, `EL_le`, `kernelFun_signFeature`, `KL_eq`, `abs_KL_sub_kernelInf_le`, `norm_kernelOp_truncatedLaw_sub_le` (`HeavyTail/{BiasIntegral,KernelLimit,OrderOfLimitsL}`) | 証明済み（原稿の定数どおり） |
| §12 | `lem:range-sqrt`, `thm:order-of-limits-L` (a)–(d), `thm:limit-ridgelet` (a)–(d) | `Qlam_limit`, `abs_Qlam_sub_le`, `iteratedLimit_finite_iff_memH1`, `abs_regRidgelet_sub_le`, `tendstoUniformly_RinfLam_of_memH2`, `tendsto_uInf_ray_explicit`, `norm_synthesis_uInf_sub_le` (`HeavyTail/{Resolvent,OrderOfLimitsL}`) | 証明済み（スペクトル理論・弱コンパクト性なし） |
| §12 | `thm:rkhs-H1` (i)(ii)(iii)(v), `thm:range-K-limit` (i) | `coeFn_kernelOp_signFeature`, `representable_iff_memH1`, `canonicalRidgelet_eq_uRep`, `norm_canonicalRidgelet_sq_eq_h1NormSq`, `mem_ker_synthesis_iff`, `memH2_kernelOp`, `kernelOp_eq_of_memH2` (`HeavyTail/RKHS`；$H^1$ は `Setting/SobolevInterval`) | 証明済み；(iv) $\operatorname{ran}K^{1/2}=H^1$ は核作用素の平方根がなく未形式化 |
| §12 | `thm:limit-spectrum` (i)–(iv), `cor:two-sided`, `thm:finite-L-window` (b) | `Kinf_sin`, `Kinf_cos`, `limit_spectrum_ii`, `limit_spectrum_iii_exhaustion`, `kappa_ge`, `two_sided`, `finite_L_window_b`, `abs_minmaxEigen_sub_le` (`HeavyTail/Spectrum`) | 証明済み；(v) $\sum\mu_k=1$（Hadamard）と (a) の min–max＝固有値の同定は **`sorry`**、(c) Jackson は未着手 |
| §12 | `prop:energy-no-R`, `cor:L-uniform`（$H^1$ 形） | `energy_le_Qlam_of_isMinimizer`, `energy_consequences_no_R`, `limsup_energy_truncatedLaw_le` (`HeavyTail/{EnergyNoR,OrderOfLimitsL}`) | 証明済み（$\nu_0^{(L)}$ を直接参照測度に；平滑化不要） |
| §12 | **二重極限（新結果、`notes-15`）** `lem:ht-pythagoras`, `lem:ht-master`, `thm:ht-double-limit` (a)–(c), `prop:ht-H1` (a)–(c) | `pythagoras_general`, `master_inequality`, `double_limit_amplitude`, `double_limit_schedule`, `double_limit_rate`, `H1_Qlam_le`, `H1_amplitude` (`HeavyTail/DoubleLimit`) | 証明済み（一般の $\nu_0$ と $K_\infty$；(R)・(S∞) 不要） |
| §12 | `prop:fourier-reading`, `thm:finite-L-window` (c) | — | 未着手（超関数 Fourier 変換、Jackson の定理） |

## 現在のライブラリ

- `Setting/Feature`：`Feature X Z`（可測な feature $\varphi$、$|\varphi|\le1$）、`Feature.LipschitzIn`。
- `Setting/Tanh`：`tanhFeature m`（(A3)：$\varphi_{(w,b)}(x)=\tanh(\langle w,x\rangle-b)$）、`continuous_tanh`、`abs_tanh_le_one`。
- `Setting/Measures`：`realization`（$F_\rho$）、`hiddenMarginal`（$\nu_\rho$）、`condMeanAmp`（$m_\rho$、`Measure.condKernel`）、
  `coeffMeasure`（$\Pi\rho$、符号付き測度）、`particleMeasure`（$\rho_\theta$）。
- `Setting/Operators`：`analysis`（$S^*r$）、`synthesisFun`、`synthesis`（$S_\nu:L^2(\nu)\to L^2(P_X)$、有界性
  `norm_synthesis_le : ‖S‖ ≤ 1` を証明済み）、`synthesisAdjoint`、`kernelOp`（$K_\nu$）、`kernelResolvent`
  （$(K_\nu+\lambda)^{-1}$、`ContinuousLinearMap.inverse`）、`regRidgelet`（$R_{\lambda,\nu}f$）。
- `Setting/FreeEnergy`：`populationRisk`、`empiricalRisk`、`gibbsRef`（$\mu_U=\mathcal N(0,\beta/\lambda)\otimes\nu_0$）、
  `Domain`、`freeEnergy`、`empiricalFreeEnergy`、`gibbs`（参照測度に対する Gibbs 測度）。
- `Setting/FiniteWidth`：`finiteRealization`（$F_\theta$）、`finiteObjective`（$J_N$）、`empInner`／`empNorm`、
  `empAnalysis`（$S_N^*$）、`empKernel`（$K_{N,\nu}$、`[IsFiniteMeasure ν]` が必要）、`fixedFeatureSynthesis`（$S_N$）。
- `ToMathlib/DonskerVaradhan`：$\int g\,d\rho\le\mathrm{KL}(\rho\|\mu)+\log\int e^g d\mu$（llr 版、`klDiv` 版、
  lintegral 版、有界 $g$ 版）。
- `ToMathlib/GaussianMoments`：$\mathbb E e^{sX^2}=(1-2sv)^{-1/2}$、$\mathbb E|X|\le|\mu|+\sqrt{2v/\pi}$、$\mathbb E X^2=\mu^2+v$。
- `ToMathlib/GaussianCompleteSquare`：$e^{-(as+\lambda a^2/2)/\beta}da=\sqrt{2\pi\beta/\lambda}\,e^{s^2/(2\lambda\beta)}\mathcal N(-s/\lambda,\beta/\lambda)(da)$。
- `Basic/Minimizer`：`realizationLp`／`residualLp`（$L^2$ の realization・残差）、`lem:minimizer`(1)(3)(4)、一意性、
  混合に沿った KL の凸性は `ToMathlib/KLMixture`（`toReal_klDiv_mixture_le`、KL ≤ χ²）。
- `Structure/GibbsMinimizer`：`ampKernel`（$z\mapsto\mathcal N(-s(z)/\lambda,\beta/\lambda)$）、線形ポテンシャルの
  Gibbs 測度の disintegration、`thm:m1`(a)–(e)。
- `Structure/GradientFlow`：`residual`、`particleResolvent`（$(K^\circ+\lambda)^{-1}$）、`lem:gradient`、`thm:m1prime`、
  `IsGradientFlow`（$[0,\infty)$ 上の勾配流）。
- `Structure/NoRegularization`：`particleInner`、`fixedFeatureAdjoint`、`pseudoInverse`（$S_N^\dagger$）、`ridgeSolution`
  （$\gamma_\lambda$）、`IsFixedFeatureFlow`、線形 ODE の閉形式（`ToMathlib/LinearODE`、離散 Grönwall も）、`prop:no-regularization`、
  `cor:necessity-amplitude`。
- `Setting/Sample`：`Feature.sample`（標本点を index 空間とみなす経験 feature）、`uniformFin`、`tildeRisk`、`sampleRisk`、
  `sampleLaw`、`IsRegressionFunction`。`Setting/Rademacher`：FoML の Rademacher 複雑度の薄い wrapper、`featureRademacher`
  （$\hat{\mathfrak R}_N(\Phi)$）、`expectedFeatureRademacher`（$\mathfrak R_N(\Phi)$）、`productClass`、`PB`（$\mathcal P_B$）、
  `uniformDev`、`residualDev`（$G_N$）、`productDev`（$H_N$）。
- `SampleThreshold/EmpiricalGibbs`：経験問題と母集団問題の辞書（`toLpFin`, `empResidual`）、`thm:m1` の経験版、Gaussian の
  Gaussian の裾評価（`ToMathlib/GaussianTail`）、`tildeFreeEnergy`。`UniformDeviation`：可算部分クラスへの還元（`PB0`）、片側 symmetrization・
  contraction（任意の index 型）、McDiarmid の wrapper、`lem:uniform-deviation`, `lem:GN`, `lem:HN`。`Complexity`：
  `lem:tanh-complexity`（Haussler 経由、証明済み）。`Main`：`PopulationMinimizer`／`EmpiricalMinimizers`（設定の仮定の束、`Prop` 構造体）、
  `momentBound`, `deviationBound`, `sampleThreshold`, `goodEvent`, `convEvent`, `thm:m3`, `cor:m3-*`。`Linearization`：
  `linDensity`（$\Pi\varsigma$ の共通密度）、`jeffreys`, `coeffTV`, `empProcess`, `thm:m3-double-prime` 等。
- `Setting/SignedSynthesis`、`ToMathlib/SignedMeasureIntegral`：符号付き測度に対する積分（Jordan 分解）、`massNorm`、
  $S\gamma$、`signedRisk`。
- `RegularizationLimit/Representer`（`Representable`, `canonicalRidgelet`）、`Energy`（`gaussianConditional`, `meanAmpLp`,
  `hiddenPartition`, `thm:m4-energy`）、`Convergence`（`meanAmpFun`, `hiddenDensity`, `MinimizerSchedule`（列の仮定の束）、
  `thm:m4-strong`, `thm:m4-weak`, `cor:m4-little-o`）、`OrderOfLimits`（`coeffRate`, 段階 (1)(2)）、`TVReduction`
  （`P₂`, `polarLift`, `amplitudeMinimizer`, `zeroTempEnergy`, `tvEnergy`, `prop:tv-reduction`）。
- `Basic/Existence`、`ToMathlib/{KLTight,KLLowerSemicontinuous}`：極小点の存在（Donsker–Varadhan の sup 公式、tightness、
  Prokhorov）。`ToMathlib/KLProduct`：積測度と KL（Gibbs 測度の積、可測同型不変性、周辺の data processing、超加法性）。
- `Setting/Dynamics`（`proximalGibbs`, `SatisfiesLSI`, `relativeFisher`, `IsMFLDFlow`（原稿の `hyp:W` を解の定義に）、
  `gaussianHidden`, `lsiRate`, `alphaStar`）、`Setting/Particle`（`particleRisk`, `particleGibbs`（$\pi_M$）, `particleFreeEnergy`,
  `productMinimizer`, `IsErgodicToParticleGibbs`）、`Setting/Rates`（`T₀`, `tikhonovSolution`, `SourceCondition`, `SupNormBound`,
  `weightDeviation`（$\Xi$）, 定数 $C_1, C_1', C_2$）。
- `Dynamics/{EntropySandwich,LSI,Convergence,StaticChaos,TanhSmoothBounded}`、`Rates/{Tikhonov,Main}`。
- `Setting/{HeavyTail,Resolvent,SobolevInterval}`：切断同次法則 $\nu_0^{(L)}$、`tanhFeature1`、`signFeature`、一様しきい値、`kernelFun`、
  $K^{(\infty)}$、$T_1..T_5$, $C_\alpha$、`Kinf`、$\varkappa_k,\mu_k$、min–max 値、`RinfLam`, `uInf`；$Q^\nu_\lambda(f)$；$H^1(-1,1)$（絶対連続 + $L^2$ 導関数）、
  `h1NormSq`, `uRep`。`HeavyTail/{BiasIntegral,KernelLimit,Resolvent,EnergyNoR,DoubleLimit,Spectrum,RKHS,OrderOfLimitsL}`：§12 の定理。
- `Setting/Circle`、`ExplicitGeometry/{CircleHermite,Circle}`：円周入力 + Gaussian 隠れ法則（`AddCircle (2π)`、$\mathbb R^2=\mathbb C$）、
  zonal 核、三角関数系の Hilbert 基底、singular system、`thm:sphere`、Hermite 経由の固有値の級数と減衰。
- `ToMathlib/HermiteExpansion`：Hermite 多項式の $L^2(\gamma)$ での完全性（特性関数）、相関 Gaussian、Mehler 型恒等式。
- `ToOperatorRidgelet/SpectralPower`：Hilbert 基底での対角作用素・spectral power・resolvent 評価。`Rates/SourcePower`：$T_0$ の
  固有基底（HS 性から compact）、`sourcePower`、`SourceConditionPow`、一般 $a$ の率。`Rates/JointSchedule`：$N$ と $(\lambda,\beta)$ の
  同時 schedule。`RegularizationLimit/OrderOfLimitsStage3`：第 3 段階（static chaos + (E)）。
- `ToMathlib/HalfspaceVC`、`ToFoML/{PseudoDimension,SauerShelahCovering}`：擬次元、Sauer–Shelah 被覆数、Dudley からの
  Rademacher 評価（対数付き・Haussler 条件付き）。
- `ToFoML/{Contraction,McDiarmid,Symmetrization}`：任意 index の片側 contraction、McDiarmid の wrapper、
  `IsSeparableClass`（可算稠密部分クラス）とその下での symmetrization・tail bound（FoML の可算条件の緩和）。
- `comparator/`：challenge は §2–6・§10 と static chaos の主定理 **116 件**（`Setting/*` のみ import；閉包に入る定理モジュールは
  `Basic/Operators` と `ToMathlib`/`ToFoML`/`ToOperatorRidgelet` の一部）。`./script/comparator.sh` → `Your solution is okay!`
  （2026-09-26、`comparator/README.md`, `home_page/comparator.html`）。`thm:m1`(d) の 2 件は $L^2$ 所属を仮定として明示（定義的に同値）。

## モジュール構成（リファクタリング後）

すべての定義は `Setting/*`（Feature, Tanh, Measures, Lp, Operators, FreeEnergy, FiniteWidth, FixedFeature, Sample,
Rademacher, SampleThreshold, SignedSynthesis, Dynamics, Particle, Rates, RegularizationLimit, SourcePower）にあり、
定理モジュール（`Basic/`, `Structure/`, `SampleThreshold/`, `RegularizationLimit/`, `Rates/`, `Dynamics/`）は定理のみ。
Comparator の challenge は `Setting/*` だけを import する（`Setting/Lp` が `Basic/Operators` を import する 1 辺のみ定理モジュールが閉包に入る）。
上流向け：`ToMathlib/`（KL、Pinsker、符号付き測度、Gaussian（moments・complete square・tail）、tanh の微分、合成の高階微分、線形 ODE、半空間の VC、log-Sobolev）、`ToFoML/`（symmetrization、contraction、
McDiarmid、擬次元、Sauer–Shelah、Haussler）、`ToOperatorRidgelet/`（spectral power）。

## 原稿からの逸脱（Lean 側の定式化）

`PLAN.md` §1「設計上の決定」を参照。要点：

1. 入力空間・hidden 空間は任意の可測空間、feature は $|\varphi|\le1$ の可測関数（構造体 `Feature`）。
   tanh は具体例 `tanhFeature`。
2. 参照測度 $\nu_0\in\mathcal P(Z)$ を原始的対象にし、$V$ と Lebesgue 測度は動力学・GF・零温度でのみ使う。
   $\nu^*$ の「連続正密度」は「$\nu^*\sim\nu_0$、$d\nu^*/d\nu_0\propto\exp(s^{*2}/(2\lambda\beta))$」になる。
3. free energy の定数 $-\beta\log Z_U$ は落とす。KL は Mathlib の `klDiv`（`ℝ≥0∞` 値）。
4. 条件付き平均振幅は `Measure.condKernel` で定義し、$\nu^*$-a.e. の等式として述べる。
5. 極小点の存在（`lem:minimizer`(2)）は `Basic/Existence`（DV の sup 公式 + Prokhorov）で証明済み。`thm:m1` は
   「$\rho^*$ が極小点」を仮定に取る（存在定理と合わせれば原稿どおり）。
6. `thm:m1prime`, `lem:gradient` は $z$ について微分可能な任意の feature（ノルム空間 $Z$）で証明し、tanh は
   その instance（`differentiable_tanhFeature`）。勾配流 (c) は $Z$ を Hilbert 空間として述べる
   （`tanhFeature` の $Z=\mathbb R^m\times\mathbb R$ は `WithLp` 経由の輸送が未了）。
7. §4：MFLD は法則の曲線として `IsMFLDFlow`（(W1)(W2)：領域、弱連続、二次モーメント、a.e. $t$ の $C^1$ 正密度、
    Fisher 情報の可積分性、energy identity）で定義し、well-posedness はその存在定理（`sorry`、後回し）。$\Theta=\mathbb R\times Z$ の
    Euclid 構造は `WithLp 2` 経由（Mathlib の積は sup ノルム）。LSI は $C^1_c$ 検定関数で定義。Grönwall は離散反復で代替。
    §10：source condition の冪 $T_0^a$ は固有基底で定義（`ToOperatorRidgelet/SpectralPower`、$L^2(\nu_0)$ 可分を仮定；Mathlib に実 Hilbert 空間の spectral calculus がないため）、$\|\nu^*-\nu_0\|_{\mathcal M}$ は
    `massNorm`。static chaos は原稿にない新結果（`notes-14`）。
8. §6：`thm:m4-strong` を先に（$u_0^\dagger\in\overline{\mathrm{ran}\,S_{\nu_0}^*}$ による内積の収束）証明し、
    `thm:m4-weak` はその帰結。Prokhorov・tightness・$I(\gamma,\nu)$ は不要で、$Z$ の位相は $C_b$ の statement にだけ使う。
    $\rho_{\nu,u}$ は可測関数 $u$ で定義（`gaussianConditional`）。列の設定は `MinimizerSchedule`（`Prop` 構造体）。
    `thm:order-of-limits` は有界可測 $g$ で述べ、(3) は `OrderOfLimitsStage3`（static chaos 経由）で証明済み、(3′) は未着手。`prop:tv-reduction` の極小元は Jordan 分解で構成。
9. §5：$\hat{\mathfrak R}_N(\Phi)$ は絶対値付き（FoML）。$\mathcal P_B$ は可積分性込み。ラベルの有界性は $Q$-a.e.。
   $Z$ 可分・第一可算、$\varphi$ の $z$ 連続性、`Nonempty X`, `Nonempty Z` を仮定（tanh で成立）。`thm:m3` の
   Rademacher 評価は仮定 `hRad : Rad_N(Φ) ≤ C√((m+1)/N)` として明示（`lem:tanh-complexity` から供給）。
   係数測度の TV は $\frac12|\mu|(Z)$ の規約（`signedTV`／`coeffTV`）。`thm:m3-double-prime` は決定論的
   （$G_N\le\eta'$, $H_N\le\eta''$, $c_1^2\eta''\le1/8$ の下）に述べ、事象 $\Omega_\delta$ の確率は別補題。
10. `prop:no-regularization` は `EuclideanSpace ℝ (Fin M)` 上で述べ、$\sigma_{\min}$ は「$(\ker S_N)^\perp$ 上で
   $\sigma\|u\|^2\le\langle u,Bu\rangle$ を満たす任意の $\sigma>0$」（存在は `exists_spectral_gap`）に置き換え、
   $\lambda\downarrow0$ の極限は明示的評価 $\|\gamma_\lambda-S_N^\dagger y\|\le\lambda\|S_N^\dagger y\|/\sigma$ で与える。
   (3) の乱数初期化は「平均 0・分散 $\tau^2$・無相関」の座標で十分。
11. 引用定理（SDE、Fokker–Planck 正則性、Łojasiewicz、Sion 等）は定理として述べ、証明は `sorry`。
   仮説を構造体や引数に埋め込まない。

## 公理と `sorry`

目標：全主定理で `#print axioms` = `propext, Classical.choice, Quot.sound`、`sorry` なし。
`sorry` を含む宣言（`grep -rn sorry LeanTends2Ridgelet` で更新）：

| 宣言 | 原稿 | 理由 |
|---|---|---|
| `gradientFlow_convergence` (`Structure/GradientFlow`) | `thm:m1prime`(c) | 解析関数の Łojasiewicz 不等式と大域存在が Mathlib にない |
| `satisfiesLSI_gaussianReal`, `satisfiesLSI_gaussianHidden` (`Dynamics/LSI`) | Gaussian LSI（Gross） | Bakry–Émery（半群）か two-point + CLT が要る；Mathlib になし |
| `exists_isMFLDFlow` (`Dynamics/Convergence`) | `thm:mfld-wellposed`, `thm:energy-identity` | 確率解析（SDE の強解、Girsanov、放物型正則性）が Mathlib にない |

## サイズ

| 項目 | 値 |
|---|---|
| Lean 行数 | 44312 |
| blueprint ノード数 | 919 |
