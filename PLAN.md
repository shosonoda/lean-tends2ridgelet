# 形式化計画：有限ニューラルネットの連続 ridgelet 変換への収束（`07continuous`）

作成日：2026-09-26。対象原稿は `../draft-BP/07continuous/{main.tex, sec-*.tex}`（計画書 `plan.md`、
研究ノート `notes-01`〜`notes-13`）。原稿の証明は一部未完成であり、形式化と執筆を並行して詰める。
本ファイルは「何を・どの順で・どのモジュールに」形式化するかの正本である。日々の進捗は
`PROGRESS.md`、形式化済みの内容と原稿からの逸脱は `SUMMARY.md`、原稿へ書き戻す修正は `ToDraft.md`。

## 0. 原稿の構造と主結果

原稿（`main.tex`）の入力順は sec-01〜06, 09, 10, 11, 12, 08, 07。理論部分は次の 9 節である。

| 節 | ファイル | 内容 | 主結果（`\label`） |
|---|---|---|---|
| 2 | `sec-02-setting` | 設定・記号、$S_\nu, S^*, K_\nu, R_{\lambda,\nu}$、Gibbs 変分原理、free energy の極小点 | `ass:standing` (A1)–(A8), `lem:moment`, `lem:operators`, `lem:gibbs-variational`, `lem:minimizer` |
| 3 | `sec-03-structure` | **M1**：Gibbs 極小点の構造（null-space 効果）、**M1′**：GF + weight decay の停留点、正則化なしの反例 | `thm:m1`, `lem:gradient`, `thm:m1prime`, `prop:no-regularization`, `cor:necessity-amplitude` |
| 4 | `sec-04-dynamics` | **M2**：MFLD、粒子系、LSI、指数収束、well-posedness、有限時間 propagation of chaos | `def:lsi`, `def:mfld`, `def:particle-system`, `def:sgld`, `lem:particle-wellposed`, `prop:particle-invariant-structure`, `lem:lsi`, `cor:uniform-lsi`, `lem:entropy-sandwich`, `hyp:W`, `thm:mfld-convergence`, `prop:bounded-hypotheses`, `thm:bounded-mfld`, `ass:A9`, `def:mfld-solution`, `lem:second-moment`, `lem:exp-moment`, `lem:fixed-flow-sde`, `lem:w2-lipschitz`, `lem:pathwise-gronwall`, `thm:mfld-wellposed`, `lem:kl-girsanov`, `lem:weak-form-holder`, `lem:density-regularity`, `lem:risk-derivative`, `thm:energy-identity`, `cor:mfld-unconditional`, `thm:bounded-finite-width`, `ass:A9inf`, `lem:particle-moments`, `lem:particle-pathwise`, `lem:particle-polynomial`, `lem:iid-sampling`, `thm:finite-time-poc`, `cor:finite-time-poc`, `thm:reachability-fixed`, `cor:simultaneous-schedule`（引用定理 `thm:cited-*` は形式化対象外） |
| 5 | `sec-05-sample-threshold` | **M3**：標本数しきい値、$N^{-1/2}$ 化 | `lem:empirical-gibbs`, `def:rademacher`, `lem:uniform-deviation`, `lem:tanh-complexity`, `lem:quadratic-expansion`, `thm:m3`, `cor:m3-threshold`, `cor:m3-convergence`, `lem:symmetric-identity`, `lem:linearization`, `lem:GN`, `lem:psi-complexity`, `lem:HN`, `lem:truncation-A`, `prop:crude-linearization`, `thm:m3-prime`, `lem:coefficient-tv`, `thm:m3-double-prime`, `cor:m3-convergence-prime`, `cor:joint-schedule-improved` |
| 6 | `sec-06-regularization-limit` | **M4**：energy 比較、canonical ridgelet への収束、極限順序、零温度への還元 | `ass:representability`, `lem:minimum-norm-representer`, `lem:kl-gaussian-conditional`, `thm:m4-energy`, `thm:m4-weak`, `lem:density-transfer`, `thm:m4-strong`, `cor:m4-little-o`, `hyp:HM2`, `hyp:HM2prime`, `thm:order-of-limits`, `cor:order-of-limits-unconditional`, `lem:amplitude-energy`, `prop:tv-reduction` |
| 9 | `sec-09-zero-temperature` | 零温度極限：$\Gamma$-収束、$V$ 重み付き TV 罰則 $\Phi_V$、疎性（$N+1$ 原子） | `ass:A8prime`, `lem:gibbs-min-on-P`, `lem:entropy-lower-bound`, `lem:weak-continuity`, `lem:mollification`, `thm:gamma-convergence`, `prop:weighted-reduction`, `cor:coefficient-zero-temperature`, `prop:gamma-coefficient`, `lem:weak-star`, `lem:weighted-tv-extreme`, `lem:minimax`, `lem:dual-certificate`, `thm:representer`, `cor:zt-accumulation`, `lem:barycenter`, `prop:zero-temperature-gibbs`, `thm:population-support` |
| 10 | `sec-10-rates` | 正則化極限の収束率（重み付き Tikhonov、source condition） | `ass:rates`, `lem:weighted-normal-equation`, `lem:weight-deviation`, `lem:sqrt-lambda-sup`, `lem:tikhonov-rate`, `thm:m4-rate`, `cor:rate-sinf`, `cor:rate-high-temperature`, `prop:finite-dim-sinf`, `thm:joint-schedule` |
| 11 | `sec-11-explicit-geometry` | 斉次 ridgelet との対応、tanh の非 admissibility、球面入力の固有値 | `prop:dictionary`, `lem:tanh-fourier`, `prop:tanh-nonadmissible`, `prop:no-min-norm`, `lem:nested`, `prop:tube-analyticity`, `prop:no-limit-min-norm`, `lem:hermite-kernel`, `lem:erf-hermite`, `thm:sphere`, `prop:eigen-decay`, `lem:zonal-general`, `lem:gegenbauer-chain`, `thm:sphere-general`, `thm:sphere-general-udagger`, `prop:eigen-bounds-general` |
| 12 | `sec-12-heavy-tail` | 重い裾の hidden law（$m=1$）：sign network 核への収束、$H^1$ 型 (R) | `def:truncated-law`, `lem:normalizing-L`, `lem:continuous-approximation`, `lem:bias-integral`, `lem:bias-truncation`, `prop:kernel-decomposition`, `thm:kernel-limit`, `prop:fourier-reading`, `thm:limit-spectrum`, `cor:two-sided`, `thm:finite-L-window`, `lem:range-sqrt`, `thm:rkhs-H1`, `thm:range-K-limit`, `thm:order-of-limits-L`, `prop:energy-no-R`, `cor:L-uniform`, `thm:limit-ridgelet` |

論文の主張の核は **M1（`thm:m1`）**：正則化 free energy
$\mathcal F(\rho)=L(\rho)+\beta\,\mathrm{KL}(\rho\|\mu_U)$ の唯一の極小点 $\rho^*$ は
$\rho^*(da\,dz)=\nu^*(dz)\,\mathcal N(-s^*(z)/\lambda,\beta/\lambda)(da)$、
$\nu^*\propto\exp(s^{*2}/(2\lambda\beta))\,\nu_0$ であり、条件付き平均振幅は学習された hidden marginal
に関する正則化 ridgelet 変換 $m_{\rho^*}=R_{\lambda,\nu^*}f$、realization は kernel ridge regression
$F_{\rho^*}=K_{\nu^*}(K_{\nu^*}+\lambda)^{-1}f$ になる。M3（標本数）、M4（正則化の消去）は M1 の上に載る。

## 1. 主要な定義（Lean での対応）

原稿の記号と Lean の名前の対応。すべて `namespace LeanTends2Ridgelet`。

| 原稿 | 意味 | Lean（予定名） | モジュール |
|---|---|---|---|
| $\mathcal X, P_X$ | 入力空間・入力分布 | `X`, `P : Measure X` `[IsProbabilityMeasure P]` | `Setting/Feature` |
| $Z$, $\varphi_z(x)$ | hidden parameter、feature（$\lvert\varphi\rvert\le1$、可測） | `structure Feature X Z` (`φ : Z → X → ℝ`, `measurable`, `abs_le_one`) | `Setting/Feature` |
| $\tanh(w^\top x-b)$ | 具体例 (A3) | `tanhFeature m : Feature (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) × ℝ)` | `Setting/Tanh` |
| $\Theta=\mathbb R\times Z$, $\theta=(a,z)$ | particle | `ℝ × Z` | `Setting/Measures` |
| $F_\rho$ | realization $\int a\varphi_z(x)\rho(d\theta)$ | `realization Φ ρ : X → ℝ` | `Setting/Measures` |
| $\nu_\rho$ | hidden marginal | `hiddenMarginal ρ := ρ.map Prod.snd` | `Setting/Measures` |
| $m_\rho$ | 条件付き平均振幅 $\mathbb E_\rho[a\mid z]$ | `condMeanAmp ρ z := ∫ a, a ∂((ρ.map Prod.swap).condKernel z)` | `Setting/Measures` |
| $\Pi\rho$ | 係数測度（符号付き） | `coeffMeasure ρ : SignedMeasure Z := (ρ.withDensityᵥ (·.1)).map Prod.snd`；補題 `coeffMeasure = (hiddenMarginal ρ).withDensityᵥ (condMeanAmp ρ)` | `Setting/Measures` |
| $S_\nu$ | 合成作用素 $L^2(\nu)\to L^2(P_X)$ | `synthesis Φ P ν : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P` | `Setting/Operators` |
| $S^*r$ | 共役（$\nu$ に依らない関数） | `analysis Φ P r : Z → ℝ := fun z => ∫ x, φ z x * r x ∂P`；補題 `adjoint (synthesis ..) r = analysis .. r` in `L²(ν)` | `Setting/Operators` |
| $K_\nu$ | kernel operator $S_\nu S_\nu^*$ | `kernelOp Φ P ν` | `Setting/Operators` |
| $(K_\nu+\lambda)^{-1}$ | resolvent | `kernelResolvent Φ P ν λ : Lp ℝ 2 P ≃L[ℝ] Lp ℝ 2 P`（Lax–Milgram / 全単射） | `Setting/Operators` |
| $R_{\lambda,\nu}f$ | 正則化 ridgelet 変換 | `regRidgelet Φ P ν λ f : Z → ℝ := analysis .. ((kernelResolvent ..).symm f)`（点ごとに定義） | `Setting/Operators` |
| $S_\nu^\dagger f$ | canonical ridgelet（最小ノルム表現子） | `canonicalRidgelet`（$f\in\mathrm{ran}\,S_\nu$ の下で `(ker S)^⊥` 上の唯一解） | `RegularizationLimit/Representer` |
| $L(\rho)$, $L_N(\rho)$ | population / empirical risk | `populationRisk Φ P f ρ`, `empiricalRisk Φ x y ρ` | `Setting/FreeEnergy` |
| $\mu_U$, $\nu_0$ | Gibbs 参照測度 $\mathcal N(0,\beta/\lambda)\otimes\nu_0$ | `gibbsRef λ β ν₀ := (gaussianReal 0 (β/λ)).prod ν₀` | `Setting/FreeEnergy` |
| $\mathcal D$, $\mathcal F$ | 領域、free energy $L+\beta\,\mathrm{KL}(\cdot\|\mu_U)$ | `Domain`, `freeEnergy` （`InformationTheory.klDiv`、`.toReal`） | `Setting/FreeEnergy` |
| $\hat\mu_W$ | Gibbs 測度 $Z_W^{-1}e^{-W/\beta}$ | `gibbs μ_ref β W`（参照測度に対する密度で定義） | `Setting/FreeEnergy` |
| $F_\theta$, $J_N$, $S_N$, $K_{N,\nu}$ | 有限幅・有限標本の対象 | `finiteRealization`, `finiteObjective`, `empiricalSynthesis`, `empiricalKernel` | `Setting/FiniteWidth` |
| $\mathrm{LSI}(\alpha)$ | 対数 Sobolev 不等式 | `SatisfiesLSI μ α` | `Setting/Dynamics` |

**設計上の決定（原稿からの一般化・変更；`ToDraft.md` にも記録）**

1. **抽象設定。** 入力 $\mathcal X$ は任意の可測空間 + 確率測度、hidden $Z$ は任意の可測空間、feature は
   $|\varphi|\le1$ の可測関数、として定式化する（構造体 `Feature`）。(A1) の Lipschitz 性・(A3) の
   解析性・(A6)(A7) は必要な補題でのみ追加仮定にする（tanh 具体例 `tanhFeature` で検証）。
   M1・M3・M4 はこの一般性で成り立つ。
2. **参照測度 $\nu_0$ を原始的対象にする。** 原稿は $\nu_0=Z_0^{-1}e^{-V/\beta}dz$ と Lebesgue 測度から
   定義するが、M1/M3/M4 に必要なのは $\nu_0\in\mathcal P(Z)$ だけである。$\nu^*$ の密度は
   $d\nu^*/d\nu_0\propto\exp(s^{*2}/(2\lambda\beta))$ として述べる（「連続正密度」は
   $\nu^*\sim\nu_0$ に置き換わる）。$V$ と Lebesgue 測度は動力学（§4, (A8)）・GF（M1′）・零温度（§9）
   でのみ登場させる。
3. **free energy の定数。** $-\beta\log Z_U$ は落とす（極小点・差には無関係）。
4. **KL は Mathlib の `InformationTheory.klDiv : Measure → Measure → ℝ≥0∞`。** 領域は
   `klDiv ρ μ_U ≠ ⊤`。Donsker–Varadhan 変分公式（`lem:moment` の道具）は Mathlib にないので
   `ToMathlib/` で証明する。
5. **条件付き平均は `Measure.condKernel`（standard Borel、`Prod.swap` 経由）で定義**し、
   `coeffMeasure = ν_ρ.withDensityᵥ m_ρ`（disintegration）を補題にする。M1 の
   「$m_{\rho^*}(z)=-s^*(z)/\lambda$ for all $z$」は $\nu^*$-a.e. 等式 + 明示的な分解
   `ρ* = (ν* ⊗ₘ gaussianKernel).map Prod.swap` の形で述べる。
6. **`sorry` と公理。** 引用定理（`thm:cited-*`、Łojasiewicz、SDE の well-posedness、Fokker–Planck の
   正則性、Sion の minimax、Fournier–Guillin）は Lean では引用できない。方針は (i) Mathlib で
   証明できるものは `ToMathlib/` で証明、(ii) それ以外も**定理として述べ、証明を `sorry` にする**
   （仮説を構造体や引数に埋め込まない）。未実装部分は `sorry` の位置として blueprint に
   そのまま現れる（LeanArchitect が `\leanok` を付けない）。`axiom` は使わない。
   `SUMMARY.md` に `sorry` を含む宣言の一覧を保つ。
6A. **連続関数計算。** Mathlib v4.32.0 には実 Hilbert 空間上の作用素の CFC がない。Hayata-Yamasaki-Group の
   `lean-quantum-private`／`lean-operational-private`／`lean-entropy-private` は複素 Hilbert 空間の Mathlib CFC 上に
   構築され（Lean v4.29.0-rc）、実 $L^2(\nu_0)$ には直接使えない。$T_0^a$ は lean-operator-ridgelet の固有基底
   （`isCompactOperator_of_summable_inner`, `exists_hilbertBasis_eigenvector_of_isCompactOperator`）で定義する。
7. **依存ライブラリ。** toolchain を Lean v4.32.0 に合わせ、
   [lean-operator-ridgelet](https://github.com/shosonoda/lean-operator-ridgelet)
   （`subDir = "OperatorRidgelet"`）を `require` する。これにより `OperatorRidgelet.*`、
   vendored の `LeanRidgelet.*`（activation space の部分集合）、`NeuralNetworkProofs.*`、
   および推移的に `FoML.*`（lean-rademacher：Rademacher 複雑度、symmetrization、McDiarmid、
   contraction、Dudley）が使える。`lean-ridgelet-dev` 本体は `LeanRidgelet` のモジュール名が
   vendored 版と衝突するため `require` しない；必要な補題（`ToMathlib/HilbertSchmidtKernel`
   等）は出典を docstring に記して `ToRidgelet/` に移植する。積極的に使う既存資産：

   | 用途 | 既存の宣言・モジュール |
   |---|---|
   | Gaussian の tilt・平方完成・moment | `OperatorRidgelet.ToMathlib.GaussianTilt`, `GaussianRealIntegral`, `GaussianQuadraticForm` |
   | 符号付き測度の密度・map | `OperatorRidgelet.ToMathlib.VectorMeasureWithDensity`, `VectorMeasureMapDensity`, `VectorMeasureRadonNikodym`, `WithDensityMap` |
   | 正作用素・固有基底・trace class | `OperatorRidgelet.ToMathlib.PositiveOperator`, `PositiveEigenbasis`, `TraceClassEigenbasis`, `NuclearTrace`, `HilbertSchmidtBasis` |
   | $L^2$ の Bochner 積分・双対 | `LeanRidgelet.ToMathlib.BochnerIntegralL2`, `L2Duality`（vendored） |
   | 標本平均・積分標本化 | `OperatorRidgelet.ToMathlib.SampleMeanL1`, `IntegratedSampling`, `Symmetrization` |
   | Rademacher 複雑度・symmetrization・McDiarmid | `FoML.Rademacher.*`, `FoML.Probability.McDiarmid`, `FoML.Learning.Contraction`, `FoML.Entropy.Dudley` |
   | ridge feature の contraction | `OperatorRidgelet.ToFoML.RidgeFeature`, `ActivationContraction`, `BoundedDifference`, `RademacherSigns` |
   | 有限幅ネットの標本化 | `OperatorRidgelet.Sampling.*`（`rademacherComplexity`, `sampledNetwork`, Barron 型評価） |
   | tanh の tempered 実現・Fourier 変換 | `LeanRidgelet.Activation.Tanh`（vendored）、`OperatorRidgelet.Tempered.*` |

   新規の汎用補題は `ToMathlib/`、ridgelet 固有の新規材料は `ToRidgelet/`、operator ridgelet
   固有の新規材料は `ToOperatorRidgelet/`、学習理論の新規材料は `ToFoML/` に置く。

## 2. モジュール構成

```
LeanTends2Ridgelet.lean                     ルート（全モジュールを import）
LeanTends2Ridgelet/
  Setting/          定義のみ（Comparator challenge はここだけを import する）
    Feature.lean        Feature 構造体、Lipschitz/解析性の追加述語
    Tanh.lean           tanhFeature、|tanh|≤1、Lipschitz 定数 √(R_X²+1)
    Measures.lean       realization, hiddenMarginal, condMeanAmp, coeffMeasure
    Operators.lean      synthesis, analysis, kernelOp, kernelResolvent, regRidgelet
    FreeEnergy.lean     populationRisk, empiricalRisk, gibbsRef, Domain, freeEnergy, gibbs
    FiniteWidth.lean    finiteRealization, finiteObjective, empiricalSynthesis, empiricalKernel
    Rademacher.lean     empRademacher, rademacher（§5 の定義）
    Dynamics.lean       SatisfiesLSI, proximalGibbs, Hyp W 構造体（§4 の定義）
    ZeroTemperature.lean  F₀, Φ_V, E₀（§9 の定義）
    Rates.lean          T₀ = S₀*S₀, source condition, 重み w（§10 の定義）
  Basic/            §2 の補題
    Moment.lean         lem:moment
    Operators.lean      lem:operators
    GibbsVariational.lean lem:gibbs-variational
    Minimizer.lean      lem:minimizer (1),(3),(4),(5)
    Existence.lean      lem:minimizer (2)（Prokhorov + KL の lsc）
  Structure/        §3
    GibbsMinimizer.lean thm:m1（population・empirical）
    GradientFlow.lean   lem:gradient, thm:m1prime (a),(a'),(b)；(c) は条件付き
    NoRegularization.lean prop:no-regularization, cor:necessity-amplitude
  SampleThreshold/  §5
    EmpiricalGibbs.lean lem:empirical-gibbs, lem:quadratic-expansion
    UniformDeviation.lean lem:uniform-deviation（symmetrization + McDiarmid）
    Complexity.lean     lem:tanh-complexity（後回し；まず仮説として扱う）
    Main.lean           thm:m3, cor:m3-threshold, cor:m3-convergence
    Linearization.lean  lem:symmetric-identity, lem:linearization, lem:GN, lem:HN, lem:coefficient-tv, thm:m3-double-prime, cor:m3-convergence-prime
  RegularizationLimit/ §6
    Representer.lean    ass:representability, lem:minimum-norm-representer
    Energy.lean         lem:kl-gaussian-conditional, thm:m4-energy
    Convergence.lean    thm:m4-weak, lem:density-transfer, thm:m4-strong, cor:m4-little-o
    OrderOfLimits.lean  hyp:HM2, thm:order-of-limits (1),(2),(3)
    TVReduction.lean    lem:amplitude-energy, prop:tv-reduction
  Dynamics/         §4（SDE を要しない部分）
    EntropySandwich.lean lem:entropy-sandwich
    Convergence.lean    thm:mfld-convergence（Hyp W と一様 LSI を仮定した Grönwall）
    LSI.lean            lem:lsi, cor:uniform-lsi（Holley–Stroock・テンソル化・輸送は ToMathlib）
    Particle.lean       prop:particle-invariant-structure（有限次元 Gaussian 積分）
  ZeroTemperature/  §9
  Rates/            §10
  ExplicitGeometry/ §11（選択的）
  HeavyTail/        §12（選択的）
  ToMathlib/        Mathlib 向け汎用補題（Donsker–Varadhan、Pinsker、KL の lsc/tightness、
                    Lax–Milgram 形の resolvent、LSI 等）
  ToRidgelet/       lean-ridgelet 向け（確率測度に関する合成作用素・共役・HS 性、canonical ridgelet；
                    lean-ridgelet-dev からの移植もここ）
  ToOperatorRidgelet/ lean-operator-ridgelet 向け（kernel ridge の恒等式、正作用素の resolvent 等）
  ToFoML/           lean-rademacher 向け（FoML にない Rademacher 関連の新規補題）
comparator/         Challenge.lean（Setting/* のみ import）、Solution.lean、config.json
blueprint/src/content.tex  原稿の章立てに従い \inputleanmodule で取り込む
```

`Setting/*` と定理モジュールの分離は Comparator のためである（`AGENTS.md`）。

## 3. マイルストーン

各フェーズの終了条件：対象定理が `sorry` なしで `lake build` を通り、`#print axioms` が
`propext, Classical.choice, Quot.sound` のみ。フェーズ A–C が完了した時点で Comparator を導入する。

### Phase 0：基盤（M0）

- [ ] `Setting/Feature`, `Tanh`, `Measures`, `Operators`, `FreeEnergy`, `FiniteWidth` の定義を書き、
      ビルドを通す（定義に `sorry` を残さない）。
- [ ] `blueprint/src/content.tex` を原稿の章立て（§2, 3, 5, 6, 4, 9, 10, 11, 12 + ToMathlib 付録）に
      置き換え、`macros/common.tex` に原稿マクロ（`\R, \E, \KL, \Ent, \ran, \dd, \Rlam, \Ymax, \calD, \calF, \calP, \calX, \calM, \TV, \osc` 等）を登録。
- [ ] `ToMathlib/` の最初の補題：Donsker–Varadhan（$\int g\,d\rho\le\mathrm{KL}(\rho\|\mu)+\log\int e^g d\mu$）、
      Gaussian の $\mathbb E e^{sX^2}$、平方完成による Gaussian 分解。

### Phase A：構造定理（M1, M1′）— 原稿 §2, §3

優先度最高。原稿の核であり、M3・M4 の前提。

- [ ] `lem:moment`：$\int a^2 d\rho\le\frac{2\beta}{\eta\lambda}[\mathrm{KL}+\frac12\log\frac1{1-\eta}]$。
- [ ] `lem:operators`：$S_\nu$ の有界性（$\|S_\nu\|\le1$）、共役 $S^*r(z)=\langle\varphi_z,r\rangle$、
      $K_\nu\ge0$、$\|K_\nu\|\le1$、$(K_\nu+\lambda)^{-1}$ の存在と $\le1/\lambda$、
      $\|R_{\lambda,\nu}f\|_{L^2(\nu)}\le\|f\|/(2\sqrt\lambda)$、$\sup|R_{\lambda,\nu}f|\le\|f\|/\lambda$、
      push-through 恒等式、Tikhonov 汎関数の唯一極小。trace class 性は後回し（HS 性のみ）。
- [ ] `lem:gibbs-variational`：$\int W d\rho+\beta\,\mathrm{Ent}(\rho)=\beta\,\mathrm{KL}(\rho\|\hat\mu_W)-\beta\log Z_W$
      （Lean では参照測度に対する相対形：$\mathrm{KL}(\rho\|\hat\mu_W)=\mathrm{KL}(\rho\|\mu)+\frac1\beta\int W d\rho+\log Z_W$）。
- [ ] `lem:minimizer` (1) $L$ の展開式と凸性、(3) Gibbs 形（極小点 ⇒ 自己無撞着方程式、およびその逆）、
      (4) $\mathcal F(\rho)-\mathcal F(\rho^*)=\frac12\|F_\rho-F_{\rho^*}\|^2+\beta\,\mathrm{KL}(\rho\|\rho^*)$、(5) empirical 版。
      **極小点の存在 (2) は別モジュール `Basic/Existence`**（Prokhorov は Mathlib にあり；
      KL の弱 lsc と部分レベル集合の tightness は ToMathlib）。存在は Phase D に回し、
      Phase A の定理は「$\rho^*$ が極小点ならば」の形で述べる。
- [ ] `thm:m1` (a)–(e)。(a) 分解、(b) $m_{\rho^*}=-s^*/\lambda$ と $\Pi\rho^*\in\mathrm{ran}\,S^*_{\nu^*}$、
      (c) KRR 恒等式、(d) 評価、(e) 自己無撞着方程式の一意性と risk の値。
- [ ] `lem:gradient`, `thm:m1prime` (a), (a′), (b)（有限次元、`Fin M`、`Fin N`；勾配は `fderiv`）。
      (c) は Picard–Lindelöf（Mathlib）で大域解と有界性・単調性まで証明し、Łojasiewicz による
      収束は「Łojasiewicz 不等式が成り立つ」仮説付きで述べる（Mathlib に解析関数の Łojasiewicz なし）。
- [ ] `prop:no-regularization` (1)(2)（有限次元線形 ODE；`Matrix.exp` または Mathlib の `exp` を利用）、
      (3)（期待値計算）、`cor:necessity-amplitude`（(1)(3) の言い換え）。

### Phase B：標本数しきい値（M3）— 原稿 §5

- [ ] `lem:empirical-gibbs`（`thm:m1` の empirical 版 + 裾評価）。
- [ ] `lem:quadratic-expansion`（`lem:minimizer`(4) の両版）。
- [ ] `lem:uniform-deviation`：$\hat{\mathfrak R}_N(\mathcal H_B)=B\hat{\mathfrak R}_N(\Phi)$、
      $\mathbb E G_\pm\le2B(B+Y_{\max})\mathfrak R_N(\Phi)$、高確率版（McDiarmid）。
      Rademacher の道具は `ToFoML/`（FoML から移植）。
- [ ] `thm:m3`：$\frac12\|F_{\rho_N^*}-F_{\rho^*}\|^2+\beta\,\mathrm{KL}(\rho_N^*\|\rho^*)\le\Delta_N(\delta)$ 両方向。
      $\mathfrak R_N(\Phi)$ は明示的な量として残す（`lem:tanh-complexity` の
      $\mathfrak R_N(\Phi)\le C_P\sqrt{(m+1)/N}$ は擬次元 + Haussler + Dudley が必要で重い；
      まず仮説として切り出し、後で `ToFoML/` に移す）。
- [ ] `cor:m3-threshold`, `cor:m3-convergence`（Pinsker は ToMathlib）。
- [ ] $N^{-1/2}$ 化：`lem:symmetric-identity`, `lem:linearization`, `lem:GN`, `lem:HN`,
      `lem:coefficient-tv`, `thm:m3-double-prime`, `cor:m3-convergence-prime`。
      `thm:m3-prime`（truncation 経路）と `prop:crude-linearization` は 2026-09-27 に枝刈り（Lean・原稿とも削除）。
- [ ] `cor:joint-schedule-improved` は Phase D（§10）の後。

### Phase C：正則化極限（M4）— 原稿 §6

- [ ] `lem:minimum-norm-representer`（Hilbert 空間の直交分解；`ran S` の閉性不要）。
- [ ] `lem:kl-gaussian-conditional`（Gaussian 条件付き法則の KL；chain rule は Mathlib
      `klDiv_compProd_eq_add` を使う）。
- [ ] `thm:m4-energy` (a)–(d)：エネルギー比較 $L(\rho^*)+\beta\,\mathrm{KL}(\rho^*\|\mu_U)\le\frac\lambda2\|u_0^\dagger\|^2$、
      chain rule、Pythagoras 恒等式、正規化定数。
- [x] `thm:m4-weak`, `lem:density-transfer`, `thm:m4-strong`,
      `cor:m4-little-o`（$\lambda_n\to0$, $\kappa_n\to0$ の列に沿った $L^2(\nu_0)$ 強収束・TV 収束）。
- [x] `thm:order-of-limits` (1), (2), (3)（(3) は static chaos 経由、(E) の下；(3′) は SDE 依存で未着手）。
- [ ] `lem:amplitude-energy`, `prop:tv-reduction`（$\beta=0$ の TV 正則化への還元）。

### Phase D：存在・動力学の非確率的部分・収束率 — 原稿 §2(2), §4（一部）, §10

- [ ] `Basic/Existence`：`lem:minimizer`(2)（KL の部分レベル集合の tightness、弱 lsc、Prokhorov）。
- [ ] `lem:entropy-sandwich`；`thm:mfld-convergence` を「`hyp:W` を満たす曲線 + 近接 Gibbs 測度の
      一様 LSI($\alpha_*$)」を仮定した Grönwall として証明（free energy、KL、$L^2$ の指数減衰；
      $W_2$ の評価は Talagrand が必要なので後回し）。
- [ ] `lem:lsi`, `cor:uniform-lsi`：Holley–Stroock 摂動、積測度のテンソル化、Lipschitz 輸送の
      3 補題を `ToMathlib/LogSobolev/` に整備した上で証明（大きい；Mathlib に LSI がない）。
- [ ] `prop:particle-invariant-structure`（有限次元 Gaussian 積分、行列式）。
- [ ] §10：`lem:weighted-normal-equation`, `lem:weight-deviation`, `lem:sqrt-lambda-sup`,
      `lem:tikhonov-rate`（$T_0^a$ は連続関数計算 `cfc`）, `thm:m4-rate`, `cor:rate-sinf`,
      `cor:rate-high-temperature`, `prop:finite-dim-sinf`, `thm:joint-schedule`, `cor:joint-schedule-improved`。

### Phase E：零温度極限と疎性 — 原稿 §9

- [ ] `lem:gibbs-min-on-P`, `lem:entropy-lower-bound`, `lem:weak-continuity`, `lem:mollification`。
- [ ] `thm:gamma-convergence` (a)–(d)（$\Gamma$-収束の定義は自前）。
- [ ] `prop:weighted-reduction`, `cor:coefficient-zero-temperature`, `prop:gamma-coefficient`。
- [ ] 疎性：`lem:weak-star`, `lem:weighted-tv-extreme`（Krein–Milman は Mathlib）、`lem:minimax`
      （Sion は Mathlib にない → 有限次元 empirical の場合に限定するか、`ToMathlib/` で証明）、
      `lem:dual-certificate`, `thm:representer`, `cor:zt-accumulation`, `lem:barycenter`
      （Carathéodory は Mathlib）、`prop:zero-temperature-gibbs`, `thm:population-support`。

### Phase F：明示的 geometry と重い裾 — 原稿 §11, §12（2026-09-27 着手・§12 と円周の §11 は同日完了；非形式証明と並行）

位置づけ：主鎖は (R)・source condition を仮定として受け取る。§11 は極限の同定（古典 ridgelet でなく
$\nu_0$-canonical ridgelet；tanh は同次 geometry で非 admissible）と球面の明示例、§12 は (R) が $f\in H^1$ に
なる重い裾の例（$m=1$）。二重極限の収束（`thm:m4-strong` 型）が §12 の主要な未解決部分。

モジュール（定義は `Setting/`、定理は `HeavyTail/`, `ExplicitGeometry/`）：

- `Setting/HeavyTail`：$c_\alpha,\ell_\alpha,M_L,Z_L$、切断同次法則 $\nu_0^{(L)}$（`truncatedLaw`）、`tanhFeature1`、
  `signFeature`、一様しきい値 $\varpi$、核関数 `kernelFun`、極限核 $K^{(\infty)}=1-c_\alpha|x-x'|$、$I_\alpha,J_\alpha,D_\alpha,\Psi_L$。
- `Setting/Resolvent`：二次形式 $Q^\nu_\lambda(f)=\langle f,(K_\nu+\lambda)^{-1}f\rangle$。
- `HeavyTail/BiasIntegral`：`lem:normalizing-L`, `lem:bias-integral`, `lem:bias-truncation`, `rem:sign-network`（`eq:sign-kernel`）。
- `HeavyTail/Resolvent`：`thm:order-of-limits-L`(a)（resolvent 摂動）、`thm:limit-ridgelet`(a)、`lem:range-sqrt`、
  核の sup 差 → 作用素ノルム。
- `HeavyTail/EnergyNoR`：`prop:energy-no-R`、`cor:L-uniform`（抽象形）。
- `HeavyTail/KernelLimit`：`prop:kernel-decomposition`, `thm:kernel-limit`（$\eps_L\le C_\alpha L^{-\min(1,2\alpha)}$）。
- `HeavyTail/RKHS`：$H^1(-1,1)$ を「絶対連続で $L^2$ 導関数をもつ」で自前定義し、`thm:rkhs-H1`, `thm:range-K-limit`(i),
  `thm:order-of-limits-L`(b)(c)、`cor:L-uniform` の $H^1$ 形、`thm:limit-ridgelet`(b)(c)。
- `HeavyTail/Spectrum`：`thm:limit-spectrum`（固有関数 $\sin\varkappa x$, $\cos\varkappa x$ と ODE；完全性は Sturm–Liouville が
  Mathlib になく難）、`cor:two-sided`、`thm:finite-L-window`(a)(b)（Weyl 摂動）。(c) Jackson は引用。
- `Setting/Circle`, `ExplicitGeometry/Circle`：$m=2$（円周）の `thm:sphere`：Mathlib の Fourier 級数（`AddCircle`）で zonal 核の
  対角化。`lem:hermite-kernel`（Mehler）、`lem:erf-hermite` は Mathlib に基盤がなく `sorry` 見込み。
- 後回し：`prop:dictionary`（lean-operator-ridgelet の tempered 再構成と接続）、`lem:tanh-fourier`・`prop:tanh-nonadmissible`
  （tanh の超関数 Fourier 変換）、Funk–Hecke（`thm:sphere-general`）、`prop:fourier-reading`。

リファクタリング候補（Phase F 終了後）：`Feature.kernelFun`（`Setting/HeavyTail`）と `kernelFun`（`Setting/Circle`）の統合と
`Setting/Operators` への移動；Fubini 表示 `(K_\nu r)(x)=\int k_\nu(x,x')r(x')\,dP` の 3 重複（`HeavyTail/Resolvent`, `HeavyTail/RKHS`,
`ExplicitGeometry/Circle`）を `Basic/Operators` に一本化；`lem:singular-system` を `Basic/` へ。

非形式証明（原稿側、並行）：二重極限 $m^*_L\to u^\dagger_\infty$（`notes-15`）、次いで有界台解の稠密性（§11）、
erf の固有値の真の減衰指数。

### `sorry` で留める見込みの部分（Lean で引用できない、または Mathlib に基盤がない）

- SDE の強解・Yamada–Watanabe・Girsanov・Khasminskii（`thm:mfld-wellposed`, `lem:kl-girsanov`,
  `lem:fixed-flow-sde`, `lem:pathwise-gronwall`, `lem:particle-*`, `thm:finite-time-poc`,
  `cor:finite-time-poc`, `thm:reachability-fixed`, `cor:simultaneous-schedule`,
  `cor:order-of-limits-unconditional`）：Mathlib に確率積分がない。定義（`def:mfld`,
  `def:particle-system`, `def:sgld`, `def:mfld-solution`）は Fokker–Planck の弱形式
  （測度値曲線 $(\rho_t)$ が `hyp:W`(W1) の弱方程式を満たす）として `Setting/Dynamics` に置き、
  存在・一意性・energy identity は statement を書いて `sorry` にする。
- Fokker–Planck の古典解の正則性 `lem:density-regularity`。
- 引用定理 `thm:cited-nws`, `thm:cited-chizat`, `thm:cited-hrss`, `thm:cited-crw`, `thm:cited-swn`,
  `prop:bounded-hypotheses`, `thm:bounded-mfld`, `thm:bounded-finite-width`, `prop:bounded-structure`。
- Fournier–Guillin（`lem:iid-sampling`(4)）。

## 3B. 意図的に後回しにした `sorry`（4 宣言）

`SUMMARY.md` 冒頭の表が正本。Gaussian LSI（Gross）、MFLD の well-posedness（SDE）、Łojasiewicz（truncation 経路 ×2 は 2026-09-27 に削除）。
主鎖には依存しない。着手する場合の順序：Gaussian LSI（当初目標に関係）→ Łojasiewicz → SDE（Mathlib の発展待ち）。

## 3A. 枝刈り（形式化完了後）

形式化で不要と判明した原稿の理論は `ToDraft.md` の「枝刈り候補」表に集約する（trace class・スペクトル測度、
Prokhorov 経路と $I(\gamma,\nu)$、truncation 経路、有界振幅の引用経路、仮説 `hyp:HM2*` 等）。
実際の枝刈りは形式化が一通り完了しリファクタリング（定義の `Setting/` への移動、`ToMathlib/` への切り出し、
Comparator）が済んでから、原稿側で行う。

- [x] 各フェーズ終了時に枝刈り候補表を更新する。
- [x] リファクタリング後、候補表を原稿の編集計画（`../draft-BP/07continuous/plan.md`）に写す（2026-09-26）。
- [x] 原稿の枝刈り・追記を実施（2026-09-27；§11・§12 の扱いのみ未決）。Lean 側も truncation 経路と
      `lem:quadratic-functional-I` を削除、`ToMathlib/` へ切り出し。

## 4. 作業方法

- サブエージェントはファイル集合ごとに 1 体、同一ファイルに 2 体を当てない（`AGENTS.md`）。
  各エージェントには (i) 対象 statement の LaTeX（`sec-*.tex` の該当行）、(ii) 使う Mathlib 名、
  (iii) 本ファイルの命名規約、(iv) `lake env lean <file>` → `lake build <module>` の手順、
  (v) `@[blueprint]` の書き方（`AGENTS.md`）を渡す。
- 1 モジュールの目安：定義モジュールは 100–300 行、定理モジュールは 300–800 行。超えたら分割。
- 原稿の statement が Lean で偽・不完全なら Lean 側を直し `ToDraft.md` に記録する
  （`AGENTS.md` の Lean gotchas：非可積分関数の Bochner 積分は 0、`iSup` の非有界性、等）。
- 未実装・引用・未解決の部分は仮説にせず `sorry` にする。statement は必ず完成させ、
  `sorry` は証明の中だけに置く（定義に `sorry` を残さない）。各 `sorry` には
  `-- TODO(<label>): <理由>` を添える。
- 各フェーズ終了時に `SUMMARY.md` を更新し、`./script/generate.sh --no-pdf` で blueprint を確認。
- Comparator は Phase C 完了後に導入（`comparator/Challenge.lean` は `Setting/*` のみ import）。

## 5. リスクと判断点

- **極小点の存在**（`lem:minimizer`(2)）は Phase A では `sorry` のまま statement だけ書き、
  Phase D で証明する。`thm:m1` は `lem:minimizer`(2) の極小点 `ρ*` について述べる。
- **Rademacher 複雑度の具体評価**（`lem:tanh-complexity`）は擬次元・Haussler の被覆数・Dudley
  積分を要し、単独で大きい。M3 は $\mathfrak R_N(\Phi)$ を明示した形で先に閉じる。
- **LSI**（`lem:lsi`）は Mathlib に LSI の基盤がなく、Holley–Stroock・テンソル化・輸送の三点を
  自前で作る必要がある。Phase D の中で最も重い。
- **`condKernel` の可測性・standard Borel 条件**：$Z$ に `[StandardBorelSpace Z]` を要求する
  （$\mathbb R^{m+1}$ は満たす）。
- **原稿の未完成部分**（uniform-in-time propagation of chaos、(S∞)、population 零温度の有限原子性など）
  は形式化しない。原稿側の証明が進んだら本計画に追加する。
