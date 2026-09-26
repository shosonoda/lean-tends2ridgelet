# 進捗ログ

> **未解決の `sorry`（4 宣言、意図的に後回し）**：Gaussian LSI ×2、SDE の well-posedness、Łojasiewicz（truncation 経路 ×2 は 2026-09-27 に削除）。
> 正本は `SUMMARY.md` 冒頭の表。主定理の鎖には依存しない（Comparator 48 定理で検証済み）。

日付付きの作業ログ。「何をしたか・何が分かったか・次に何をするか」を記録する。
計画は `PLAN.md`、形式化の現状は `SUMMARY.md`、原稿への書き戻しは `ToDraft.md`。

## 2026-09-26：計画の作成

**したこと**

- テンプレート（`init.sh --name LeanTends2Ridgelet --lean v4.34.0`）の状態を確認：
  Mathlib v4.34.0（`5ed2965`）のキャッシュ取得済み、`Defs.lean`/`Basic.lean` はサンプル。
- 原稿 `../draft-BP/07continuous/`（`main.tex`、`sec-01`〜`sec-12`、約 12,000 行）と
  `plan.md`、`AGENTS.md` §7A を読み、theorem 環境と `\label` を全数抽出（約 110 件）。
  各節末の「Assumptions used and status」表から証明済み／引用／条件付き／未解決を把握。
- 依存ライブラリを調査：`lean-ridgelet-dev`（Lean v4.32.0、55k 行）、`lean-operator-ridgelet`
  （v4.32.0、72k 行、FoML=lean-rademacher と LeanArchitect に依存）。どちらも v4.34.0 の
  branch はなく、本プロジェクトから `require` はしない（PLAN §1 決定 7）。
- Mathlib v4.34.0 の道具を確認：`InformationTheory.klDiv`（`ℝ≥0∞` 値、chain rule
  `klDiv_compProd_eq_add`、data processing）、`gaussianReal`（mgf、moments）、
  `Measure.condKernel`（standard Borel）、`withDensityᵥ`／`VectorMeasure.map`、
  `IsCoercive.continuousLinearEquivOfBilin`（Lax–Milgram）、Prokhorov／tightness／Portmanteau、
  Krein–Milman、`cfc`。**ない**もの：Donsker–Varadhan、Pinsker、LSI（Holley–Stroock）、
  Łojasiewicz、確率積分・SDE、Sion の minimax、Γ-収束、Gegenbauer／Funk–Hecke。
- `PLAN.md`（定義対応表、モジュール構成、Phase 0–F）、`SUMMARY.md`、`ToDraft.md` を作成。

**分かったこと**

- 原稿の核は `thm:m1`（Gibbs 極小点の構造）で、M3・M4・§9・§10 はすべて M1 の恒等式の上に載る。
  Phase A（§2–3）を最優先にするのが自然。
- M1／M3／M4 は「$\nu_0\in\mathcal P(Z)$ を原始的対象とする抽象設定」で成り立つ
  （Lebesgue 密度・$V$ の連続性は不要）。この一般化を Lean 側の定式化に採用し、`ToDraft.md` に記録。
- §4（動力学）の大半は SDE・Girsanov・Fokker–Planck の正則性に依存し、Lean で引用できない。
  形式化できるのは LSI 補題（重い）、entropy sandwich、Hyp W + 一様 LSI からの Grönwall、
  有限粒子系の不変測度の構造に限る。

**次にすること**

1. Phase 0：`Setting/*` の定義モジュール（Feature, Tanh, Measures, Operators, FreeEnergy,
   FiniteWidth）をサブエージェントで作成し、ビルドを通す。サンプルの `Defs.lean`/`Basic.lean` を置換。
2. `blueprint/src/content.tex` と `macros/common.tex` を原稿の章立て・マクロに合わせる。
3. `ToMathlib/`：Donsker–Varadhan、Gaussian の指数二次モーメント、平方完成による Gaussian 分解。
4. Phase A：`lem:moment` → `lem:operators` → `lem:gibbs-variational` → `lem:minimizer`(1)(3)(4)(5)
   → `thm:m1` → `thm:m1prime`(a)(a′)(b) → `prop:no-regularization`。

## 2026-09-26（続き）：toolchain の v4.32.0 への変更と依存ライブラリの追加

**したこと**

- ユーザーが `init.sh --lean v4.32.0` で toolchain を Lean v4.32.0 に下げた（Mathlib `81a5d257`、
  LeanArchitect `3810ba48`）。これは `lean-operator-ridgelet` の pin と一致する。
- `lakefile.toml` に `lean-operator-ridgelet`（`subDir = "OperatorRidgelet"`, `rev = "main"`）を
  追加。推移的に FoML（lean-rademacher `f509f2b3`）が入る。`lean-ridgelet-dev` は
  vendored `LeanRidgelet` とモジュール名が衝突するので require せず、必要な補題は `ToRidgelet/` に移植。
- 方針変更（ユーザー指示）：引用定理・未解決部分は仮説の構造体にせず、statement を書いて
  証明を `sorry` にする。`PLAN.md` §1 決定 6–7、§4、`AGENTS.md`、`SUMMARY.md` を更新。

- `lake build FoML OperatorRidgelet`：ローカル clone の build を種にして 2 分 47 秒で完了（4156 jobs）。
  `import OperatorRidgelet`, `import FoML`, `import LeanRidgelet.Activation.Tanh` の smoke test 成功。

## 2026-09-26（続き）：Phase 0 完了

**したこと**

- サブエージェント A：`Setting/{Feature,Tanh,Measures,Operators,FreeEnergy,FiniteWidth}`（720 行、20 ノード）。
  `synthesis` の有界性 $\|S_\nu\|\le1$（`lem:operators`(1)）まで証明。テンプレートの `Defs`/`Basic` を削除し、
  root、`blueprint/src/content.tex`（章 Setting）、`macros/common.tex`、`comparator/` を更新。
- サブエージェント B：`ToMathlib/{DonskerVaradhan,GaussianMoments,GaussianCompleteSquare}`（390 行、11 ノード）。
- `lake build`（8677 jobs）、`lake build :blueprint` 成功。`sorry` は `comparator/Challenge.lean` のみ。
  `#print axioms` は標準 3 公理のみ。

**分かったこと**

- `condMeanAmp` は `Measure.condKernel` の対象が $\mathbb R$（standard Borel）なので `Z` に standard Borel を
  要求しない（`[IsFiniteMeasure ρ]` のみ）。
- `empKernel` の線形性には積分の加法性が必要で `[IsFiniteMeasure ν]` を付けた（原稿の $\nu$ は確率測度）。
- Mathlib v4.32.0 に `Continuous Real.tanh` がない（`Setting/Tanh` で証明；ToMathlib 候補）。

## 2026-09-26（続き）：Phase A 完了（§2 の補題、M1、M1′、正則化なしの反例）

**したこと**（サブエージェント 4 体、ファイル集合ごとに 1 体）

- `Basic/Moment`, `Basic/GibbsVariational`（`lem:moment`, `lem:gibbs-variational`）：`sorry` なし。
- `Basic/Operators`（`lem:operators`(2)–(5)）：`sorry` なし。$\|R_{\lambda,\nu}f\|\le\|f\|/(2\sqrt\lambda)$ を
  スペクトル測度なしで証明（`ToDraft.md`）。
- `Basic/Minimizer`, `Structure/GibbsMinimizer`（`lem:minimizer`, `thm:m1`）：`sorry` は存在定理のみ。
  KL の混合に沿った凸性を自前で証明（`toReal_klDiv_mixture_le`）。
- `Structure/GradientFlow`, `Structure/NoRegularization`（`lem:gradient`, `thm:m1prime`, `prop:no-regularization`,
  `cor:necessity-amplitude`）：`sorry` は `thm:m1prime`(c)（Łojasiewicz）のみ。
- `lake build`（8684 jobs）、`lake build :blueprint` 成功。161 ノード、5722 行。主定理の `#print axioms` は
  標準 3 公理のみ（`krr_of_isMinimizer`, `eq_gibbs_of_isMinimizer`, `stationary_residual_eq`, `necessity_amplitude`）。

**分かったこと**

- `thm:m1` の証明で最も重かったのは KL の凸性（Mathlib にない）と Gibbs 測度の disintegration
  （`Measure.condKernel` の一意性 `eq_condKernel_of_measure_eq_compProd` で処理）。
- 定理モジュール内に置かれた定義（`residualLp`, `ampKernel`, `residual`, `particleResolvent`, `IsGradientFlow`,
  `pseudoInverse`, `ridgeSolution`, `IsFixedFeatureFlow`, `particleInner`, `fixedFeatureAdjoint`）は Comparator の
  challenge から参照できないので、Phase C 終了時に `Setting/` へ移す。
- `Setting/` へ移すべき補題：`isFiniteMeasure_particleMeasure`, `integral_particleMeasure`,
  `coeffMeasure_particleMeasure_apply`（GradientFlow 内）；`ToMathlib/` 候補：`toReal_klDiv_mixture_le`,
  `gaussianReal_withDensity_exp_neg_mul`, 線形 ODE の閉形式 3 補題、`differentiable_tanh`、
  `lintegral_ofReal_le_of_klDiv_ne_top`。

## 2026-09-26（続き）：Phase B 完了（§5 標本数しきい値）

**したこと**（サブエージェント 5 体、2 波）

- `Setting/Sample`（親が作成）：標本点を index 空間 `Fin N` とみなす経験 feature `Feature.sample` により、
  経験問題を §2–3 の母集団問題の instance にする仕組み。
- 第 1 波：`ToMathlib/Pinsker`（TV 距離と Pinsker、`sorry` なし；data processing を指示関数に沿って自前証明）、
  `SampleThreshold/EmpiricalGibbs`（`lem:empirical-gibbs`, `lem:quadratic-expansion`、`sorry` なし、裾評価の定数は原稿どおり）、
  `Setting/Rademacher` + `SampleThreshold/UniformDeviation`（FoML を利用；可算部分クラスへの還元を Maurey 標本化で証明；
  `lem:uniform-deviation`, `lem:GN`, `lem:HN`、`sorry` なし）、`SampleThreshold/Complexity`（`lem:tanh-complexity` は `sorry`）。
- 第 2 波：`SampleThreshold/Main`（`thm:m3`, `cor:m3-threshold`, `cor:m3-convergence`、`sorry` なし）、
  `SampleThreshold/Linearization`（`thm:m3-double-prime`, `cor:m3-convergence-prime`、`sorry` なし；truncation 経路
  `lem:truncation-A`, `thm:m3-prime` は `sorry`）。
- `lake build`（8715 jobs）、`lake build :blueprint` 成功。339 ノード、13622 行。`sorry` は 6 宣言（`SUMMARY.md`）。

**分かったこと**

- FoML の symmetrization は可算 index を要求する。$\mathcal P_B$ 上の sup は「可算稠密 $Z_0$ 上の有理振幅の有限台測度」
  で近似でき（`exists_mem_PB0_close`）、$Z$ 可分・$\varphi$ 連続で閉じる。
- Rademacher 複雑度の具体評価（擬次元経路）は FoML にも Mathlib にもない。`thm:m3` は評価を仮定 `hRad` に取る形で閉じた。
- 定数：`thm:m3-double-prime` の 11, 7, 12 は 9, 6, 10 に、`cor:m3-convergence-prime`(c) の 23 は 12 に改善できる（`ToDraft.md`）。
- 重複：`Main` と `Linearization` に同内容の一般補題（`tvDist_map_le`、`empNorm` の対称性など）が別名で入っている。
  `ToMathlib/Pinsker` へ統合する（整理項目）。`Main` の設定仮定は `Prop` 構造体 `PopulationMinimizer`／`EmpiricalMinimizers`
  に束ねてある（引用結果の隠蔽ではなく可読性のため；要すれば展開する）。

## 2026-09-26（続き）：Phase C 完了（§6 正則化極限）と整理

**したこと**（サブエージェント 6 体、2 波）

- 親：`ToMathlib/SignedMeasureIntegral`（符号付き測度の積分、`massNorm`）、`Setting/SignedSynthesis`（$S\gamma$）。
- 第 1 波：`RegularizationLimit/{Representer,Energy}`（`lem:minimum-norm-representer`, `lem:kl-gaussian-conditional`,
  `thm:m4-energy`、`sorry` なし）、`ToMathlib/QuadraticFunctional`（`lem:quadratic-functional-I`、Riesz 表現込みで `sorry` なし）、
  `RegularizationLimit/TVReduction`（`lem:amplitude-energy`, `prop:tv-reduction`、到達も証明）、
  `ToFoML/` の切り出し（`IsSeparableClass` による可算条件の緩和）と §5 の重複補題の統合（`ToMathlib/Pinsker` へ）。
- 第 2 波：`RegularizationLimit/{Convergence,OrderOfLimits}`（`lem:density-transfer`, `thm:m4-strong`, `thm:m4-weak`,
  `cor:m4-little-o`, `thm:order-of-limits`(1)(2)、`sorry` なし）。
- `lake build`（8726 jobs）、`lake build :blueprint` 成功。441 ノード、18455 行。`sorry` は変わらず 6 宣言。

**分かったこと**

- `thm:m4-strong` は compact 性なしで証明できる：$u_0^\dagger\in\overline{\mathrm{ran}\,S^*_{\nu_0}}$ から
  $\langle m_n,u_0^\dagger\rangle\to\|u_0^\dagger\|^2$ が出て、ノルムの上極限評価と合わせて強収束。原稿の
  「thm:m4-strong(c) は thm:m4-weak(b) の第 2 の証明」が唯一の証明になり、Prokhorov も $I(\gamma,\nu)$ も要らない
  （`ToDraft.md`）。`QuadraticFunctional` は完成しているが本筋では未使用。
- Mathlib v4.32.0 には `klDiv` の `Measure.map swap` 不変性がなく、Gauss 条件付き測度の KL は明示密度で計算した。
- 残る整理：`TVReduction`／`OrderOfLimits` 内の「ToMathlib へ移す」印付き補題を `ToMathlib/SignedMeasureIntegral` へ統合；
  定理モジュール内の定義（`residualLp`, `meanAmpLp`, `IsGradientFlow`, `pseudoInverse` …）を `Setting/` へ移して
  Comparator の challenge を書く。

## 2026-09-26（続き）：Phase D（存在、動力学の非確率的部分、static chaos、§10）と原稿の非形式証明

**したこと**（サブエージェント 5 体 + 原稿反映 1 体）

- ユーザー指示：Comparator は後回し、Phase D を先に、原稿の未証明部分の非形式証明も当初目標の範囲で進める。
  `PopulationMinimizer` 等の設定仮定の `Prop` 構造体は可読性のため維持（述語より良い）。FoML の可算 index 条件は
  `ToFoML/` の `IsSeparableClass` で緩和済み。
- **原稿の未証明部分**：`rem:uniform-in-time-obstructions`(3) の static route を `../draft-BP/07continuous/notes-14-static-chaos.md`
  で閉じた（厳密な分解 $\mathcal F^M(\mu)-M\mathcal F(\rho^*)=\beta\mathrm{KL}(\mu\|\rho^{*\otimes M})+\frac M2\int\|F_{\rho_\theta}-F_{\rho^*}\|^2d\mu$、
  $\beta\mathrm{KL}(\pi_M\|\rho^{*\otimes M})\le\frac12\int a^2d\rho^*$、検定関数 $O(M^{-1/2})$、固定 $M$ のエルゴード性 (E) の下で
  `hyp:HM2` の順序の第 3 段階）。`notes-01` §6 に `lem:minimizer`(2) の自己完結な証明（DV の sup 公式）。
  両方 Lean で `sorry` なしに検証（`Dynamics/StaticChaos`, `Basic/Existence`）。原稿 `sec-04`/`sec-06` への英語反映はサブエージェントが作業中。
- Lean：`Basic/Existence`（存在、`sorry` 解消）、`Dynamics/{EntropySandwich,LSI,Convergence}`（`lem:entropy-sandwich`、
  `thm:mfld-convergence`（流れ + KL 形 LSI の下）、`lem:lsi` の分解・shear 輸送；引用事実 6 件と well-posedness は `sorry`）、
  `Dynamics/StaticChaos` + `ToMathlib/KLProduct`（`sorry` なし；KL の超加法性も証明）、`Rates/{Tikhonov,Main}`（§10、`sorry` なし、
  $a\in\{1/2,1\}$）。重複 `klDiv_map_measurableEquiv` を `ToMathlib/KLProduct` に統一。
- `lake build`（8739 jobs）、`lake build :blueprint` 成功。582 ノード、24963 行。`sorry` は 12 宣言（内訳は `SUMMARY.md`）。

**分かったこと**

- Mathlib v4.32.0 には実 Hilbert 空間上の作用素の連続関数計算がなく、$T_0^a$ は定義できない（$a\in\{1/2,1\}$ で代替）。
- Mathlib の `ℝ × Z` は sup ノルムで内積空間でない；Euclid 構造は `WithLp 2 (ℝ × Z)` 経由。
- static chaos の系 14.3（周辺の KL）には $Z$ の standard Borel 性が要る（disintegration）；他は不要。
- 残る `sorry`：Łojasiewicz、擬次元、truncation 経路 ×2、LSI の引用事実 ×5、LSI の拡張、SDE の well-posedness。

- 原稿反映：`sec-04` 新小節 `subsec:static-chaos`（定理 `thm:static-chaos-identity`, `thm:static-chaos`, `cor:static-chaos-marginal`,
  `prop:static-chaos-test-function`, 仮定 (E) `ass:ergodic`, `thm:static-chaos-order`）、`sec-06` `cor:order-of-limits-static`、
  remark・status 表・abstract・introduction を更新、`extra.bib` に `MeynTweedie1993`。PDF ビルド確認、draft-BP にコミット。

## 2026-09-26（続き）：枝刈り候補の記録、一般 $a$ の source condition、極限順序 (3)、joint schedule、擬次元

**したこと**（サブエージェント 3 体）

- ユーザー指示：不要と判明した理論の枝刈り候補を `ToDraft.md`／`PLAN.md` に記録（実行は形式化完了・リファクタリング後）。
  Hayata-Yamasaki-Group の 3 repo（Lean v4.29.0-rc、複素 Hilbert 空間の CFC）は実 $L^2$ には直接使えないと判断し、
  lean-operator-ridgelet の固有基底で $T_0^a$ を定義（`ToOperatorRidgelet/SpectralPower`, `Rates/SourcePower`；`sorry` なし、
  原稿の定数どおり）。
- `RegularizationLimit/OrderOfLimitsStage3`（`thm:order-of-limits`(3)、`cor:order-of-limits-static`、標本に依らない $M_0$）、
  `Rates/JointSchedule`（`thm:joint-schedule`(i)(ii) は原稿の定数、`cor:joint-schedule-improved` は (iii) 形）：`sorry` なし。
- `lem:tanh-complexity`：擬次元 $\le m+1$ を原稿の線形従属論法で証明（Radon 不要）、Sauer–Shelah（Mathlib）+ Dudley（FoML）で
  $18\sqrt{(m+1)\log(N+1)/N}$ を証明。$\log$ なしの原稿版は Haussler の被覆数評価 1 つに還元（`HausslerCovering` を仮定した版は証明済み）。
- `lake build`（8755 jobs）、blueprint 成功。640 ノード、28509 行。`sorry` は 12 宣言（内訳は `SUMMARY.md`；うち Haussler 2、
  truncation 経路 2、Łojasiewicz 1、LSI 引用 6、SDE 1）。

**分かったこと**

- 原稿の $\mathrm{Pdim}(\Phi)\le m+1$ は正しい（$s$ の係数が固定 $-1$ なので半空間の VC $m+2$ より 1 小さい）。
- `cor:joint-schedule-improved`(i)(ii) を Lean で得るには `Linearization.lean` の $c_1$ を $M_*$ 一般（$B_\infty$ や
  $c_u\lambda^{-1/2}$）でパラメータ化する必要がある（現状は $M_*=Y_{\max}/\lambda$ 固定 → (iii) 形）。
- $T_0$ の固有基底には $L^2(\nu_0)$ の可分性（$Z$ 可算生成）が要る。

## 2026-09-26（続き）：リファクタリングと Haussler の被覆数評価

**したこと**（サブエージェント 6 体：リファクタリング 4 体 + Haussler + LSI）

- 全定義を `Setting/*` に移動（新モジュール `Lp`, `FixedFeature`, `SampleThreshold`, `RegularizationLimit`, `SourcePower`）、
  名前・statement・ラベルは不変。符号付き測度の補題を `ToMathlib/SignedMeasureIntegral` に統合。`Linearization` に
  $M_*$ 一般化版（`cOne'`, `m3_double_prime'`, `m3_double_prime_rate'`）を追加。親が import 辺を整理（`Setting → Structure`
  の辺を解消；残る唯一の定理モジュール辺は `Setting/Lp → Basic/Operators`）。
- **Haussler の被覆数評価**（`ToFoML/HausslerCovering`）：Pollard の部分標本化（確率論的手法を `Fintype` の数え上げで）により
  $\mathcal N(\varepsilon,F,L^2(P_N))\le(8/\varepsilon)^{6d}$（$N$ に依らない）。これで `lem:tanh-complexity`(b)、`lem:psi-complexity`
  の `sorry` が解消（$C_P\le69$）。
- `lake build`（8762 jobs）、blueprint 成功。669 ノード、30263 行。`sorry` は 10 宣言。

## 2026-09-26（続き）：Comparator、LSI の引用事実、joint schedule (i)(ii)

**したこと**（サブエージェント 4 体）

- **Comparator**：`../comparator-tools/` を用意し、48 定理の challenge／solution で `Your solution is okay!`。
  challenge の閉包の定理モジュールは `Basic/Operators`（`Setting/Lp` 経由）と上流向けモジュールのみ。
  発見：`autoImplicit` が単一ギリシャ文字を束縛するため challenge で `π` が変数化した（`Real.pi` で回避、
  `set_option autoImplicit false`）。ライブラリ側も `autoImplicit = false` を検討。
- **LSI の引用事実**（`ToMathlib/LogSobolev/`）：entropy 汎関数と変分公式、Holley–Stroock（定数 $e^{-\mathrm{osc}}$）、
  固有 $C^1$ 写像による輸送、テンソル化（entropy の劣加法性）、KL 形への拡張（cutoff）をすべて `sorry` なしで証明。
  `Dynamics/LSI` に統合（(iv) は $S^*r\in C^1$ を仮定；`Feature.SmoothBounded` から積分記号下の微分で証明）。
  残る `sorry` は Gaussian LSI（Gross）のみ。KL 形の拡張には有限次元（`ProperSpace`）が必要（無限次元では
  `SatisfiesLSI` が空虚）。
- `cor:joint-schedule-improved`(i)(ii) を原稿の定数・しきい値どおりに証明。
- `lake build`（8767 jobs）、blueprint 成功。684 ノード、31847 行。**`sorry` は 6 宣言**：Łojasiewicz、truncation 経路 ×2、
  Gaussian LSI ×2、SDE の well-posedness。

**次にすること**

1. 残る `sorry`：Gaussian LSI（Bakry–Émery か two-point + CLT）、Łojasiewicz、SDE（当初目標には Gaussian LSI のみ関係）。
2. 枝刈り候補表を原稿の編集計画へ；原稿の status 表を Lean の状態に合わせて更新。
3. `lakefile.toml` の `autoImplicit = false` 化、`Feature.SmoothBounded (tanhFeature m)` の証明、公開準備
   （`README.public.md`、`./script/generate.sh`）。

## 2026-09-26（続き）：後回し sorry の明記、autoImplicit、tanh の smooth-bounded、公開準備

**したこと**（サブエージェント 3 体 + 親）

- 残る 6 `sorry` を `SUMMARY.md` 冒頭の表（正本）、`PLAN.md` §3B、`PROGRESS.md` 冒頭に明記（埋没防止）。
- `lakefile.toml` に `autoImplicit = false`：ライブラリは無変更でビルド（8767 jobs）。
- **`Dynamics/TanhSmoothBounded`**：`lem:tanh-smooth-bounded`（(A1)+(A3) ⇒ `Feature.SmoothBounded`、定数
  $\|\tanh^{(n)}\|_\infty(R_X^2+1)^{n/2}$）と `lem:tanh-gradient-bound`（$\sqrt{R_X^2+1}$）。`Feature.SmoothBounded` は内積空間 $Z$ を
  要求し、Mathlib の直積 $\mathbb R^m\times\mathbb R$ は sup ノルムなので、Euclid 積 `WithLp 2` 上の `tanhFeatureL2`（`Feature.comap`）で述べ、
  入力は `Feature.restrict` で $|x|\le R$ に制限（定義 3 つは `Setting/Feature`, `Setting/Tanh` に配置）。$\tanh^{(n)}=p_n(\tanh)$ で有界性。
- **Comparator** を 51 定理に拡張（`cor:joint-schedule-improved`(i)(ii)、`lem:tanh-smooth-bounded`）：`Your solution is okay!`
  （コミット `e7ada0a`）。`comparator/README.md`, `home_page/comparator.html` を更新。
- **公開準備**：`README.public.md`（説明、状態表 21 行、逸脱 12 項目、6 `sorry` の表、依存関係）と `home_page/index.html` を記入。
  残る placeholder は公開リポジトリ名と arXiv 番号のみ（`./script/init.sh --public-repo`, `--arxiv`）。
  `SUMMARY.md` の古い記述（存在定理・`lem:tanh-complexity`・joint schedule (i)(ii)・LSI）を同期。
- **原稿**（`../draft-BP` `7658ca7`）：`07continuous/plan.md` §8（枝刈り候補の編集計画、ラベル検証済み）、§9（Lean の状態）、
  §4 チェックリスト同期；`lem:minimizer`(2) の自己完結な存在証明を `sec-02` に反映（新補題 `lem:kl-tight-lsc`）；
  `sec-03/05/07` の「存在は仮定」の記述を更新；`06journal/progress.md` §9。PDF ビルド成功。
- `lake build`（8768 jobs）、blueprint 成功。689 ノード、32173 行、68 モジュール。`sorry` は 6 宣言（不変）。
- **公開サイトの通し生成**（`./script/generate.sh`、PDF 込み、2026-09-27）：初回は PDF が失敗。原因と対処：
  (1) `common.tex` に `\calE \calH \calJ \calK` が未定義；(2) unicode-math でマクロ直付けのアクセント・添字
  （`\tilde\calF`, `_\calM`）が失敗 → マクロ本体を `{...}` で包む；(3) `Dynamics/StaticChaos.lean` と
  `Setting/SampleThreshold.lean` の docstring で `\rho \theta \beta \frac \ref` がスクリプトのエスケープ処理で
  制御文字化していた（58 箇所、復元）；(4) 証明スケッチ（Lean docstring）中の `^`・`_`・Unicode 記号（≤ ∫ ∑ …）
  → `print.tex` で `^`/`_` を active 化、`newunicodechar` を `\AtBeginDocument` で宣言（大型演算子は `\Umathchar`）；
  (5) `x'^2` は `x'{}^2` に（12 箇所）；(6) 見出しの数式を `\texorpdfstring` で保護；(7) `latexmkrc` を
  `nonstopmode -halt-on-error` に（対話プロンプトで停止していた）。`site/`（index, comparator, blueprint web, PDF 83 頁）
  生成成功、`checkdecls` 成功。教訓は `AGENTS.md` に追記。

**次にすること**

1. `./script/generate.sh`（PDF 込み）で `site/` を生成し、公開リポジトリ名・arXiv 番号が決まり次第 `init.sh` → `publish-*.sh`。
2. 残る `sorry`（後回し）：Gaussian LSI → Łojasiewicz → SDE。
3. 原稿：`plan.md` §8 の「追加すべき事項」10 件（TV 規約の修正 `sec-05` l.546 を含む）を TeX に反映；枝刈りはリファクタリング後。

## 2026-09-27：原稿への追記・枝刈り、Lean のリファクタリング

**したこと**（サブエージェント 5 体 + 親）

- **原稿**（`../draft-BP` `4551bc8`）：`plan.md` §8 の枝刈り表と追記一覧 1–10 をすべて TeX に反映。
  - 追記：$\nu_0\in\mathcal P(Z)$ を原始的対象に（$V$・Lebesgue は potential form として §4/§9 で）；`thm:m1`(a)(b)(e) の
    a.e.／有界可測表現；`lem:gibbs-variational` の $\mathrm{Ent}<\infty$、`lem:minimizer`(1) の可積分性；`thm:m3-double-prime` の
    $M_*$ パラメータ化と定数 9, 6, 10（81、9/2；`cor:m3-convergence-prime` は 10/λ, 10, 5）；`lem:risk-with-labels`；
    $\Omega_\delta$ の可測性（clipping、可算部分クラス）；TV 規約 $\tfrac12|\mu|$ の統一；`lem:lsi` の $S^*r\in C^1$ 版
    （新 `lem:analysis-contdiff`）と KL 形 LSI の有限次元条件；$L^2(\nu_0)$ の可分性と $a=1/2$ の定数；`lem:tanh-complexity`(b) の定数。
  - 枝刈り：truncation 経路（`thm:m3-prime`, `lem:truncation-A`, `prop:crude-linearization`）、`lem:quadratic-functional-I` と
    Prokhorov 経路（`thm:m4-strong` は $\overline{\mathrm{ran}\,S^*}$ から直接、`thm:m4-weak` はその系；§9 が使う事実は
    `lem:cb-determines-signed` として残す）、`hyp:HM2`/`hyp:HM2prime`（`thm:order-of-limits`(3) は (E) の下で無条件、(3′) は
    `thm:reachability-fixed`）、§4 の有界振幅の節と引用定理 `thm:cited-*`（remark に縮約）、`lem:operators`(3)–(5) の trace
    class・スペクトル測度の議論、tanh の奇関数性、`lem:kl-gaussian-conditional`(3) の仮定、`lem:iid-sampling`(4)（remark）。
    §11・§12 は未決。全体ビルド成功（170 頁、未定義参照なし）。
- **Lean のリファクタリング**（`5eea994`, `eab1c80`）：
  - truncation 経路を削除（`sorry` 2 件消滅 → **残る `sorry` は 4 宣言**）、`Setting/SampleThreshold` の `ampTV`, `truncLambda` も削除；
    `Linearization.lean`（2005 行）を `Linearization`（1346 行）と `LinearizationRate`（550 行）に分割。
  - `ToMathlib/` へ切り出し：`Tanh`（連続性・微分・高階微分の有界性、`Real.*`）、`IteratedFDerivComp`（合成 $f\circ L$ の高階微分の評価）、
    `KLMixture`（混合に沿った凸性、KL ≤ χ²）、`GaussianTail`（裾・部分モーメント）、`LinearODE`（線形 ODE の閉形式、離散 Grönwall）；
    `GaussianCompleteSquare`, `DonskerVaradhan`, `Pinsker` を拡張。`ToMathlib/QuadraticFunctional` は削除。
  - `thm:m3-double-prime`, `cor:m3-convergence-prime` の statement を鋭い定数（9, 6, 10, 81, 9/2；10, 10, 5）に変更、Comparator の
    challenge も追随。`lake build`（8773 jobs）、blueprint、Comparator（51 定理、`Your solution is okay!`）成功。
    676 ノード、31788 行、73 モジュール。

**次にすること**

1. §11・§12 の扱い（論文の焦点；別稿分離）の判断。
2. 残る `sorry`（4 件、後回し）：Gaussian LSI → Łojasiewicz → SDE。
3. 公開（リポジトリ名・arXiv 番号が決まり次第 `init.sh` → `generate.sh` → `publish-*.sh`）。

## 2026-09-27：Phase F — §11・§12 の形式化と非形式証明（並行）

**したこと**（サブエージェント 14 体 + 親；コミット `d002116`〜`8abc7ca`、原稿 `a6eef26`, `e052400`, `243a8fe`）

- **§12（重い裾）を Lean 化**（`Setting/{HeavyTail,Resolvent,SobolevInterval}`, `HeavyTail/{BiasIntegral,KernelLimit,Resolvent,EnergyNoR,
  DoubleLimit,Spectrum,RKHS,OrderOfLimitsL}`）：`lem:bias-integral`〜`thm:kernel-limit`（原稿の定数どおり）、`lem:range-sqrt`・
  `thm:order-of-limits-L`・`thm:limit-ridgelet`（スペクトル理論・弱コンパクト性なし）、`prop:energy-no-R`・`cor:L-uniform`、
  `thm:rkhs-H1`（$H^1$ を絶対連続 + $L^2$ 導関数で自前定義）・`thm:range-K-limit`(i)、`thm:limit-spectrum`（固有対・ODE・exhaustion・順序）、
  `cor:two-sided`、`thm:finite-L-window`(b)。`sorry` はトレース恒等式（Hadamard）と min–max＝固有値の同定（スペクトル定理）の 2 件。
- **新結果：二重極限の収束**（原稿 `notes-15`、`thm:ht-double-limit`）を非形式証明で閉じ、同日に Lean 化（`HeavyTail/DoubleLimit`、`sorry` なし）：
  一般の $\nu_0$ で成り立つ比較不等式 `lem:ht-master`（$L^2(\nu^*)$ での比較、sup ノルム不要）と Pythagoras 恒等式 `lem:ht-pythagoras`
  から、$f\in\operatorname{ran}K^{(\infty)}$ に対し $m^*_L\to u^\dagger_\infty$（率 $O(L^{-\min(1,2\alpha)/2})+O(\kappa^{1/4})$）。Lean 化で
  `prop:ht-H1`(b) の仮定不足（$\kappa_L(1+\delta_L/(2\lambda_L))^2\to0$ が要る）を発見し原稿を修正。副産物：(SC$_{1/2}$) の下で (S∞) なしの
  率 $O(\kappa^{1/4})+O(\sqrt\lambda)$。
- **§11（円周の場合）を Lean 化**（`Setting/Circle`, `ExplicitGeometry/{CircleHermite,Circle}`）：Mathlib の `AddCircle` Fourier 級数で
  `thm:sphere`(i)–(v)（回転不変性による zonal 性、三角関数系の Hilbert 基底、singular system、(R)・$u_0^\dagger$・source condition の
  Fourier 係数表示、一般 $a$ は spectral power の固有基底独立性を証明して閉じた）。`lem:hermite-kernel` は Mehler 公式なしに
  `ToMathlib/HermiteExpansion`（Hermite 多項式の $L^2(\gamma)$ 完全性を特性関数で証明、相関 Gaussian、Mehler 型恒等式）から。
  `lem:erf-hermite`(1)、`prop:eigen-decay`（erf 幾何減衰、tanh 超多項式減衰）証明済み。`sorry` は arcsine 核の閉形式 1 件。
- **非形式証明（§11）**：erf・Gaussian 隠れ法則の固有値の厳密な減衰 $\mu_\ell\sim C_m\ell^{-(m+1)/2}e^{-\eta\ell}$、
  $\eta=2\,\mathrm{arsinh}(1/(2\sigma_w))$（`notes-16`、`thm:eigen-exact-erf`、`lem:dimension-walk`、`cor:R-erf-strip`）。(R) は幅 $\eta/2$ の帯での
  正則性。続報（原稿 `071ad0e`）：奇数 $m$ も同法則（`lem:m3-exact`）；**tanh は $\log\mu_\ell=-c^*\ell^{2/3}+O(\log\ell)$、
  $c^*=\frac32(\pi/\sigma_w)^{2/3}$**（`thm:tanh-hermite`, `thm:eigen-tanh`；原稿の $e^{-c\sqrt\ell}$ 予想は誤りと判明）、(R) は Gevrey-3/2 条件
  （`cor:R-tanh-gevrey`）。
- **Comparator** を 116 定理に拡張（§12 の 38 件、§11 円周の 27 件）、`Your solution is okay!`（`817f3a4`）。定義を `Setting/HeavyTail` へ移動、Fubini 表示を一本化。
- **原稿へのフィードバック**（`ToDraft.md` Phase F 節）：`lem:range-sqrt` の初等的証明、`lem:continuous-approximation` 不要（$\nu_0$ 原始）、
  `thm:sphere`(ii) の a.e. 非多項式性、`thm:kernel-limit` の $d\ne0$ と $T_4$ の鋭い評価、`thm:rkhs-H1`(iv) の定数 1、`prop:ht-H1`(a) の SOS 証明。
- `lake build`（8792 jobs）、blueprint（8908 jobs）、PDF 成功。919 ノード、44312 行、88 モジュール。**`sorry` は 7 宣言**（主鎖 4 + Phase F 3）。

**次にすること**

1. §11 の残り：`prop:dictionary`（lean-operator-ridgelet の tempered 再構成と接続）、`lem:tanh-fourier`・`prop:tanh-nonadmissible`、
   `lem:dimension-walk`（初等的、Lean 化候補）、`thm:eigen-exact-erf`（複素解析、後回し）。円周の `thm:sphere` を Comparator へ。
2. §12 の残り：`prop:fourier-reading`、`thm:finite-L-window`(c)（Jackson）、(a) のスペクトル定理、(v) の Hadamard。
3. 非形式：tanh の固有値の多項式前因子、$f\in H^1\setminus\operatorname{ran}K^{(\infty)}$ の固定 $\beta$ での振幅収束。Lean 化候補：`lem:dimension-walk`、`thm:tanh-hermite`。
4. 公開：`./script/generate.sh` → `publish-code.sh` / `publish-page.sh`（リポジトリ名・arXiv は設定済み）。

