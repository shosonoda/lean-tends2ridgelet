# 原稿への書き戻し（`../draft-BP/07continuous/`）

形式化の過程で見つかった、原稿に反映すべき修正・一般化・注意。確認済みのものに [x]。
未確認（形式化で検証予定）のものは [ ]。

## 2026-09-26：計画段階で見つかった一般化の候補

- [ ] **M1／M3／M4 の抽象化。** `thm:m1`, `lem:minimizer`, `thm:m3`, `thm:m4-energy` 等は、
  入力空間 $\mathcal X$ を任意の可測空間 + 確率測度 $P_X$、hidden 空間 $Z$ を任意の
  standard Borel 空間、feature を $|\varphi_z(x)|\le1$ の可測関数、参照測度 $\nu_0$ を任意の
  $\mathcal P(Z)$ の元として述べても成り立つ（Lebesgue 密度、$V$ の連続性、$\varphi$ の
  連続性・Lipschitz 性は使わない）。原稿では (A4) の $\nu_0=Z_0^{-1}e^{-V/\beta}dz$ を
  仮定しているが、§2–3, §5–6 の主張は $\nu_0$ だけで書けることを remark として追加できる。
  $V$ と $dz$ は §4（(A8)）、M1′、§9 でのみ本質的。
- [ ] **`thm:m1`(a) の「$\nu^*$ は連続正密度をもつ」**は、抽象設定では
  「$\nu^*\sim\nu_0$ で $d\nu^*/d\nu_0=\frac{Z_0}{Z_*}\exp(s^{*2}/(2\lambda\beta))\in[e^{-c},e^{c}]$」
  （(d) の両側評価）に置き換わる。連続性は $\varphi$ の連続性（(A3)）からの帰結として分離するのが自然。
- [ ] **`thm:m1`(b) の「$m_{\rho^*}(z)=-s^*(z)/\lambda$ for all $z$」**は、$m_{\rho^*}$ が
  $\nu^*$-a.e. にしか定義されないので、「連続版をとる」注記を statement に含めるか、
  a.e. 等式として述べるのが正確。
- [ ] **free energy の定数。** $\mathcal F=L+\beta\,\mathrm{KL}(\cdot\|\mu_U)-\beta\log Z_U$ の
  定数項は極小点・差に無関係で、抽象設定（$\nu_0$ のみ）では $Z_U$ 自体が定義されない。
  定数を落とした定義を採用する旨を `rem:domain` に加えると Lean との対応が明確になる。
- [ ] **`lem:minimizer`(2) の存在証明**は Donsker–Varadhan からの tightness と KL の弱 lsc を
  「standard」として引用している。形式化では両者を証明する（`ToMathlib/`）。証明が閉じたら
  原稿の status 表の「conditional」を「proved」に更新できる。

## 2026-09-26：Phase A（§2 の補題）で見つかった点

- [x] **`lem:operators`(4) の $\|R_{\lambda,\nu}f\|_{L^2(\nu)}\le\|f\|/(2\sqrt\lambda)$ と (5) はスペクトル測度なしで証明できる。**
  $g=(K+\lambda)^{-1}f$ に対し $\|f\|^2-4\lambda\langle Kg,g\rangle=\|(K-\lambda)g\|^2\ge0$
  （Lean: `four_mul_inner_kernelOp_le`）。原稿の証明（compact self-adjoint のスペクトル測度）は
  この 1 行に置き換えられ、$K$ の compact 性も trace class 性も不要になる。
- [x] **`lem:gibbs-variational` の $\mathrm{Ent}(\rho)$ と Mathlib の KL。** Lebesgue 測度 $\mu$ に対する
  Mathlib の `klDiv ρ μ` は $\mathrm{ofReal}(\int\log\frac{d\rho}{d\mu}d\rho+\mu(\Theta)-\rho(\Theta))$ で
  $\mathrm{Ent}(\rho)$ とは一致しない。Lean では $\mathrm{Ent}_\mu(\rho):=\int\log\frac{d\rho}{d\mu}\,d\rho$
  （σ-有限 $\mu$）で原稿どおりの恒等式を、確率測度 $\mu$ に対しては `klDiv` で chain rule
  $\mathrm{KL}(\rho\|\hat\mu_W)=\mathrm{KL}(\rho\|\mu)+\frac1\beta\int W d\rho+\log Z_W$ を証明した
  （`toReal_klDiv_gibbs_of_isProbabilityMeasure`）。原稿の「$\mathrm{Ent}(\rho)\in(-\infty,+\infty]$」は
  Lean では「$\log\frac{d\rho}{d\mu}$ が $\rho$-可積分か否か」に対応する。
- [x] **`lem:gibbs-variational` の最小性**は $\mathrm{Ent}(\rho)<\infty$（可積分性）を仮定して述べる必要がある
  （Bochner 積分の規約で非可積分なら $0$ になるため）。原稿では $+\infty$ の場合を含めて自明だが、
  statement にその旨を明記すると Lean と一致する。

## 2026-09-26：Phase A（M1、M1′、反例）で見つかった点

- [x] **`lem:minimizer`(3) の証明で KL の凸性を使う。** $\mathrm{KL}(\rho_\varepsilon\|\hat\mu)\le(1-\varepsilon)\mathrm{KL}(\rho^*\|\hat\mu)$
  は「convexity of KL」として一行で済ませているが、Mathlib にはなく自前で証明した
  （`toReal_klDiv_mixture_le`；$x\log x$ の凸性と Radon–Nikodym 微分の線形性）。原稿はそのままでよいが、
  ここで $\mathrm{KL}(\rho_\varepsilon\|\hat\mu)<\infty$ も同時に得ることを注記すると丁寧。
- [x] **`lem:minimizer`(3) の $\rho\ll\hat\mu$**：原稿は「$\hat\mu$ が正の密度をもつ」から導くが、抽象設定では
  $\mu_U\ll\hat\mu$（tilt は同値な測度を与える）から従う。密度の正値性・連続性は不要。
- [x] **`lem:minimizer`(1)** は $\rho,\rho'\in\mathcal D$ でなく $\int|a|\,d\rho,\int|a|\,d\rho'<\infty$ だけで成り立つ。
- [x] **`thm:m1`(e) の一意性**は「有界連続な解」でなく「有界可測な解」の中で成り立つ（より強い）。
- [x] **`thm:m1prime`, `lem:gradient`** は tanh に限らず、$z\mapsto\varphi_z(x)$ が各 $x$ で微分可能な任意の有界 feature
  （$Z$ はノルム空間、$V\in C^1$）で成り立つ。(A3) の解析性は (c) の収束にだけ必要。
- [x] **`thm:m1prime`(c) の有界性評価** $\frac\lambda{2M}\sum a_\ell^2+\frac1M\sum V(z_\ell)\le J_N(\theta_0)$ は $V\ge0$ を
  使わない（$V\ge0$ はコンパクト性にだけ必要）。
- [x] **`prop:no-regularization`(1) の $\sigma_{\min}$**：「$B$ の最小正固有値」の代わりに
  「$(\ker S_N)^\perp$ 上で $\sigma\|u\|^2\le\langle u,Bu\rangle$ となる $\sigma>0$」で述べれば固有値分解は不要
  （両者は同じ最良定数）。(2) の $\lambda\downarrow0$ は明示的に
  $\|\gamma_\lambda-S_N^\dagger y\|_M\le\lambda\|S_N^\dagger y\|_M/\sigma_{\min}$ と書ける。
- [x] **`prop:no-regularization`(3)** は i.i.d. でなく「平均 0、分散 $\tau^2$、無相関」で十分。
  「密度をもつ初期化なら $P_{\ker S_N}\gamma_0\ne0$ a.s.」は未形式化。

## 2026-09-26：Phase B（§5）で見つかった点

- [x] **`lem:uniform-deviation` に tanh の奇関数性は不要。** $\hat{\mathfrak R}_N(\mathcal H_B)=B\,\hat{\mathfrak R}_N(\Phi)$ は
  $\mathcal P_B\ni\delta_{(\pm B,z)}$ から従い（振幅の符号が対称性を担う）、$\varphi_{-z}=-\varphi_z$ は使わない。
  Lean では $\hat{\mathfrak R}_N(\Phi)$ を絶対値付きで定義し（FoML の規約）、対称な $\Phi$ では片側版と一致する
  ことを別補題にした（`featureRademacher_eq_oneSided`）。
- [x] **$\mathcal P_B$ の定義**に $\int|a|\,d\rho<\infty$（可積分性）を明記する（Bochner 積分の規約のため）。
- [x] **可測性の注意（uncountable class）**：$\sup_{\rho\in\mathcal P_B}$ を可算な部分クラス
  （可算稠密な $Z_0\subset Z$ 上の有理振幅の有限台測度）で置き換えられることを Maurey 型の標本化で証明した
  （`exists_mem_PB0_close`）。原稿の「measurability remark」はこの形で厳密化できる。仮定：$Z$ 可分・第一可算、
  $z\mapsto\varphi_z(x)$ 連続（tanh で成立）。
- [x] **`lem:empirical-gibbs`(d) の裾評価**は任意の有界可測な線形ポテンシャルの Gibbs 測度で成り立ち、
  定数 $B=Y_{\max}/\lambda+\sqrt{2\beta/(\pi\lambda)}$ は原稿どおり（$\bar\Phi(u)\le\frac12e^{-u^2/2}$ と
  部分モーメントの厳密値による）。
- [x] **`lem:GN`, `lem:HN`**：絶対値付きの一様偏差では union bound が不要で $\log(2/\delta)$ を $\log(1/\delta)$ に
  改善できる（Lean は原稿どおり $\log(2/\delta)$ で述べた）。
- [x] **`lem:risk-with-labels`**：分解 $\tilde L=L+\frac12\mathbb E(Y-f(X))^2$ には $|f|\le Y_{\max}$（有界性）と
  $\int|a|\,d\rho<\infty$ を使う。$f=\mathbb E[Y\mid X]$ は直交関係
  $\mathbb E[(Y-f(X))g(X)]=0$（有界可測 $g$）としてのみ使う。
- [x] **Pinsker の規約**：Lean の `tvDist` は $\sup_A|\rho(A)-\mu(A)|$（係数 $\frac12$ なし）で、
  $\|\rho-\mu\|_{TV}\le\sqrt{\mathrm{KL}/2}$ は原稿と同じ形になる。
- [x] **`thm:m3-double-prime` の定数**：$\|h\|_N+\sqrt{\beta\mathcal K_N}\le 9c_1\eta'$、$\|h\|\le6c_1\eta'$、$D_\varsigma\le10c_1^2\eta'$
  （原稿の 11, 7, 12）が同じ議論で得られる（`self_bounding_arith`）。**`cor:m3-convergence-prime`(c)**：
  $\sup_x|h(x)|\le D_\varsigma\le12c_1^2\eta'$（原稿の $23c_1^2\eta'$ より良い；$|h(x)|=|\int\varphi_z(x)\,d\Pi\varsigma|\le D_\varsigma$）。
- [x] **係数測度の TV ノルムの規約**：原稿は $\|\mu\|_{TV}:=\sup_A|\mu(A)|=\frac12|\mu|(\Theta)$ と書くが、両者が一致するのは
  $\mu(\Theta)=0$ のときだけで、$\Pi\rho_N^*-\Pi\rho^*$ には当てはまらない。`cor:m3-convergence`(d) の定数
  $\frac1{2\lambda}$, $\frac{Y_{\max}}\lambda$ は $\frac12|\mu|(Z)$ の規約で正しい（$\sup_A$ 規約なら (c) と同じ定数）。
  定義を $\frac12|\mu|$ に統一するのがよい。
- [x] **`thm:m3-double-prime`** は決定論的な statement（$G_N\le\eta'$, $H_N\le\eta''$, $c_1^2\eta''\le1/8$）にすると
  $\Omega_\delta$ の確率評価と分離できる。主定理は $|y_i|\le Y_{\max}$（標本上の有界性）を使わない（crude bound のみ）。
- [x] **$\Omega_\delta$ の可測性**：$e=y-F_{\rho^*}(x)$ が a.e. 有界のとき $G_N$ の事象は null-measurable にしかならない。
  $e$ を clip して処理した（`residualDev_ae_eq_clip`）。原稿の可測性の remark に加えるとよい。

## 2026-09-26：Phase C（§6）で見つかった点

- [x] **convention (eq:convention-V1) は抽象設定では自動。** 参照測度 $\nu_0$ を原始的対象にすると、
  $(\lambda,\beta)$ を動かしても $\nu_0$ は固定されたまま（$V=\beta V_1$ の議論は不要）。
- [x] **`lem:kl-gaussian-conditional`(3)** は $u'\in L^2(\nu')$ を要求しているが、証明で使うのは $u,u'\in L^2(\nu)$ だけ。
  statement の仮定を「$u,u'\in L^2(\nu)$」に弱められる。
- [x] **`thm:m4-energy`(a)** は極小性だけから従い、$\rho^*\in\mathcal D$ すら仮定に要らない（Lean では `hρ` 不使用）。
  第 3 の帰結 $\mathrm{KL}(\nu^*\|\nu_0)\le\frac\kappa2\|u_0^\dagger\|^2$ は data processing でなく chain rule (b) から出す。
- [x] **`lem:quadratic-functional-I`(2) の「$\gamma\not\ll\nu$ または $d\gamma/d\nu\notin L^2$ なら $I=+\infty$」**は
  Lean では「すべての $h\in L^2(\nu)$ について $\gamma\ne h\nu$ なら $I=\infty$」として述べた（同値）。(1)(2) には
  $Z$ が擬距離化可能（$C_b$ が $L^2(\nu)$ で稠密、$C_b$ が有限符号付き測度を決定する）が必要、(3) の lsc は無条件。
- [x] **`lem:amplitude-energy` の極小元** $\bar\rho$ は極分解 $\vartheta=d\gamma/d|\gamma|$ でなく Jordan 分解で
  $\bar\rho=c^{-1}(\gamma^+\otimes\delta_c+\gamma^-\otimes\delta_{-c})$ と書ける（同じ測度；Hahn 集合も Radon–Nikodym も不要）。
- [x] **`prop:tv-reduction`** の下限の等式と極小元の対応には $\lambda\ge0$ だけで十分（$f\in L^2$、$P_X$ の確率性は
  凸性の主張にのみ必要）。$Z=\emptyset$ を除外するために $\mathcal P(Z)\ne\emptyset$（任意の $\nu$）を仮定に置く。
- [x] **`thm:m3-double-prime` 等の助変数**は原稿どおり。**`lem:GN`/`lem:HN` の $\Omega_\delta$** は §5 参照。
- [x] **`thm:m4-weak`／`thm:m4-strong` の証明順序。** `thm:m4-strong`(a) は compact 性なしで直接証明できる：
  $u_0^\dagger\in\overline{\mathrm{ran}\,S^*_{\nu_0}}$ より、$u_0^\dagger\approx S^*g$ に対し
  $\langle m_n,S^*g\rangle_{\nu_0}=\langle S_{\nu_0}m_n,g\rangle\to\langle f,g\rangle=\langle u_0^\dagger,S^*g\rangle$
  （$S_{\nu_0}m_n\to f$ は `lem:density-transfer` と energy 比較から）、$m_n$ は $L^2(\nu_0)$ で有界なので
  $\langle m_n,u_0^\dagger\rangle\to\|u_0^\dagger\|^2$；$\limsup\|m_n\|_{\nu_0}\le\|u_0^\dagger\|$ と合わせて
  $\|m_n-u_0^\dagger\|\to0$。これにより `thm:m4-weak`(b) は `thm:m4-strong`(c) の帰結となり、
  Prokhorov・tightness・`lem:quadratic-functional-I` は不要になる（原稿の remark「第 2 の証明」が唯一の証明でよい）。
  $Z$ の位相は $C_b$ に対する statement にだけ必要で、$\varphi$ の $z$ 連続性も不要。
- [x] **`lem:density-transfer`(3)** は $|m||w-1|\le\varepsilon(T)|m|+(m^2/T)(w+1)$ の 1 つの点ごとの不等式
  （$\varepsilon(T)=(1-1/\tilde Z)+(e^{\kappa T^2/2}-1)$）と $\int_{|m|>T}|m|\le\frac1T\int m^2$ で閉じる。
- [x] **`thm:m4-strong`(c)／`thm:order-of-limits`** は有界連続 $g$ でなく有界可測 $g$ で成り立つ。

## 2026-09-26：Phase D — 原稿の未証明部分の非形式証明

- [ ] **static chaos（`rem:uniform-in-time-obstructions`(3) の static route）**：`../draft-BP/07continuous/notes-14-static-chaos.md`
  に非形式証明を書いた。厳密な分解 $\mathcal F^M(\mu)-M\mathcal F(\rho^*)=\beta\,\mathrm{KL}(\mu\|\rho^{*\otimes M})+\frac M2\int\|F_{\rho_\theta}-F_{\rho^*}\|^2d\mu$、
  $\beta\,\mathrm{KL}(\pi_M\|\rho^{*\otimes M})\le\frac12\int a^2d\rho^*$、検定関数評価 $O(M^{-1/2})$、固定 $M$ のエルゴード性 (E) の下で
  `hyp:HM2` の順序の第 3 段階。原稿 `sec-04`（新小節）・`sec-06`（`thm:order-of-limits`(3)）・status 表への反映が必要。
  Lean：`Dynamics/StaticChaos.lean`（形式化中）。
- [x] **`lem:minimizer`(2) の自己完結化**：`notes-01` §6。仮定「$Z$ Polish、$z\mapsto\varphi_z(x)$ 連続」を明記（(A3) で成立）。
  原稿の $\rho(A)\le[\mathrm{KL}+\log2]/\log(1+1/\mu(A))$ は $t\rho(A)\le\mathrm{KL}+\log(1+(e^t-1)\mu(A))$ の形にすると
  $\mu(A)=0$ の場合分けが不要。
- [x] **§4 の (W)** は「解の法則の曲線」の定義（`IsMFLDFlow`）として述べると、指数収束定理は
  「(W) を満たす任意の曲線 + 近接 Gibbs 測度の一様 LSI（KL 形）」の純粋な不等式になる。LSI の KL 形
  $\mathrm{KL}(\rho\|\mu)\le\frac1{2\alpha}I(\rho|\mu)$ を使う $g=\sqrt{d\rho/d\mu}$ への拡張には $\rho$ の $C^1$ 正密度と
  $\nabla\log p\in L^2(\rho)$ が必要で、`def:lsi` の「locally Lipschitz」より具体的に書くとよい。
- [x] **`cor:uniform-lsi`(b)**：定数 $-\beta\log Z_U$ を落とすと $c_{\mathcal F(\mu_U)}=\|f\|$ は $c_E=\sqrt{2E}$、$\mathcal F(\mu_U)=\frac12\|f\|^2$。
- [x] **`lem:lsi`(ii) の輸送**は $T_\rho$ の $C^\infty$ 微分同相性でなく Lipschitz 性だけで足りる（$s_\rho$ が Lipschitz なら
  $T_\rho^{-1}$ は Euclid 距離で $(1+\ell_\rho/\lambda)$-Lipschitz）；(iv) は feature の $z$-Lipschitz 定数 $L\ge0$ で述べる。
- [x] **§10 `lem:tikhonov-rate`** の $a=1/2$：$\|u_\lambda-u^\dagger\|\le\sqrt\lambda\|g\|/2$（原稿の $\lambda^{1/2}\|g_0\|$ より定数 $1/2$ だけ良い）。
  **`lem:weighted-normal-equation`** は Lean では (R) の下で述べた（原稿は (R) 不要と注記；下流はすべて (R) を仮定）。
  **`prop:finite-dim-sinf`** は有限原子性でなく強圧性 $\sigma_0\|h\|^2\le\langle K_{\nu_0}h,h\rangle$ だけで成り立つ。

- [x] **`lem:tanh-complexity`(a) $\mathrm{Pdim}(\Phi)\le m+1$** は原稿の線形従属論法で正しい（形式化済み）。(b) は Haussler 型の
  被覆数評価を Pollard の部分標本化で $\mathcal N(\varepsilon)\le(8/\varepsilon)^{6d}$ の形で証明し、$C_P\le69$、$C'_P\le101$
  （原稿の 43／63 は Haussler の鋭い定数 $e(d+1)(2e/\varepsilon)^d$ に基づく；どちらも絶対定数なので率は同じ）。
  原稿に「$|t_i|<1$ の場合分けで Anthony–Bartlett Thm 11.3 を適用する」と一文足すと形式化と一致する。
- [x] **`lem:tikhonov-rate`** の $\lambda^{\min(a,1)}\|g_0\|$ は $T_0$ のスペクトルが $[0,1]$ に入ること（$\|S_0\|\le1$）を使う；
  形式化でも同じ（定数は原稿どおり）。固有基底の存在には $L^2(\nu_0)$ の可分性（$Z$ 可算生成）が要る（原稿では暗黙）。
- [x] **`cor:joint-schedule-improved`(i)(ii)(iii)** は `thm:m3-double-prime` の $M_*$ を明示パラメータ $M_1$ にすると同一定理の
  instance になる（$M_1=B_\infty$、$c_u\lambda^{-1/2}$、$Y_{\max}/\lambda$）。Lean で (i)(ii) を原稿の定数・しきい値どおりに証明
  （`joint_schedule_improved_sinf'`, `_highTemp'`）。原稿では $M_*$ の依存が (iii) の直前で暗黙なので、`thm:m3-double-prime` を
  $M_*$ 付きで述べるとよい。
- [x] **`thm:order-of-limits`(3)** の $C^N_g$ は $\|f\|\to Y_{\max}$ で標本に依らない上界 `staticChaosConst` に置き換えられ、
  $M_0(\varepsilon)$ も標本に依らない。

### 追記（2026-09-26、tanh の smooth-bounded 性）

- `def:feature-smooth-bounded` の tanh instance（(A1)+(A3) ⇒ $\sup\|\nabla_z^n\varphi_z(x)\|\le\|\tanh^{(n)}\|_\infty(R_X^2+1)^{n/2}$）は
  Lean で証明済み（`tanhFeatureL2_smoothBounded`）。定数 $\sqrt{R_X^2+1}$ は $\Theta=\R^{m+1}$ を **Euclid 積**
  （$|(w,b)|^2=|w|^2+b^2$）と取ったときのもの（Lean では `WithLp 2 (ℝ^m × ℝ)`；Mathlib の直積は sup ノルムで、
  そこでの鋭い作用素ノルムは $|x|+1$）。原稿は $\R^{m+1}$ の Euclid ノルムを暗黙に使っているので、(A3) の直後に
  「$\R^m\times\R$ は Euclid ノルム $\sqrt{|w|^2+b^2}$ を持つ」と一言明記するとよい。
- $\tanh^{(n)}$ の有界性は $\tanh^{(n)}=p_n(\tanh)$（$p_0=X$, $p_{n+1}=p_n'(1-X^2)$）から従う；引用不要。

## 2026-09-27：Phase F（§11, §12）で見つかった点

- **`lem:range-sqrt`／`thm:order-of-limits-L`(b)** は固有展開なしで証明できる：$Q_\lambda(f)=\min_u[\lambda^{-1}\|Su-f\|^2+\|u\|^2]$
  から単調性、$\|u_{\lambda'}-u_\lambda\|^2\le Q_{\lambda'}-Q_\lambda$（$\lambda'\le\lambda$）から「$Q_\lambda$ 有界 ⇒ $u_\lambda$ は Cauchy ⇒
  極限 $u$ が $Su=f$」（弱コンパクト性不要）。原稿の証明を簡略化できる（Lean `representable_of_bddAbove_Qlam`）。
- `thm:order-of-limits-L`(a)、`thm:limit-ridgelet`(a) は作用素ノルム差 $\|K_\nu-K_{\nu'}\|$ の一般形で成り立つ；$\eps_L$ の評価は
  核の sup 差から（`norm_kernelOp_sub_le_of_kernel_le`）。
- `lem:bias-integral` は $s\coth s$ を $s=0$ で $1$ と定めれば場合分け不要（Lean `xcoth`）；全直線積分は原始関数
  $\log\cosh(b-u_2)-\log\cosh(b-u_1)$ で直接（置換不要）。`lem:normalizing-L` は $0<\alpha$, $1<L$ で成立（$\alpha<1$, $L\ge2$ は不要）。
- **`thm:sphere`(iii)(iv)（円周、Lean）**：$\mu_\ell^{-1}$ を使うので暗黙に (ii)（$\sigma$ 非多項式）を要する。無条件形は
  「$f\in\operatorname{ran}S\iff\sum\mu_\ell^{-1}\langle f,e_\ell\rangle^2<\infty$ かつ $\mu_\ell=0\Rightarrow\langle f,e_\ell\rangle=0$」（$\sigma_b=0$ の奇数の場合も含む）。
  (v) は $\sigma$ の Lipschitz 性を使わない（有界可測で十分）。`lem:singular-system`（任意の feature と $K_\nu$ の固有基底で
  $\operatorname{ran}S$ の特徴付け）は一般の Hilbert 空間の事実として独立に述べられる。
- **§11 の Lean 化で `sorry` のまま**：Mehler 公式・Hermite 展開（`lem:hermite-kernel`, `lem:erf-hermite`）と、それに依存する
  $\mu_\ell>0$、$\mu_\ell$ の級数表示・減衰（`prop:eigen-decay`）。Mathlib に Hermite の完全性・Mehler がないため
  `ToMathlib/HermiteExpansion` を整備中。
- **`thm:kernel-limit`（Lean）**：分解 `eq:kernel-difference` は $d\ne0$ で述べ、対角は別に $K^{(L)}(x,x)=1-1/L+T_5$ とする
  （$T_3(0)$ は極限として解釈されている）。$T_4$ の評価は $L^{-3-2\alpha}$ まで鋭くできる（原稿は $L^{-2-2\alpha}$；$C_\alpha$ は不変）。
  $x\coth x-1\le x^2/3$（Langevin 型不等式）で原稿の定数どおり。
- **`thm:limit-spectrum`（Lean）**：(ii) は $(-1,1)$ 上 $C^2$（$C^\infty[-1,1]$ は不要）；(iii) の exhaustion は連続な固有関数に対して
  （$L^2$ 固有関数は $Kg$ が Lipschitz なので自動的に連続）；ODE の一意性はエネルギー $h'^2+\varkappa^2h^2$ で初等的。
  $\mu_0<1$ はトレースを使わず $c_\alpha<(\varkappa_0^e)^2$ から直接。Weyl 型摂動 `thm:finite-L-window`(a) は min–max 値については
  初等的（`lem:ht-weyl`）；min–max 値 $=$ 固有値の同定（コンパクト自己共役作用素のスペクトル定理）と
  (v) $\sum\mu_k=1$（Hadamard 因数分解）が Mathlib になく `sorry`。
- **`thm:rkhs-H1`（Lean）**：$H^1(-1,1)$ を「絶対連続で $L^2$ 導関数をもつ」で定義すれば Sobolev 空間論なしに (i)(ii)(iii)(v) と
  `thm:range-K-limit`(i) が両向きに証明できる（`ker S_\varpi` の特徴付けは Lebesgue の微分定理）。(iv) の
  $\|f\|^2\le4\|f'\|^2_{L^2(dx)}+2c_0^2$ は定数 $1$ で成り立つ（$|f(x)-c_0|\le\frac12\int|f'|$）。
  $\operatorname{ran}(K^{(\infty)})^{1/2}=H^1$ は核作用素の平方根が Lean になく未形式化。
- **`lem:continuous-approximation`（§12）は $\nu_0$ を原始的対象とする定式化では不要**：Lean は $\nu_0^{(L)}$（有界台、連続密度なし）を
  そのまま参照測度に取り、`prop:energy-no-R`／`cor:L-uniform` を直接述べる。原稿も (A4) を $\nu_0\in\mathcal P(Z)$ にした今、
  $\tilde\nu_0^{(L)}$ への平滑化と $1/L$ の誤差項を削れる（枝刈り候補；動力学 §4 で potential form が要る場合のみ残す）。
- **`thm:limit-ridgelet`(b)（Lean）**：コンパクト性・固有展開なしで、$K^{(\infty)}$ の正値性・自己共役性・単射性だけから
  $(K+\lambda)^{-1}Kg\to g$（$\overline{\operatorname{ran}K}=L^2$）で証明できる。(c) の ray limit は全ての $t\in\R$ で
  $u^\dagger_\infty(w,wt)\to\operatorname{sgn}(w)(S^*_\varpi g)(t)$ の形で成立。`eq:R-H1` は「$\lambda\mapsto\lim_LQ^{(L)}_\lambda(f)$ が
  $(0,\infty)$ で有界 $\iff f\in H^1$」の形で述べると単調性から原稿の形と同値。
- **`prop:ht-H1`(b) の「hence」（§12、要修正）**：対称 KL $\to0$ には $\kappa_L(1+\delta_L/(2\lambda_L))^2\to0$ が要る。
  $\lambda_L\to0$, $\delta_L^2/\lambda_L\to0$, $\kappa_L\to0$ だけでは不足（$\delta_L/\lambda_L$ が有界、または $1/\beta_L\to0$ を追加）。
  Lean はこの仮定で述べた。
- **`prop:ht-H1`(a) の鋭い resolvent 評価**：$\|(K_\infty+\lambda)^{-1}f\|^2\le H_f/(4\lambda)$ は固有展開なしに、SOS 恒等式
  $(1+x)(t+\lambda)^2-4\lambda(t+s)=(t-\lambda)^2+xt(t+2\lambda)$ と $\sup_{s>0}Q^\infty_s(f)\le H_f$ から従う（Lean `lem:ht-sharp-resolvent`）。
- **`thm:ht-double-limit`（Lean）**：一般の $\nu_0$ と一般の $K_\infty=K_{\Phi',\nu'}$ で証明済み（(R)・(S∞) 不要）；
  $L^2(\nu_0)$ の率は二乗評価に $e^{1/2}$（ノルムで $e^{1/4}$ と同値）。
- **`thm:sphere`(ii)（Lean）**：「$\sigma$ が多項式でない」は a.e. の意味（$\sigma\ne p$ a.e.）で述べる必要がある（$L^2$ の議論では
  pointwise の非多項式性から結論は出ない）。`lem:hermite-kernel` は Mehler の核公式なしに、前活性化の組の法則が
  `corrGaussian` であること（特性関数）と Hermite 展開の Parseval から従う。`prop:eigen-decay`：erf は
  $\mu_\ell\le\frac{2}{\pi(1-q)}q^{|\ell|}$（$q=2s^2/(1+2s^2)$、中心二項係数の評価）；tanh は Gaussian 部分積分の反復
  $a_{n+m}(f)^2\le a_n(f^{(m)})^2/(n+1)^m$ で $\mu_\ell\le\|\tanh^{(m)}\|^2/(|\ell|-m+1)^m$。arcsine 核（`lem:erf-hermite`(2)）は
  $\arcsin$ の Taylor 級数が Mathlib になく未形式化。

## 枝刈り候補（形式化で不要と判明した理論；形式化完了・リファクタリング後に原稿へ反映）

> **2026-09-27 に原稿へ反映済み**（`../draft-BP/07continuous/plan.md` §8、コミット参照）。§11・§12 の扱いのみ未決。
> 上の各フェーズの「追加が必要なもの」も同日に TeX へ反映済み（`plan.md` §8 の一覧 1–10）。

当初目標「有限ニューラルネットが連続 ridgelet 変換へ収束する条件の解明」（M1→M3→M4、有限幅は §4）に対し、
Lean 版では使わずに済んだ道具・命題。原稿から削るか remark に格下げする候補。**実際の枝刈りは形式化が一通り完了し、
リファクタリングが済んでから行う。**

| 原稿の箇所 | 不要になった理由 | 処置の案 |
|---|---|---|
| `lem:operators`(3) の trace class 性、(4)(5) のスペクトル測度による証明、`rem:canonical-ghosts` の trace class 議論 | $\|R_{\lambda,\nu}f\|\le\|f\|/(2\sqrt\lambda)$ と収縮性は $\|(K-\lambda)g\|^2\ge0$ の 1 行で出る（`four_mul_inner_kernelOp_le`）。compact 性は M1–M4 で不要 | (3) は HS 性のみ残す；Ghosts 幾何の remark は縮約 |
| `thm:m1`(a) の「連続正密度」、(A4) の Lebesgue 密度、(eq:convention-V1) | 参照測度 $\nu_0\in\mathcal P(Z)$ を原始的対象にすれば $V$・Lebesgue 測度・convention は §4/§9/M1′ でのみ必要 | §2–3, §5–6 を $\nu_0$ で書き、$V$ は §4 で導入 |
| `lem:quadratic-functional-I`、`thm:m4-weak` の Prokhorov/tightness 経路、`lem:density-transfer`(2) の一部 | `thm:m4-strong` は $u_0^\dagger\in\overline{\mathrm{ran}\,S^*}$ から直接出る（compact 性不要）；`thm:m4-weak`(b) はその帰結 | `thm:m4-weak` を `thm:m4-strong` の系にし、$I(\gamma,\nu)$ を削除 |
| `thm:m3-prime`、`lem:truncation-A`、`prop:crude-linearization`（truncation 経路） | 係数測度経路 `thm:m3-double-prime` が同じ帰結を $\log N$ なしで与える | 削除または remark |
| `cor:m3-convergence`（$N^{-1/4}$） | `cor:m3-convergence-prime`（$N^{-1/2}$）が上位 | 削除、または `thm:m3` の直後に簡易版として一文 |
| `lem:uniform-deviation` の tanh の奇関数性（`ψ_σ(−z)=−ψ_σ(z)`） | $\mathcal P_B\ni\delta_{(\pm B,z)}$ で対称性は振幅の符号が担う | 該当文を削除 |
| `lem:minimizer`(3) の「$\hat\mu$ の密度が正なので $\rho\ll\hat\mu$」 | tilt は同値な測度を与える（$\mu_U\ll\hat\mu$）ので正値性の議論不要 | 一文に置換 |
| `lem:kl-gaussian-conditional`(3) の仮定 $u'\in L^2(\nu')$ | 使わない | 削除 |
| §4 の有界振幅の節（`prop:bounded-hypotheses`, `thm:bounded-mfld`, `prop:bounded-structure`, `thm:bounded-finite-width`）と引用定理 `thm:cited-*` の全文 | 非有界振幅で (W)（`thm:energy-identity`）と static chaos が証明され、有界振幅の「引用で成立」経路は当初目標に不要 | 引用定理は名前と仮定の不成立の一文に縮約、有界振幅は remark |
| `hyp:HM2`, `hyp:HM2prime`（仮説） | 両順序とも証明済み（`thm:reachability-fixed`, `thm:static-chaos-order`） | 仮説環境を撤去し `thm:order-of-limits`(3) を無条件（(E) の下）に書き直す |
| `lem:lsi`(ii) の $C^\infty$ 微分同相・Jacobian の議論 | Lipschitz 輸送で十分 | 簡略化 |
| §4 の `lem:iid-sampling`(4)（Fournier–Guillin の Wasserstein 率） | 極限順序定理は検定関数評価で足りる | remark 化 |
| `lem:weighted-normal-equation` の「(R) 不要」の注記 | 下流はすべて (R) を仮定 | 注記削除（任意） |
| §11・§12（明示的 geometry、重い裾） | 当初目標の「条件の解明」には (R) と source condition の例として §11 の球面の場合が 1 例あれば足りる可能性 | 論文の焦点次第；別稿への分離も候補 |

判断が要るもの：§9（零温度極限・疎性）は「連続 ridgelet に収束**しない**条件」（$\kappa\to\infty$）を与えるので目標に含まれる。
- [x] **`lem:lsi`(iv)・`cor:uniform-lsi`** は $S^*r\in C^1(Z)$（$r\in L^2$）を仮定して述べると輸送が固有 $C^1$ 写像で済む
  （(A1)(A3) の下で積分記号下の微分から従う；Lean `Feature.SmoothBounded.contDiff_analysis`）。純 Lipschitz 版の輸送は
  検定関数の mollification を要するので避けた。
- [x] **`def:lsi` の KL 形への拡張**（$g=\sqrt{d\rho/d\mu}$）は有限次元で述べる（無限次元では $C^1_c$ 検定関数の LSI が空虚）。
  必要な正則性は「$C^1$ 正密度、$\nabla\log p\in L^2(\rho)$」。
- [ ] **Gaussian LSI（Gross）** は未形式化（Mathlib に半群理論も CLT 経由の two-point 論法もない）。原稿は引用のままでよい。
