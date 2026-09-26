# Shallow Learning Tends to Ridgelet Transform

<p align="center"><a href="https://github.com/shosonoda/lean-tends2ridgelet/actions/workflows/ci.yml"><img alt="CI" src="https://img.shields.io/github/actions/workflow/status/shosonoda/lean-tends2ridgelet/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="https://lean-lang.org/"><img alt="Lean v4.32.0" src="https://img.shields.io/badge/Lean-v4.32.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/leanprover-community/mathlib4/tree/v4.32.0"><img alt="Mathlib v4.32.0" src="https://img.shields.io/badge/Mathlib-v4.32.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/hanwenzhu/LeanArchitect/tree/v4.32.0"><img alt="LeanArchitect v4.32.0" src="https://img.shields.io/badge/LeanArchitect-v4.32.0-0f4c81.svg?style=flat-square"></a> <a href="https://arxiv.org/abs/1805.07517"><img alt="arXiv 1805.07517" src="https://img.shields.io/badge/arXiv-1805.07517-b31b1b.svg?style=flat-square"></a> <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg?style=flat-square"></a></p>

LeanTends2Ridgelet is a **Lean 4** formalization of the paper *Shallow Learning Tends to Ridgelet Transform*
([arXiv:1805.07517](https://arxiv.org/abs/1805.07517)) by Sho Sonoda. The paper asks when a finite
shallow neural network trained by regularized learning (weight decay plus entropic regularization,
i.e. the Gibbs minimizer of the free energy $\mathcal F(\rho)=L(\rho)+\beta\,\mathrm{KL}(\rho\|\mu_U)$,
reached by mean-field Langevin dynamics) converges to the continuous ridgelet transform of the target
function $f$. Its results are: the **structure theorem M1** (the unique minimizer $\rho^*$ is a Gibbs
measure whose conditional mean amplitude $m_{\rho^*}$ is the regularized ridgelet transform
$R_{\lambda,\nu^*}f$ with respect to the learned hidden marginal $\nu^*$, and whose realization is the
kernel ridge regression $K_{\nu^*}(K_{\nu^*}+\lambda)^{-1}f$); the **dynamics** (exponential
convergence of mean-field Langevin dynamics under a uniform log-Sobolev inequality, and *static chaos*
of the finite-particle Gibbs measure); the **sample-size threshold M3** (the empirical Gibbs minimizer
is close to the population one once the sample size $N$ exceeds an explicit threshold, by a uniform
deviation bound with Rademacher complexities, with $N^{-1/2}$ rates); the **regularization limit M4**
(as $\lambda\to0$ and $\kappa=\lambda/\beta\to0$ the learned amplitude converges to the canonical
ridgelet transform $S^\dagger f$, and the limits $N\to\infty$, $t\to\infty$, $\lambda\to0$ can be
taken in stages); **convergence rates** under source conditions with joint schedules of $N$ and
$(\lambda,\beta)$ (Section 10); and the **zero-temperature limit** with its sparsity (Section 9).

The formalization covers Sections 2, 3, 5, 6, 10 and 12 of the paper, the part of Section 4 that does not
rest on stochastic calculus (entropy sandwich, log-Sobolev inequalities, the Grönwall argument of the
mean-field Langevin convergence, static chaos), the circle case of Section 11 (zonal kernel, trigonometric
eigenbasis, Hermite expansion of the kernel, eigenvalue decay), and two results the manuscript had left
open (static chaos; convergence in the double limit $L\to\infty$, $\lambda\to0$ for the heavy-tailed hidden
law); Section 9, the homogeneous-geometry part of Section 11 and the SDE parts of Section 4 (propagation
of chaos) are not formalized. It is built on **Mathlib** and on
[lean-operator-ridgelet](https://github.com/shosonoda/lean-operator-ridgelet), which vendors a subset of
[lean-ridgelet](https://github.com/shosonoda/lean-ridgelet-dev) and, transitively,
[FoML / lean-rademacher](https://github.com/auto-res/lean-rademacher) (Rademacher complexity,
symmetrization, McDiarmid, Dudley). The library has 44,312 lines of Lean in 88 modules and 919
blueprint nodes.

**Start with the [Blueprint](https://shosonoda.github.io/lean-tends2ridgelet/blueprint/).**
It is a mathematical guide with definitions, theorem statements, proofs and links to the Lean
code; the [dependency graph](https://shosonoda.github.io/lean-tends2ridgelet/blueprint/dep_graph_document.html)
shows what depends on what, and a [PDF version](https://shosonoda.github.io/lean-tends2ridgelet/blueprint.pdf)
is available. The [Comparator certificate](https://shosonoda.github.io/lean-tends2ridgelet/comparator.html)
records the latest machine check that the paper's theorems are proved from the standard axioms only.

## What is formalized

Every statement in the table below is proved in Lean, except where the status column says
otherwise. The main theorems, namely `lem:moment`, `lem:gibbs-variational`, `lem:minimizer`
(existence, uniqueness, Gibbs form, strong convexity), the structure theorem `thm:m1` (a)–(d) and
the stationary points `thm:m1prime` (a), (a′), (b), `prop:no-regularization` and
`cor:necessity-amplitude`, the sample-size threshold `lem:uniform-deviation`, `thm:m3`,
`cor:m3-threshold`, `cor:m3-convergence`, `thm:m3-double-prime`, `cor:m3-convergence-prime` and
`lem:tanh-complexity`, the regularization limit `thm:m4-energy`, `thm:m4-strong`, `thm:m4-weak`,
`cor:m4-little-o`, `thm:order-of-limits` (1)–(3) and `prop:tv-reduction`, the dynamics
`lem:entropy-sandwich`, `thm:mfld-convergence` (in its conditional form, with a uniform log-Sobolev
inequality as hypothesis) and the static-chaos theorems, and the rates `thm:m4-rate`, `cor:rate-sinf`,
`cor:rate-high-temperature` and `thm:joint-schedule` (i), (ii), depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. This is checked with `#print axioms` and,
independently, by [Comparator](#comparator-certificate) on 116 theorem statements
(`Your solution is okay!`, 2026-09-26).

The library is **not `sorry`-free**: exactly seven declarations contain `sorry`. They are cited or
auxiliary facts that were deliberately left open (each is a complete statement with `sorry` only in the proof), and
the main chain M1 → M3 → M4, the static chaos and the rates of Section 10 do not depend on them.

| Declaration | Paper | Content | Missing ingredient |
| --- | --- | --- | --- |
| `satisfiesLSI_gaussianReal`, `satisfiesLSI_gaussianHidden` (`Dynamics/LSI`) | `lem:lsi` (iii), fact (F1) | The log-Sobolev inequality of a Gaussian measure (Gross) | Bakry–Émery (Ornstein–Uhlenbeck semigroup) or a two-point inequality plus the central limit theorem; not in Mathlib. The only `sorry` that matters for the original goal (the LSI constant of `cor:mfld-unconditional`) |
| `exists_isMFLDFlow` (`Dynamics/Convergence`) | `thm:mfld-wellposed`, `thm:energy-identity` | Well-posedness of the mean-field Langevin dynamics under (A9) and its energy identity | Strong solutions of SDEs, Girsanov, parabolic regularity; not in Mathlib |
| `hasSum_mu`, `minmaxEigen_kernelOp_eq_mu` (`HeavyTail/Spectrum`) | `thm:limit-spectrum` (v), `thm:finite-L-window` (a) | The trace identity $\sum_k\mu_k=1$ and the identification of the min-max values with the eigenvalues of $K^{(\infty)}$ | Hadamard factorization; the spectral theorem for compact self-adjoint operators (not in Mathlib) |
| `zonalKernel_erf` (`ExplicitGeometry/Circle`) | `lem:erf-hermite` (2) | The arcsine closed form of the erf kernel | The Taylor series of $\arcsin$ (not in Mathlib); the eigenvalue decay is proved without it |
| `gradientFlow_convergence` (`Structure/GradientFlow`) | `thm:m1prime` (c) | Convergence of the gradient flow of the analytic finite-width objective | The Łojasiewicz inequality; not in Mathlib (boundedness and monotonicity along the flow are proved) |

`cor:mfld-unconditional` (`mfld_unconditional`) and `cor:uniform-lsi` (`satisfiesLSIParam_proximalGibbs`)
are proved from these statements and therefore inherit their `sorry`s.

| Paper | Content | Lean modules (`LeanTends2Ridgelet/`) | Status |
| --- | --- | --- | --- |
| Sec. 2 | Setting: feature maps, particle measures, realization, hidden marginal, conditional mean amplitude, coefficient measure, synthesis/analysis operators, kernel operator and resolvent, regularized ridgelet transform, free energy, Gibbs measures, finite width, samples, Rademacher complexities, dynamics, particle systems, rates | `Setting/*` (17 modules) | definitions |
| Sec. 2, `lem:moment`, `lem:operators` (1)–(5), `lem:gibbs-variational` | Second-moment bound from the KL divergence; $\Vert S_\nu\Vert\le1$, the adjoint, positivity of $K_\nu$, the resolvent bounds, the push-through identity, the Tikhonov minimizer; the Gibbs variational principle | `Basic/Moment`, `Setting/Operators`, `Basic/Operators`, `Basic/GibbsVariational` | proved (the trace-class part of `lem:operators` is omitted) |
| Sec. 2, `lem:minimizer` (1)–(4) | Expansion and convexity of the risk, existence and uniqueness of the free-energy minimizer, its Gibbs form and the converse, strong convexity | `Basic/Minimizer`, `Basic/Existence` (with `ToMathlib/KLTight`, `ToMathlib/KLLowerSemicontinuous`) | proved; (5), the empirical version, is not stated separately |
| Sec. 3, `thm:m1` (a)–(e) | Structure of the Gibbs minimizer: disintegration, $\nu^*\propto e^{s^{*2}/(2\lambda\beta)}\nu_0$, $m_{\rho^*}=-s^*/\lambda=R_{\lambda,\nu^*}f$, kernel ridge regression, bounds, moments, density ratio, uniqueness of the self-consistent solution | `Structure/GibbsMinimizer` | proved |
| Sec. 3, `lem:gradient`, `thm:m1prime` | Gradient of the finite-width objective; stationary points of gradient flow with weight decay (a), (a′), (b); convergence of the flow (c) | `Structure/GradientFlow` | proved except (c) (`sorry`, Łojasiewicz) |
| Sec. 3, `prop:no-regularization`, `cor:necessity-amplitude` | Fixed-feature flows without regularization converge to the pseudo-inverse solution; necessity of amplitude regularization | `Structure/NoRegularization` | proved |
| Sec. 4, `lem:entropy-sandwich`, `thm:mfld-convergence` | Entropy sandwich; exponential convergence of the free energy, the KL divergence and the realization along a mean-field Langevin flow satisfying `hyp:W` and a uniform LSI | `Dynamics/EntropySandwich`, `Dynamics/Convergence` | proved (discrete Grönwall) |
| Sec. 4, `lem:lsi`, `cor:uniform-lsi` | Decomposition and shear transport of the proximal Gibbs measure, Holley–Stroock, tensorization, $C^1$ transport, KL form, uniform LSI constant | `Dynamics/LSI`, `ToMathlib/LogSobolev/*` | proved except the Gaussian LSI (Gross), `sorry` |
| Sec. 4, `thm:mfld-wellposed`, `thm:energy-identity`, `cor:mfld-unconditional` | Well-posedness of the mean-field Langevin dynamics under (A9) and the unconditional convergence | `Dynamics/Convergence` | stated; `sorry` (stochastic calculus) |
| Sec. 4, static chaos (`thm:static-chaos`, `cor:static-chaos-test-function`, `thm:static-chaos-order`) | The finite-particle Gibbs measure $\pi_M$ is $O(1/M)$-close in KL to $\rho^{*\otimes M}$ (a result the manuscript had left open) | `Dynamics/StaticChaos` | proved |
| Sec. 5, `lem:empirical-gibbs`, `lem:quadratic-expansion`, `lem:uniform-deviation`, `lem:GN`, `lem:HN` | Structure of the empirical Gibbs minimizer; uniform deviation tail bounds by symmetrization and McDiarmid | `SampleThreshold/EmpiricalGibbs`, `SampleThreshold/UniformDeviation` | proved |
| Sec. 5, `lem:tanh-complexity`, `lem:psi-complexity` | Pseudo-dimension $\le m+1$ of the tanh feature class; Rademacher bounds $C\sqrt{(m+1)/N}$ with Haussler's covering bound (and a $\sqrt{\log(N+1)}$ version by Sauer–Shelah and Dudley) | `SampleThreshold/Complexity`, `SampleThreshold/TanhHaussler`, `ToFoML/*`, `ToMathlib/HalfspaceVC` | proved (constants $C_P\le69$, $C'_P\le101$ instead of the paper's $43$, $63$) |
| Sec. 5, `thm:m3`, `cor:m3-threshold`, `cor:m3-convergence` | Sample-size threshold: KL and $L^2$ closeness of the empirical and the population Gibbs minimizers | `SampleThreshold/Main` | proved (the Rademacher bound is an explicit hypothesis) |
| Sec. 5, `lem:symmetric-identity`, `lem:linearization`, `lem:coefficient-tv`, `thm:m3-double-prime`, `cor:m3-convergence-prime` | $N^{-1/2}$ rates through the coefficient measure (the truncation route of the manuscript was pruned: the coefficient-measure route supersedes it) | `SampleThreshold/Linearization` | proved (constants sharper than the paper's); truncation route `sorry` |
| Sec. 6, `ass:representability`, `lem:minimum-norm-representer`, `lem:kl-gaussian-conditional`, `thm:m4-energy` | Canonical ridgelet transform as the minimum-norm representer; energy comparison, Pythagoras and normalizing identities | `RegularizationLimit/Representer`, `RegularizationLimit/Energy` | proved |
| Sec. 6, `lem:density-transfer`, `thm:m4-strong`, `thm:m4-weak`, `cor:m4-little-o` | Convergence of the learned amplitude to the canonical ridgelet transform in $L^2(\nu_0)$, in total variation and weakly, as $\lambda\to0$, $\kappa\to0$ | `RegularizationLimit/Convergence` | proved (without Prokhorov or tightness) |
| Sec. 6, `thm:order-of-limits` (1)–(3), `cor:order-of-limits-static`, `lem:amplitude-energy`, `prop:tv-reduction` | The order of the limits $N\to\infty$, $t\to\infty$, $\lambda\to0$ (stage (3) through static chaos and the ergodicity hypothesis (E)); reduction of the zero-temperature energy to a TV-penalized problem | `RegularizationLimit/OrderOfLimits`, `RegularizationLimit/OrderOfLimitsStage3`, `RegularizationLimit/TVReduction` | proved; (3′) (reachability through the SDE) not formalized |
| Sec. 10, `lem:weighted-normal-equation`, `lem:weight-deviation`, `lem:sqrt-lambda-sup`, `lem:tikhonov-rate`, `thm:m4-rate`, `cor:rate-sinf`, `cor:rate-high-temperature`, `prop:finite-dim-sinf` | Convergence rates of the regularization limit under source conditions $(\mathrm{SC}_a)$, for $a\in\{1/2,1\}$ and for general $a>0$ through the spectral power $T_0^a$ | `Rates/Tikhonov`, `Rates/Main`, `Rates/SourcePower`, `ToOperatorRidgelet/SpectralPower` | proved (general $a$ assumes $Z$ countably generated) |
| Sec. 5/10, `thm:joint-schedule` (i), (ii), `cor:joint-schedule-improved` (i)–(iii) | Joint schedules of $N$ and $(\lambda_N,\beta_N)$ with explicit rates $N^{-a/(4(a+2))}$, $N^{-a/(2(a+2))}$, $N^{-a/(2a+5)}$, $N^{-a/(2(a+3))}$ | `Rates/JointSchedule` | proved (with the paper's constants) |
| Sec. 11 (circle), `thm:sphere` (i)–(v), `lem:hermite-kernel`, `lem:erf-hermite` (1), `prop:eigen-decay` | Inputs uniform on the circle, Gaussian hidden law: the kernel is zonal and diagonalized by the trigonometric system; representability, the canonical ridgelet transform and the source conditions in terms of Fourier coefficients; the Hermite expansion of the kernel (via correlated Gaussians, without Mehler's formula), positivity of the eigenvalues, geometric (erf) and superpolynomial (tanh) decay | `Setting/Circle`, `ExplicitGeometry/{CircleHermite,Circle}`, `ToMathlib/HermiteExpansion` | proved except the arcsine closed form |
| Sec. 12, `lem:bias-integral`, `lem:bias-truncation`, `prop:kernel-decomposition`, `thm:kernel-limit` | The truncated heavy-tailed hidden law $\nu_0^{(L)}$ and the uniform convergence of its kernel to the sign-network kernel $1-c_\alpha\lvert x-x'\rvert$ at rate $L^{-\min(1,2\alpha)}$ with the paper's constant | `Setting/HeavyTail`, `HeavyTail/{BiasIntegral,KernelLimit}` | proved |
| Sec. 12, `lem:range-sqrt`, `thm:order-of-limits-L`, `thm:limit-ridgelet`, `prop:energy-no-R`, `cor:L-uniform` | Resolvent perturbation, the quadratic form $Q_\lambda(f)$ and its limits, the iterated limit characterizing $H^1$, the limiting regularized and canonical ridgelet transforms, energy comparison without (R) and $L$-uniform bounds for $H^1$ targets | `Setting/Resolvent`, `HeavyTail/{Resolvent,EnergyNoR,OrderOfLimitsL}` | proved |
| Sec. 12, `thm:rkhs-H1`, `thm:range-K-limit` (i), `thm:limit-spectrum`, `cor:two-sided`, `thm:finite-L-window` (b) | The reproducing kernel Hilbert space of the sign-network kernel is $H^1(-1,1)$ with explicit norm and representer; the range of $K^{(\infty)}$; the explicit spectrum $\mu_k=c_\alpha/\varkappa_k^2$ with two-sided bounds | `Setting/SobolevInterval`, `HeavyTail/{RKHS,Spectrum}` | proved except the trace identity and the min-max identification |
| Sec. 12, `lem:ht-pythagoras`, `lem:ht-master`, `thm:ht-double-limit`, `prop:ht-H1` | Convergence of the learned amplitude in the double limit $L\to\infty$, $\lambda\to0$ to $u^\dagger_\infty=-\frac{1+\alpha}{\alpha}S^*f''$ with rate $O(L^{-\min(1,2\alpha)/2})+O(\kappa^{1/4})$ (a general comparison inequality without (R) or (S$_\infty$)) | `HeavyTail/DoubleLimit` | proved |
| Appendix | Donsker–Varadhan, Pinsker, KL of product measures, tightness and lower semicontinuity of KL, Gaussian moments and completing the square, signed-measure integrals, log-Sobolev toolbox, VC dimension of half-spaces, pseudo-dimension, Sauer–Shelah and Haussler covering bounds, symmetrization, contraction, McDiarmid | `ToMathlib/*`, `ToFoML/*`, `ToOperatorRidgelet/*` | proved |

Not formalized: Section 9 (zero-temperature limit, $\Gamma$-convergence, representer theorem),
the homogeneous-geometry part of Section 11 (`prop:dictionary`, `lem:tanh-fourier`,
`prop:tanh-nonadmissible`, general spheres $S^{m-1}$), `prop:fourier-reading` and `thm:finite-L-window` (c)
of Section 12, `lem:minimizer` (5) and the stochastic parts of Section 4 (particle systems, propagation
of chaos, `thm:reachability-fixed`).

### Deviations from the printed manuscript

The Lean statements differ from the paper in the following points. Each blueprint node states its
hypotheses in full; consult it when reusing a result.

- **Abstract setting.** The input space and the hidden parameter space are arbitrary measurable
  spaces and a feature is a measurable $\varphi$ with $|\varphi|\le1$ (structure `Feature`); the
  paper's tanh feature is the instance `tanhFeature`. Lipschitz continuity, analyticity and the
  assumptions (A6), (A7) are added only to the lemmas that need them.
- **Reference measure.** The hidden reference measure $\nu_0\in\mathcal P(Z)$ is the primitive
  object; the potential $V$ and Lebesgue measure appear only in the dynamics, the gradient flow and
  the zero-temperature part. The "continuous positive density" of $\nu^*$ becomes
  $\nu^*\sim\nu_0$ with $d\nu^*/d\nu_0\propto\exp(s^{*2}/(2\lambda\beta))$.
- **Free energy and KL.** The constant $-\beta\log Z_U$ is dropped from the free energy, and the
  KL divergence is Mathlib's `klDiv` (valued in $[0,\infty]$).
- **Conditional mean amplitude.** $m_\rho$ is defined through `Measure.condKernel`, and the
  identities of `thm:m1` are stated $\nu^*$-a.e. together with an explicit disintegration
  $\rho^*=(\nu^*\otimes\mathcal N(-s^*/\lambda,\beta/\lambda))$.
- **Minimizer as a hypothesis.** `thm:m1` and its consequences assume that $\rho^*$ is a minimizer
  of the free energy; the existence (`lem:minimizer` (2), `exists_freeEnergy_minimizer`) is a
  separate theorem, proved for $Z$ Polish and $\varphi$ continuous in $z$. Together they give the
  paper's statement.
- **Cited facts.** Results that are cited in the paper (SDE well-posedness, Fokker–Planck
  regularity, the Łojasiewicz inequality, the Gaussian log-Sobolev inequality) are stated as
  theorems whose proofs are `sorry`, never smuggled into structures or extra hypotheses.
- **Gradient flow.** `lem:gradient` and `thm:m1prime` are proved for any feature differentiable in
  $z$ on a normed space $Z$ (tanh is an instance, `differentiable_tanhFeature`); the gradient-flow
  part (c) is stated with $Z$ a Hilbert space.
- **No regularization.** `prop:no-regularization` is stated on `EuclideanSpace ℝ (Fin M)`; the
  smallest singular value $\sigma_{\min}$ is replaced by any $\sigma>0$ with
  $\sigma\|u\|^2\le\langle u,Bu\rangle$ on $(\ker S_N)^\perp$ (`exists_spectral_gap` provides one),
  the limit $\lambda\downarrow0$ is given as the explicit bound
  $\|\gamma_\lambda-S_N^\dagger y\|\le\lambda\|S_N^\dagger y\|/\sigma$, and the random
  initialization of (3) only needs coordinates of mean $0$, variance $\tau^2$ and zero correlation.
- **Sample-size threshold.** The empirical Rademacher complexity carries an absolute value (as in
  FoML); the class $\mathcal P_B$ includes integrability; the labels are bounded $Q$-a.e.; $Z$ is
  assumed separable and first countable, $\varphi$ continuous in $z$, and `X`, `Z` nonempty (all
  hold for tanh). `thm:m3` takes the Rademacher bound
  $\mathfrak R_N(\Phi)\le C\sqrt{(m+1)/N}$ as an explicit hypothesis `hRad` (supplied by
  `lem:tanh-complexity`, with the constants $C_P\le69$, $C'_P\le101$ instead of $43$, $63$). The
  total variation of coefficient measures uses the convention $\tfrac12|\mu|(Z)$.
  `thm:m3-double-prime` is stated deterministically on the event $G_N\le\eta'$, $H_N\le\eta''$,
  $c_1^2\eta''\le1/8$, whose probability is a separate lemma; its constants are sharper than the
  paper's.
- **Regularization limit.** `thm:m4-strong` is proved first (convergence of inner products, using
  $u_0^\dagger\in\overline{\mathrm{ran}\,S_{\nu_0}^*}$) and `thm:m4-weak` is a consequence, so
  Prokhorov, tightness and the quadratic functional $I(\gamma,\nu)$ are not needed and the topology
  of $Z$ enters only the $C_b$ statement. $\rho_{\nu,u}$ is defined for measurable $u$
  (`gaussianConditional`) and the sequences are bundled in `MinimizerSchedule`.
  `thm:order-of-limits` is stated for bounded measurable test functions; stage (3) is proved
  through static chaos and the ergodicity hypothesis (E) (`IsErgodicToParticleGibbs`), and (3′)
  is not formalized. The minimizer of `prop:tv-reduction` is constructed by the Jordan
  decomposition.
- **Dynamics.** The mean-field Langevin dynamics is a curve of laws `IsMFLDFlow` (the paper's
  `hyp:W`: domain, weak continuity, second moments, $C^1$ positive densities for a.e. $t$,
  integrable Fisher information, energy identity); well-posedness is its existence theorem. The
  Euclidean structure on $\Theta=\mathbb R\times Z$ goes through `WithLp 2`; the log-Sobolev
  inequality is defined with $C^1_c$ test functions; Grönwall's lemma is replaced by a discrete
  iteration. The static-chaos theorems are new results not in the manuscript.
- **Rates.** The source condition is stated for $a\in\{1/2,1\}$ without spectral calculus
  (`Rates/Tikhonov`) and for general $a>0$ through a spectral power $T_0^a$ built from an
  eigenbasis of $T_0$ (`Rates/SourcePower`, which needs $Z$ countably generated);
  $\|\nu^*-\nu_0\|_{\mathcal M}$ is `massNorm`.

## Building the Lean project

The project uses Lean `v4.32.0` (`lean-toolchain`). Dependencies, pinned in `lakefile.toml` and
`lake-manifest.json`:

- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.32.0` (`81a5d257`);
- [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `v4.32.0` (`3810ba48`), for the
  blueprint annotations;
- [lean-operator-ridgelet](https://github.com/shosonoda/lean-operator-ridgelet) `main`
  (`806ced9c`), which brings the vendored `LeanRidgelet` modules and
  [FoML](https://github.com/auto-res/lean-rademacher) (`f509f2b3`);
- [checkdecls](https://github.com/PatrickMassot/checkdecls) `master`, for the blueprint check.

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/shosonoda/lean-tends2ridgelet.git
cd lean-tends2ridgelet
lake exe cache get   # Mathlib build cache
lake build
```

To inspect a statement interactively, open the clone in VS Code with the Lean 4 extension and
create a scratch file, for example:

```lean
import LeanTends2Ridgelet.Structure.GibbsMinimizer

-- thm:m1 (b): the conditional mean amplitude of the minimizer is m* = -s*/λ, ν*-a.e.
#check LeanTends2Ridgelet.condMeanAmp_eq_of_isMinimizer
-- thm:m1 (c): r* = -λ (K* + λ)⁻¹ f, F_{ρ*} = K* (K* + λ)⁻¹ f, m* = R_{λ,ν*} f
#check LeanTends2Ridgelet.krr_of_isMinimizer
#print axioms LeanTends2Ridgelet.krr_of_isMinimizer
-- 'LeanTends2Ridgelet.krr_of_isMinimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Blueprint

The blueprint is generated from the Lean sources: every declaration carrying a
[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `@[blueprint]` annotation becomes a
node, with its LaTeX statement and proof sketch taken from the annotation and the `\uses`
dependencies inferred from the constants occurring in the statement and proof.

```bash
lake build :blueprint            # extract the LaTeX into .lake/build/blueprint/
pip install -r requirements.txt  # leanblueprint (needs graphviz and pygraphviz)
leanblueprint web                # blueprint/web/
leanblueprint pdf                # blueprint/print/print.pdf (needs TeX Live)
lake exe checkdecls blueprint/lean_decls
```

`./script/generate.sh` runs all of the above (`--no-pdf` skips the PDF, `--serve` starts a local
server) and assembles the project page in `site/`. `blueprint/src/content.tex` holds the chapter
structure and pulls in the extracted nodes with `\inputleanmodule{...}`.

## Comparator certificate

[Comparator](https://github.com/leanprover/comparator) certifies that the paper's theorems are
proved from the standard axioms only. The directory `comparator/` contains:

- `Challenge.lean`: one theorem per paper label (116 theorems), each stating a result of the paper
  with the proof replaced by `sorry`, importing only the definition modules of the library
  (`LeanTends2Ridgelet.Setting.*`);
- `Solution.lean`: the same statements proved by the corresponding library theorems;
- `config.json`: the theorem names and the permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`;
- `README.md`: the mapping paper label -> challenge theorem -> library declaration, and the
  list of what is not certified (the seven `sorry` declarations and their dependents, auxiliary
  lemmas, and the parts of the paper that are not formalized).

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (every constant occurring in the statement is identical in both environments), that
its proof uses only the permitted axioms, and that Lean's kernel accepts the exported solution.
The latest run (2026-09-26, Lean `v4.32.0`, lean4export `v4.32.0`) ended with
`Your solution is okay!`.

```bash
# once: Comparator and lean4export (for this project's Lean version) in ../comparator-tools/
mkdir -p ../comparator-tools && cd ../comparator-tools
git clone https://github.com/leanprover/comparator.git && (cd comparator && lake build comparator)
git clone --branch v4.32.0 https://github.com/leanprover/lean4export.git lean4export-v4.32.0 && (cd lean4export-v4.32.0 && lake build)
cd -
./script/comparator.sh   # about a minute; the last line should read "Your solution is okay!"
```

The tool locations can be overridden with `COMPARATOR_TOOLS`, `COMPARATOR_BIN`,
`COMPARATOR_LEAN4EXPORT` and `COMPARATOR_LANDRUN` (on Linux, `landrun` is used automatically
when available; otherwise Comparator's `fake-landrun` shim is used). The latest result is
recorded on the [Comparator certificate page](https://shosonoda.github.io/lean-tends2ridgelet/comparator.html).

## Repository layout

- `LeanTends2Ridgelet/`: the formalization (44,312 lines, 88 modules, 919 blueprint nodes)
  - `Setting/`: definitions only (the Comparator challenge imports only these)
  - `Basic/`, `Structure/`, `SampleThreshold/`, `RegularizationLimit/`, `Dynamics/`, `Rates/`:
    the theorems of Sections 2, 3, 5, 6, 4 and 10
  - `ToMathlib/`, `ToFoML/`, `ToOperatorRidgelet/`: general-purpose material staged for upstreaming
    to Mathlib, FoML (lean-rademacher) and lean-operator-ridgelet
- `blueprint/src/`: leanblueprint sources (`content.tex`, `web.tex`, `print.tex`, macros)
- `comparator/`: Comparator challenge, solution and configuration
- `home_page/`: the static project page
- `script/`: `generate.sh` (blueprint and site), `comparator.sh`
- `.github/workflows/`: CI (build, blueprint extraction, `checkdecls`) and GitHub Pages deployment

## Citation

```bibtex
@article{key,
  title   = {Shallow Learning Tends to Ridgelet Transform},
  author  = {Sho Sonoda},
  journal = {arXiv preprint arXiv:1805.07517},
  year    = {2026},
  url     = {https://arxiv.org/abs/1805.07517}
}
```

## License

Apache-2.0; see [LICENSE](LICENSE).
