-- This module serves as the root of the `LeanTends2Ridgelet` library.
-- Import modules here that should be built as part of the library.

-- Section 2 (setting): definitions only. The Comparator challenge imports these alone.
import LeanTends2Ridgelet.Setting.Feature
import LeanTends2Ridgelet.Setting.Tanh
import LeanTends2Ridgelet.Setting.Measures
import LeanTends2Ridgelet.Setting.Operators
import LeanTends2Ridgelet.Setting.FreeEnergy
import LeanTends2Ridgelet.Setting.FiniteWidth
import LeanTends2Ridgelet.Setting.Lp
import LeanTends2Ridgelet.Setting.FixedFeature
import LeanTends2Ridgelet.Setting.Sample
import LeanTends2Ridgelet.Setting.Rademacher
import LeanTends2Ridgelet.Setting.SampleThreshold
import LeanTends2Ridgelet.Setting.SignedSynthesis
import LeanTends2Ridgelet.Setting.Dynamics
import LeanTends2Ridgelet.Setting.Particle
import LeanTends2Ridgelet.Setting.Rates
import LeanTends2Ridgelet.Setting.RegularizationLimit
import LeanTends2Ridgelet.Setting.SourcePower
import LeanTends2Ridgelet.Setting.HeavyTail
import LeanTends2Ridgelet.Setting.Resolvent
import LeanTends2Ridgelet.Setting.SobolevInterval
import LeanTends2Ridgelet.Setting.Circle

-- Section 2 (setting): lemmas.
import LeanTends2Ridgelet.Basic.Moment
import LeanTends2Ridgelet.Basic.GibbsVariational
import LeanTends2Ridgelet.Basic.Operators
import LeanTends2Ridgelet.Basic.Minimizer
import LeanTends2Ridgelet.Basic.Existence

-- Section 3 (structure of the minimizers).
import LeanTends2Ridgelet.Structure.GibbsMinimizer
import LeanTends2Ridgelet.Structure.GradientFlow
import LeanTends2Ridgelet.Structure.NoRegularization

-- Section 5 (sample-size threshold).
import LeanTends2Ridgelet.SampleThreshold.EmpiricalGibbs
import LeanTends2Ridgelet.SampleThreshold.UniformDeviation
import LeanTends2Ridgelet.SampleThreshold.TanhHaussler
import LeanTends2Ridgelet.SampleThreshold.Complexity
import LeanTends2Ridgelet.SampleThreshold.Main
import LeanTends2Ridgelet.SampleThreshold.Linearization
import LeanTends2Ridgelet.SampleThreshold.LinearizationRate

-- Section 6 (regularization limits).
import LeanTends2Ridgelet.RegularizationLimit.Representer
import LeanTends2Ridgelet.RegularizationLimit.Energy
import LeanTends2Ridgelet.RegularizationLimit.TVReduction
import LeanTends2Ridgelet.RegularizationLimit.Convergence
import LeanTends2Ridgelet.RegularizationLimit.OrderOfLimits

-- Section 10 (convergence rates for the regularization limit).
import LeanTends2Ridgelet.Rates.Tikhonov
import LeanTends2Ridgelet.Rates.Main
import LeanTends2Ridgelet.Rates.SourcePower
import LeanTends2Ridgelet.Rates.JointSchedule

-- Section 4 (dynamics): the parts that do not need stochastic calculus; the well-posedness
-- theorem and the Gaussian log-Sobolev inequality are sorry.
import LeanTends2Ridgelet.Dynamics.EntropySandwich
import LeanTends2Ridgelet.Dynamics.LSI
import LeanTends2Ridgelet.Dynamics.Convergence
import LeanTends2Ridgelet.Dynamics.StaticChaos
import LeanTends2Ridgelet.Dynamics.TanhSmoothBounded
import LeanTends2Ridgelet.HeavyTail.BiasIntegral
import LeanTends2Ridgelet.HeavyTail.KernelLimit
import LeanTends2Ridgelet.HeavyTail.Spectrum
import LeanTends2Ridgelet.HeavyTail.RKHS
import LeanTends2Ridgelet.HeavyTail.OrderOfLimitsL
import LeanTends2Ridgelet.HeavyTail.Resolvent
import LeanTends2Ridgelet.ExplicitGeometry.CircleHermite
import LeanTends2Ridgelet.ExplicitGeometry.Circle
import LeanTends2Ridgelet.HeavyTail.EnergyNoR
import LeanTends2Ridgelet.HeavyTail.DoubleLimit

-- Section 6, third stage of the order of limits (needs the static chaos of Section 4).
import LeanTends2Ridgelet.RegularizationLimit.OrderOfLimitsStage3

-- Material for Mathlib (independent of the project's own definitions).
import LeanTends2Ridgelet.ToMathlib.DonskerVaradhan
import LeanTends2Ridgelet.ToMathlib.GaussianMoments
import LeanTends2Ridgelet.ToMathlib.GaussianCompleteSquare
import LeanTends2Ridgelet.ToMathlib.Pinsker
import LeanTends2Ridgelet.ToMathlib.SignedMeasureIntegral
import LeanTends2Ridgelet.ToMathlib.KLTight
import LeanTends2Ridgelet.ToMathlib.KLLowerSemicontinuous
import LeanTends2Ridgelet.ToMathlib.KLProduct
import LeanTends2Ridgelet.ToMathlib.HalfspaceVC
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Defs
import LeanTends2Ridgelet.ToMathlib.LogSobolev.HolleyStroock
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Transport
import LeanTends2Ridgelet.ToMathlib.LogSobolev.Tensorization
import LeanTends2Ridgelet.ToMathlib.LogSobolev.KLForm
import LeanTends2Ridgelet.ToMathlib.IteratedFDerivComp
import LeanTends2Ridgelet.ToMathlib.Tanh
import LeanTends2Ridgelet.ToMathlib.KLMixture
import LeanTends2Ridgelet.ToMathlib.GaussianTail
import LeanTends2Ridgelet.ToMathlib.LinearODE
import LeanTends2Ridgelet.ToMathlib.HermiteExpansion

-- Material for lean-operator-ridgelet.
import LeanTends2Ridgelet.ToOperatorRidgelet.SpectralPower

-- Material for FoML (lean-rademacher): one-sided contraction, symmetrization for separable
-- classes and McDiarmid's inequality, independent of the project's own definitions.
import LeanTends2Ridgelet.ToFoML.Contraction
import LeanTends2Ridgelet.ToFoML.McDiarmid
import LeanTends2Ridgelet.ToFoML.Symmetrization
import LeanTends2Ridgelet.ToFoML.PseudoDimension
import LeanTends2Ridgelet.ToFoML.SauerShelahCovering
import LeanTends2Ridgelet.ToFoML.HausslerCovering
