import Lake
open Lake DSL

package «kerr-lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target]
lean_lib KerrLean where
  srcDir := "."
  roots := #[`Kerr.GoldenRatio.ContinuedFractionsPell, `Kerr.GoldenRatio.FibonacciSumDeterminant, `Kerr.PNT.Auxiliary, `Kerr.PNT.Consequences, `Kerr.PNT.Defs, `Kerr.PNT.EulerMaclaurin, `Kerr.PNT.Fourier, `Kerr.PNT.Mathlib.Algebra.Notation.Support, `Kerr.PNT.Mathlib.Analysis.Asymptotics.Asymptotics, `Kerr.PNT.Mathlib.Analysis.Asymptotics.Uniformly, `Kerr.PNT.Mathlib.Analysis.SpecialFunctions.Log.Basic, `Kerr.PNT.MediumPNT, `Kerr.PNT.MellinCalculus, `Kerr.PNT.MobiusContour, `Kerr.PNT.MobiusInvZeta, `Kerr.PNT.MobiusPerron, `Kerr.PNT.MobiusPNT, `Kerr.PNT.PerronFormula, `Kerr.PNT.Rectangle, `Kerr.PNT.ResidueCalcOnRectangles, `Kerr.PNT.SmoothExistence, `Kerr.PNT.Sobolev, `Kerr.PNT.StrongPNT, `Kerr.PNT.Targets, `Kerr.PNT.WeakPNTFromStrong, `Kerr.PNT.ZetaBounds, `Kerr.PNT.ZetaConj, `Kerr.Spectral.RiemannSiegelThetaRoot, `Kerr.Transcendence.Pi, `Kerr.Zeta.ClassicalDischarged, `Kerr.Zeta.ClassicalResults, `Kerr.Zeta.Conjugation, `Kerr.Zeta.ExplicitFormula, `Kerr.Zeta.FunctionalEquation, `Kerr.Zeta.Hadamard, `Kerr.Zeta.Littlewood, `Kerr.Zeta.RiemannVonMangoldt, `Kerr.Zeta.WindowHeightAverage, `Kerr.Zeta.TaoC8, `Kerr.NumberTheory.PowerfulNumbers, `Kerr.NumberTheory.PowerfulNumbers.QuasiRH, `Kerr.NumberTheory.PowerfulNumbers.Decomposition, `Kerr.NumberTheory.PowerfulNumbers.Sums, `Kerr.NumberTheory.PowerfulNumbers.VanDerCorput, `Kerr.NumberTheory.PowerfulNumbers.PsiSum, `Kerr.NumberTheory.PowerfulNumbers.Block, `Kerr.NumberTheory.PowerfulNumbers.EulerMaclaurin2, `Kerr.NumberTheory.PowerfulNumbers.DivisorBound, `Kerr.NumberTheory.PowerfulNumbers.Reduction, `Kerr.GoldenRatio.NonacciSquares, `AxiomAudit]
