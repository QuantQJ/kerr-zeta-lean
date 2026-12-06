#!/bin/bash
# Compile this directory against a built copy of the released Riemann hypothesis proof.
#
#   RH_TREE   directory containing the built release (its Lake workspace, toolchain Lean 4.33.1)
#   RH_MAIN   directory containing Main.olean of the release (default: $RH_TREE/.lake/build/lib/lean)
#
# Modules are compiled one at a time in dependency order; the endpoint file is compiled with
# --trust=0, and every module is replayed with leanchecker.
set -euo pipefail
: "${RH_TREE:?set RH_TREE to the built release}"
RH_MAIN="${RH_MAIN:-$RH_TREE/.lake/build/lib/lean}"
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$HERE/.out"; mkdir -p "$OUT"
LP="$(cd "$RH_TREE" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$OUT:$RH_MAIN:$LP"
cd "$HERE"
MODS="
Kerr.PNT.Mathlib.Algebra.Notation.Support
Kerr.PNT.Mathlib.Analysis.Asymptotics.Asymptotics
Kerr.PNT.Mathlib.Analysis.Asymptotics.Uniformly
Kerr.PNT.Mathlib.Analysis.SpecialFunctions.Log.Basic
Kerr.PNT.Auxiliary Kerr.PNT.Sobolev Kerr.PNT.Fourier Kerr.PNT.SmoothExistence
Kerr.PNT.EulerMaclaurin Kerr.PNT.Rectangle Kerr.PNT.ResidueCalcOnRectangles
Kerr.PNT.MellinCalculus Kerr.PNT.ZetaConj Kerr.PNT.ZetaBounds Kerr.PNT.PerronFormula
Kerr.PNT.MediumPNT Kerr.PNT.StrongPNT
Kerr.PNT.MobiusInvZeta Kerr.PNT.MobiusPerron Kerr.PNT.MobiusContour Kerr.PNT.MobiusPNT
Kerr.Zeta.Conjugation Kerr.Zeta.FunctionalEquation Kerr.Zeta.ClassicalResults
Kerr.Zeta.Littlewood Kerr.Zeta.TaoC8 Kerr.Zeta.ExplicitFormula
Kerr.Spectral.RiemannSiegelThetaRoot Kerr.Zeta.GammaArg Kerr.Zeta.FirstZero
"
for m in $MODS; do
  f="${m//.//}.lean"; o="$OUT/${m//.//}.olean"; mkdir -p "$(dirname "$o")"
  echo "lean $m"; lean --root="$HERE" -o "$o" "$f"
done
echo "lean --trust=0 Unconditional"
lean --trust=0 --root="$HERE" -o "$OUT/Unconditional.olean" Unconditional.lean | tee "$OUT/axioms.txt"
for m in $MODS Unconditional; do echo "leanchecker $m"; leanchecker "$m"; done
