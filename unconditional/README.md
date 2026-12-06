# Unconditional statements

`Unconditional.lean` applies the Lean proof of the Riemann hypothesis released by Levent Alpöge
on 2026-11-20 (theorem `riemannHypothesis : RiemannHypothesis`, Lean 4.33.1) to the theorems of
this repository. Nothing here takes RH as a hypothesis.

| Theorem (`Kerr.Unconditional.`) | Statement |
|---|---|
| `lindelof` | for every ε > 0, `‖ζ(1/2 + it)‖ ≤ C |t|^ε` for `|t| ≥ 1` |
| `mertens_growth` | `|M(x)| ≤ C x^(1/2+ε)` |
| `liouville_growth` | `|L(x)| ≤ C x^(1/2+ε)` |
| `von_koch` | `|ψ(x) − x| ≤ C √x log² x` for `x ≥ 2` |
| `zeta_ne_zero_of_half_lt_re` | `ζ(s) ≠ 0` for `Re s > 1/2` |
| `exists_zero` | `ζ` has a zero `1/2 + iγ` with `14 ≤ γ < 15` (does not use RH) |
| `first_zero` | the lowest zero ordinate `γ₁` exists, and `14 ≤ γ₁ < 15` |
| `c8` | Tao's constant `C₈` of the classical zero-free region equals `2 / log γ₁` |

`C₈` is the least `R > 0` such that `ζ(σ + it) ≠ 0` whenever `|t| ≥ 2` and
`σ > 1 − 1/(R log |t|)` (`Kerr.TaoC8.ZeroFreeC8`).

## How `exists_zero` is proved (`Kerr/Zeta/FirstZero.lean`)

The completed zeta function `Λ` is real on the critical line. A disc evaluation of
`ζ(1/2 + 13i)` and `ζ(1/2 + 15i)` (the rational disc arithmetic of
`Kerr/Zeta/ClassicalResults.lean`, two kernel-decided checks) fixes the quadrant of `ζ` at both
heights. The polar form of `Γℝ(1/2 + it)` with the argument bounds of `Sarg`
(`Kerr/Zeta/GammaArg.lean`) then gives `Λ(1/2 + 13i) < 0 < Λ(1/2 + 15i)`. The intermediate value
theorem gives a zero, and `zeta_ne_zero_strip_lt_fourteen` puts it at height at least 14.

## Files

This directory is a separate source tree on Lean 4.33.1, the toolchain of the released proof.
`Kerr/` here is the part of the main tree that the statements need, ported from Lean 4.35:

* `Kerr/Zeta/FirstZero.lean` and `Unconditional.lean` are new.
* `Kerr/Zeta/GammaArg.lean` is sections B and E of `Kerr/Zeta/RiemannVonMangoldt.lean`.
* `Kerr/Zeta/ExplicitFormula.lean` carries five lemmas of current Mathlib that the pinned Mathlib
  lacks (credited in the file), among them `Complex.digamma_one_sub` and
  `logDeriv_riemannZeta_one_sub`.
* The other files differ from the main tree by a few lines each.

## Build

`build.sh` needs a built copy of the release (`RH_TREE`, and `RH_MAIN` for the directory that
holds `Main.olean`). It compiles each module, compiles `Unconditional.lean` with `--trust=0`,
prints the axioms of every endpoint, and replays every module with `leanchecker`.

```bash
RH_TREE=/path/to/release RH_MAIN=/path/to/release/.lake/build/lib/lean ./build.sh
```

## Build record (2026-12-06)

Machine: Apple Silicon, Lean 4.33.1 (commit `819816b2`), Mathlib `0df444a3`, against the release
of 2026-11-20 (`Main.olean` SHA-256 `ce9a2006adda570c7404866ff3ceb4a7341c6c5d8ae7b56b6d8600b4c312d1ab`).

* `build.sh` compiled all 31 files of this directory from a clean output directory with no
  errors, and `lean --trust=0 Unconditional.lean` finished at 17:31 UTC.
* Every `Kerr.Unconditional` theorem depends on `propext`, `Classical.choice`, `Quot.sound` only.
* `leanchecker` replay passed for `Unconditional` and for `Kerr.Zeta.{FirstZero, GammaArg, TaoC8,
  ExplicitFormula, Littlewood, FunctionalEquation, Conjugation, ClassicalResults}` and
  `Kerr.Spectral.RiemannSiegelThetaRoot` (finished 17:32 UTC).
* `SHA256SUMS` lists the 31 source files as compiled.
