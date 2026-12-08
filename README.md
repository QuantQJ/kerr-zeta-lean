# kerr-zeta-lean

Lean 4 formalizations in analytic number theory by James C. Kerr (QuantQJ).
Lean v4.35.0 + Mathlib v4.35.0. No `sorry`, no added axioms.

Every module is checked in CI: `lake build`, an axiom audit (`AxiomAudit.lean`, one
`#print axioms` per theorem; only `propext`, `Classical.choice`, `Quot.sound` are allowed), and a
forbidden-pattern scan (no `sorry`, `axiom`, `native_decide`, `admit`).

```bash
lake exe cache get && lake build
lake env lean AxiomAudit.lean
```

## Results

Dates are the first commit of each file in the development repository (author time, US Central),
with the short hash of that commit. The development repository's CI built these files on
2026-11-11 and 2026-11-12 (UTC).

### Consequences of the Riemann hypothesis

Each theorem takes RH as a hypothesis (`RiemannHypothesis'`, proved equivalent to Mathlib's
`RiemannHypothesis` in `riemannHypothesis'_iff`). Applied to a proof of `RiemannHypothesis`, each
gives the unconditional statement.

| Result | Theorem | File | First commit |
|---|---|---|---|
| RH ⇒ Lindelöf hypothesis (Littlewood) | `Kerr.Littlewood.RH_implies_Lindelof` | `Kerr/Zeta/Littlewood.lean` | 2026-11-11 (`db67436`) |
| RH ⇒ `M(x) = O(x^{1/2+ε})` (Mertens function) | `RH_implies_Mertens_growth` | `Kerr/Zeta/Littlewood.lean` | 2026-11-11 (`db67436`) |
| RH ⇒ `L(x) = O(x^{1/2+ε})` (Liouville summatory function) | `RH_implies_Liouville_growth` | `Kerr/Zeta/Littlewood.lean` | 2026-11-11 (`db67436`) |
| RH ⇔ Mertens growth, RH ⇔ Liouville growth | `RH_iff_Mertens_Growth'`, `RH_iff_Liouville_Growth'` | `Kerr/Zeta/Littlewood.lean` | 2026-11-11 (`db67436`) |
| RH ⇒ `\|ψ(x) − x\| ≤ C √x log² x` (von Koch) | `vonKoch` | `Kerr/Zeta/ExplicitFormula.lean` | 2026-11-11 (`9479c2d`) |
| RH ⇔ `\|ψ(x) − x\| ≤ C x^{1/2+ε} log² x` for every ε | `RH_iff_Chebyshev_Growth'` | `Kerr/Zeta/ExplicitFormula.lean` | 2026-11-11 (`c3a19ca`) |
| Tao's constant C₈ (classical zero-free region) equals `2 / log γ₁`, from a zero-free half-plane and verification to height 3·10¹² | `c8_eq_lower_of_verified` | `Kerr/Zeta/TaoC8.lean` | 2026-11-11 (`a8b4f2d`) |
| Powerful numbers: error-term improvement from a zero-free half-plane | `errorTermImprovement_of_quasiRH_only` | `Kerr/NumberTheory/PowerfulNumbers.lean` | 2026-11-11 (`9f58630`) |

### With the Riemann hypothesis proved

Paper: *The lowest zero of the Riemann zeta function and the zero-free region constant C₈ in Lean 4*,
[`paper/first_zero_c8.pdf`](paper/first_zero_c8.pdf), https://doi.org/10.5281/zenodo.24900658

[`unconditional/`](unconditional/) applies the Lean proof of the Riemann hypothesis released on
2026-11-20 to the theorems above, on that proof's toolchain (Lean 4.33.1). No hypotheses remain.
Added 2026-12-06.

| Result | Theorem (`Kerr.Unconditional.`) |
|---|---|
| Lindelöf hypothesis | `lindelof` |
| `M(x) = O(x^{1/2+ε})`, `L(x) = O(x^{1/2+ε})` | `mertens_growth`, `liouville_growth` |
| `\|ψ(x) − x\| ≤ C √x log² x` | `von_koch` |
| `ζ` has a zero `1/2 + iγ` with `14 ≤ γ < 15` (proved without RH) | `exists_zero` |
| The lowest zero ordinate `γ₁` exists, `14 ≤ γ₁ < 15` | `first_zero` |
| Tao's constant C₈ equals `2 / log γ₁` | `c8` |

### Unconditional

| Result | Theorem | File | First commit |
|---|---|---|---|
| Perron's formula for `ψ₀` | `perron_holds` | `Kerr/Zeta/ExplicitFormula.lean` | 2026-11-11 (`daa039c`) |
| von Mangoldt's explicit formula | `explicitFormula_holds` | `Kerr/Zeta/ExplicitFormula.lean` | 2026-11-11 (`9a96b0e`) |
| Hadamard product for `ξ` | `hadamard_xi` | `Kerr/Zeta/Hadamard.lean` | 2026-11-11 (`606f1aa`) |
| Riemann–von Mangoldt: `\|N(T) − main(T)\| ≤ 30 log T` for `T ≥ 2`, and `N(T) ~ main(T)` | `Kerr.RvM.riemannVonMangoldt`, `zeroCount_asymptotic` | `Kerr/Zeta/RiemannVonMangoldt.lean` | 2026-11-11 (`44a512a`) |
| No zeros of `ζ` with `0 < Re s < 1`, `\|Im s\| < 14` (kernel-checked interval certificate) | `zeta_ne_zero_strip_lt_fourteen` | `Kerr/Zeta/ClassicalResults.lean` | 2026-11-11 (`9ecf690`) |
| Growth of `M`, `L` or `ψ − x` implies RH | `RH_of_Mertens_growth`, `RH_of_Liouville_growth`, `RH_of_Chebyshev_growth` | `Kerr/Zeta/ClassicalResults.lean` | 2026-11-11 (`9ecf690`) |
| Gaussian height windows for the Möbius Dirichlet polynomial | `height_average_bound`, `exceptional_heights_cut` | `Kerr/Zeta/WindowHeightAverage.lean` | 2026-11-11 (`9ecf690`) |
| π is transcendental | `transcendental_pi` | `Kerr/Transcendence/Pi.lean` | 2026-11-11 (`9ecf690`) |
| Powerful numbers: (2,3)-divisor bound `O(x^{3/20})` | `divisorBound23_three_twentieths` | `Kerr/NumberTheory/PowerfulNumbers.lean` | 2026-11-11 (`888f49b`) |
| Determinant of the Fibonacci-sum matrix: exact signed recursion and the `n` with `det ≠ 0` (MathOverflow 513340) | `det_fibSumMatrix_ne_zero_iff` | `Kerr/GoldenRatio/FibonacciSumDeterminant.lean` | 2026-11-11 (`86ac8ac`) |
| OEIS A107247: parity law, compositeness for `8 < n ≤ 1507` | `not_prime_of_le` | `Kerr/GoldenRatio/NonacciSquares.lean` | 2026-11-11 (`162b339`) |
| Pell equation `x² − 5y² = 1` (all nonnegative solutions), convergents of `√5` and `φ` | `pell_all_solutions`, `sqrt5_convergents_fibonacci` | `Kerr/GoldenRatio/ContinuedFractionsPell.lean` | 2026-11-11 (`9ecf690`) |

`Kerr/PNT` is copied from PrimeNumberTheoremAnd (credited in each file and in `NOTICE`); it
supplies the prime number theorem with error term and the de la Vallée-Poussin zero-free region
used by `Kerr/Zeta/ClassicalDischarged.lean`.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/kerr-zeta-lean/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Citation

James Campbell Ross Stuart Kerr, *kerr-zeta-lean* v1.1.0, Zenodo, 2026-12-06.
https://doi.org/10.5281/zenodo.24899743 (all versions: https://doi.org/10.5281/zenodo.24894730)

## Licence

Apache-2.0; see `LICENSE` and `NOTICE` for third-party credits.
