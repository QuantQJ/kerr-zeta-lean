import Kerr.Zeta.ClassicalResults
import Kerr.PNT.Targets

/-!
# Three `Kerr/Zeta/ClassicalResults.lean` targets, discharged from `Kerr/PNT/Targets.lean`

The formalization targets `deLaValleePoussin_statement`, `PNT_statement` and
`PNT_error_statement` of `Kerr/Zeta/ClassicalResults.lean` (namespace `Kerr.ZetaClassical`) are
proved here, unchanged, from the PrimeNumberTheoremAnd-based results of `Kerr/PNT/Targets.lean`
(`KerrPNT.target1_zeroFree`, `KerrPNT.target2_psi`, `KerrPNT.target3_strongPNT`).

How the definitions match:
* `ZeroFreeRegion.region` asks `s.re > 1 - A / log (|s.im| + 2) → ζ s ≠ 0`;
  `target1_zeroFree` gives the same region with `1 - A / log (|s.im| + 2) < s.re`.
* `ChebyshevPsi x = ∑_{n ∈ range (⌊x⌋.toNat + 1)} vonMangoldt n` (with `vonMangoldt 0 = 0`)
  equals Mathlib's `Chebyshev.psi x = ∑_{n ∈ Ioc 0 ⌊x⌋₊} Λ n` for every real `x`
  (`ChebyshevPsi_eq_psi`).
* `PNT_error_statement` is a bound for **all** `x ≥ 2` with one constant `C` in both places
  (`C · x · exp(-√(log x) / C)`); `target3_strongPNT` is an `O(x · exp(-c √(log x)))` bound
  as `x → ∞`. The step from one to the other: take `C ≥ 1/c` (so `exp(-c√L) ≤ exp(-√L/C)`),
  `C` ≥ the `O`-constant, and `C` large enough to cover the bounded range `[2, X]` using
  `0 ≤ ψ` and `ψ` monotone.

No theorem of `ClassicalResults.lean` takes `deLaValleePoussin_statement`, `PNT_statement` or
`PNT_error_statement` as a hypothesis, so there are no conditional results to restate here.
-/

open Filter Asymptotics Topology
open scoped Chebyshev

namespace Kerr.ZetaClassical

/-- `ChebyshevPsi` is Mathlib's `Chebyshev.psi`, for every real `x`. -/
theorem ChebyshevPsi_eq_psi (x : ℝ) : ChebyshevPsi x = ψ x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  unfold ChebyshevPsi
  rw [Int.floor_toNat]
  have hset : Finset.range (⌊x⌋₊ + 1) = Finset.Icc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]; omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro n _
  unfold vonMangoldt
  split_ifs with h
  · subst h; simp
  · rfl

/-- **de la Vallée-Poussin zero-free region** (`deLaValleePoussin_statement`), from
`KerrPNT.target1_zeroFree`. -/
theorem deLaValleePoussin_holds : deLaValleePoussin_statement := by
  obtain ⟨A, hA, h⟩ := KerrPNT.target1_zeroFree
  exact ⟨{ A := A, A_pos := hA, region := fun s hs => h s hs }⟩

/-- **Prime number theorem** `ψ(x)/x → 1` (`PNT_statement`), from `KerrPNT.target2_psi`. -/
theorem PNT_holds : PNT_statement := by
  unfold PNT_statement
  have h := KerrPNT.target2_psi
  rw [isEquivalent_iff_tendsto_one] at h
  · refine h.congr' ?_
    filter_upwards with x
    simp [ChebyshevPsi_eq_psi]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne'

/-- **Prime number theorem with the de la Vallée-Poussin error term** (`PNT_error_statement`),
from `KerrPNT.target3_strongPNT`. -/
theorem PNT_error_holds : PNT_error_statement := by
  obtain ⟨c, hc, hO⟩ := KerrPNT.target3_strongPNT
  obtain ⟨K, hK⟩ := hO.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hK
  set X := max X₀ 2 with hXdef
  set B := (ψ X + X) * Real.exp (Real.sqrt (Real.log X)) with hB
  set C := max (max K (1 / c)) (max 1 B) with hC
  have hC1 : 1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  have hCK : K ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCc : 1 / c ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCB : B ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hCpos, fun x hx => ?_⟩
  rw [ChebyshevPsi_eq_psi]
  have hx0 : 0 < x := by linarith
  set L := Real.sqrt (Real.log x) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hEpos : 0 < Real.exp (-L / C) := Real.exp_pos _
  by_cases hxX : X₀ ≤ x
  · -- large `x`: the `O`-bound
    have h1 := hX₀ x hxX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hx0 (Real.exp_pos _))] at h1
    have hcC : 1 ≤ c * C := by
      have := (div_le_iff₀ hc).mp hCc
      linarith [mul_comm C c]
    have hexp : Real.exp (-c * L) ≤ Real.exp (-L / C) := by
      apply Real.exp_le_exp.mpr
      have : L / C ≤ c * L := by
        rw [div_le_iff₀ hCpos]
        nlinarith
      rw [neg_div, neg_mul]
      linarith
    have hK0 : 0 ≤ K := by
      by_contra hneg
      push Not at hneg
      have : K * (x * Real.exp (-c * L)) < 0 :=
        mul_neg_of_neg_of_pos hneg (mul_pos hx0 (Real.exp_pos _))
      linarith [abs_nonneg (ψ x - x)]
    calc |ψ x - x| ≤ K * (x * Real.exp (-c * L)) := h1
      _ ≤ C * (x * Real.exp (-L / C)) := by
          apply mul_le_mul hCK _ (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left hexp hx0.le
      _ = C * x * Real.exp (-L / C) := by ring
  · -- `2 ≤ x < X₀ ≤ X`: bounded range
    push Not at hxX
    have hxXle : x ≤ X := le_trans hxX.le (le_max_left _ _)
    have habs : |ψ x - x| ≤ ψ X + X := by
      have hp0 := Chebyshev.psi_nonneg x
      have hpm := Chebyshev.psi_mono hxXle
      rw [abs_le]; constructor <;> linarith
    have hLX : L ≤ Real.sqrt (Real.log X) :=
      Real.sqrt_le_sqrt (Real.log_le_log hx0 hxXle)
    have hexp : Real.exp (-Real.sqrt (Real.log X)) ≤ Real.exp (-L / C) := by
      apply Real.exp_le_exp.mpr
      have : L / C ≤ L := div_le_self hL0 hC1
      rw [neg_div]
      linarith
    have hBeq : ψ X + X = B * Real.exp (-Real.sqrt (Real.log X)) := by
      rw [hB, mul_assoc, ← Real.exp_add]; simp
    calc |ψ x - x| ≤ ψ X + X := habs
      _ = B * Real.exp (-Real.sqrt (Real.log X)) := hBeq
      _ ≤ C * Real.exp (-L / C) :=
          mul_le_mul hCB hexp (Real.exp_pos _).le (by linarith)
      _ ≤ C * x * Real.exp (-L / C) := by
          have : C ≤ C * x := le_mul_of_one_le_right hCpos.le (by linarith)
          exact mul_le_mul_of_nonneg_right this hEpos.le

end Kerr.ZetaClassical
