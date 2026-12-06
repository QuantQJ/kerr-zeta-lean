/-
Bridge file for the copied PrimeNumberTheoremAnd (PNT+) development.

`Consequences.lean` in PNT+ imports `PrimeNumberTheoremAnd/Wiener.lean` only for `cumsum` and
`WeakPNT` (proved there via Wiener–Ikehara). `Wiener.lean` contains two `sorry`s
(`prelim_decay_2`, `prelim_decay_3`), so it is NOT copied. Instead this file supplies:

* `cumsum` — definition copied verbatim from PrimeNumberTheoremAnd (github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  PrimeNumberTheoremAnd/Wiener.lean, Apache-2.0, © the PrimeNumberTheoremAnd contributors
  (Kontorovich, Tao et al.). Included with QJ's approval, 2026-11-11.
* `WeakPNT` — same statement as in Wiener.lean, but proved here (new proof, written for this repo)
  from the copied `StrongPNT` (PrimeNumberTheoremAnd/StrongPNT.lean).
-/
import Kerr.PNT.StrongPNT

open Filter Asymptotics Topology ArithmeticFunction
open scoped Chebyshev

section nabla
variable {α E : Type*}

/-- Copied from PNT+ `Wiener.lean`. -/
def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

end nabla

namespace KerrPNT

/-- `x * exp(-c (log x)^(1/2)) = o(x)` for `c > 0`. -/
theorem strongErr_isLittleO_id {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) =o[atTop] (fun x : ℝ ↦ x) := by
  have hg : Tendsto (fun x : ℝ ↦ Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
    exact h1.const_mul_atTop_of_neg (by linarith)
  have := (isBigO_refl (fun x : ℝ ↦ x) atTop).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hg)
  simpa using this

/-- `ψ(x) ~ x`, from `StrongPNT`. -/
theorem psi_isEquivalent_id : ψ ~[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨c, hc, h⟩ := StrongPNT
  exact h.trans_isLittleO (strongErr_isLittleO_id hc)

theorem psi_div_tendsto_one : Tendsto (fun x : ℝ ↦ ψ x / x) atTop (𝓝 1) := by
  have := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hx.ne')).mp psi_isEquivalent_id
  simpa [Pi.div_def] using this

end KerrPNT

open KerrPNT in
/-- Same statement as PNT+ `Wiener.lean`'s `WeakPNT`; proof here derives it from `StrongPNT`. -/
theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hsum (N : ℕ) : cumsum Λ (N + 1) = ψ N := by
    rw [cumsum, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Finset.range_eq_Ico]
    rfl
  have h1 : Tendsto (fun N : ℕ ↦ ψ N / N) atTop (𝓝 1) :=
    psi_div_tendsto_one.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have := h1.mul h2
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [hsum, Nat.cast_add, Nat.cast_one]
  field_simp
