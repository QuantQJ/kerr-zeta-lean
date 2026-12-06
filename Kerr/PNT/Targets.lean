/-
Kerr/PNT/Targets.lean — formalization targets 1–3 proved from the copied
PrimeNumberTheoremAnd (PNT+) development in `Kerr/PNT/` (Apache-2.0, © the PrimeNumberTheoremAnd
contributors, Kontorovich, Tao et al.; included with QJ's approval, 2026-11-11).
The glue proofs in this file are new (written for this repo); the analytic content is PNT+'s.

Target statements are exactly as QJ specified them. `ψ` is Mathlib's `Chebyshev.psi`
(ψ x = ∑_{0 < n ≤ ⌊x⌋} Λ n), which is also what PNT+'s `ChebyshevPsi` unfolds to.

Target 4 (Möbius sum with error x·exp(-c√log x)) is proved from the new files Kerr/PNT/Mobius*.lean.
-/
import Kerr.PNT.Consequences
import Kerr.PNT.MobiusPNT

open Filter Asymptotics Topology
open scoped Chebyshev ArithmeticFunction.Moebius

namespace KerrPNT

/-- **Target 1** (de la Vallée-Poussin zero-free region). -/
theorem target1_zeroFree :
    ∃ A > 0, ∀ s : ℂ, 1 - A / Real.log (|s.im| + 2) < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨A₁, hA₁, hfree⟩ := ZetaZeroFree1
  obtain ⟨σ₁, hσ₁, hbox⟩ := ZetaNoZerosInBox 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := min A₁ ((1 - σ₁) * Real.log 2) with hA
  have hApos : 0 < A := lt_min hA₁.1 (mul_pos (by linarith) hlog2)
  refine ⟨A, hApos, fun s hs ↦ ?_⟩
  have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  set σ := s.re
  set t := s.im
  have hL2 : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hLpos : 0 < Real.log (|t| + 2) := lt_of_lt_of_le hlog2 hL2
  by_cases h1 : 1 ≤ σ
  · exact riemannZeta_ne_zero_of_one_le_re h1
  push Not at h1
  by_cases ht : |t| ≤ 3
  · -- small height: zero-free box
    have hσ : σ₁ ≤ σ := by
      have : A / Real.log (|t| + 2) ≤ 1 - σ₁ := by
        rw [div_le_iff₀ hLpos]
        calc A ≤ (1 - σ₁) * Real.log 2 := min_le_right _ _
          _ ≤ (1 - σ₁) * Real.log (|t| + 2) :=
            mul_le_mul_of_nonneg_left hL2 (by linarith)
      linarith
    rw [hs_eq]
    exact hbox t ht σ hσ
  · -- large height: PNT+'s `ZetaZeroFree1`
    push Not at ht
    have hlogt : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hlt : Real.log |t| < Real.log (|t| + 2) :=
      Real.log_lt_log (by linarith) (by linarith)
    have hσ : 1 - A₁ / Real.log |t| ^ (1 : ℝ) ≤ σ := by
      rw [Real.rpow_one]
      have e1 : A / Real.log (|t| + 2) ≤ A₁ / Real.log (|t| + 2) :=
        div_le_div_of_nonneg_right (min_le_left _ _) hLpos.le
      have e2 : A₁ / Real.log (|t| + 2) ≤ A₁ / Real.log |t| :=
        div_le_div_of_nonneg_left hA₁.1.le hlogt hlt.le
      linarith
    rw [hs_eq]
    exact hfree σ t ht ⟨hσ, h1⟩

/-- **Target 2a** (prime number theorem, π form). -/
theorem target2_pnt :
    Tendsto (fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  have h := pi_alt'
  rw [isEquivalent_iff_tendsto_one] at h
  · simpa [Pi.div_def] using h
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'

/-- **Target 2b** (prime number theorem, ψ(x) ~ x). -/
theorem target2_psi : ψ ~[atTop] (fun x : ℝ => x) := psi_isEquivalent_id

/-- **Target 3** (PNT with the classical de la Vallée-Poussin error term). -/
theorem target3_strongPNT :
    ∃ c > 0, (fun x => ψ x - x) =O[atTop]
      (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨c, hc, h⟩ := StrongPNT
  refine ⟨c, hc, ?_⟩
  have e : (fun x : ℝ => ψ x - x) = (ChebyshevPsi - id) := by
    funext x; simp [ChebyshevPsi]
  rw [e]
  simpa only [Real.sqrt_eq_rpow, one_div] using h

/-- **Target 4** (Möbius sum with the classical error term). -/
theorem target4_mobius :
    ∃ c > 0, (fun x => ∑ n ∈ Finset.Iic ⌊x⌋₊, (μ n : ℝ)) =O[atTop]
      (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) :=
  Mobius.mobius_pnt_error

end KerrPNT

#print axioms KerrPNT.target1_zeroFree
#print axioms KerrPNT.target2_pnt
#print axioms KerrPNT.target2_psi
#print axioms KerrPNT.target3_strongPNT
#print axioms KerrPNT.target4_mobius
#print axioms mu_pnt
#print axioms StrongPNT
#print axioms WeakPNT
