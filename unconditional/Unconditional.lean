import Main
import Kerr.Zeta.Littlewood
import Kerr.Zeta.ExplicitFormula
import Kerr.Zeta.TaoC8
import Kerr.Zeta.FirstZero

/-! Composition of `Kerr/Zeta` with the released proof of the Riemann hypothesis, on its pinned
Lean 4.33.1 toolchain. No RH hypothesis is introduced here. -/

open Complex

namespace Kerr.Unconditional

theorem kerr_rh : Kerr.ZetaBasic.RiemannHypothesis' :=
  Kerr.ZetaBasic.riemannHypothesis'_iff.mpr riemannHypothesis

/-- The Lindelöf hypothesis. -/
theorem lindelof :
    ∀ ε : ℝ, ε > 0 → ∃ C > 0, ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε :=
  Kerr.Littlewood.RH_implies_Lindelof kerr_rh

/-- `M(x) = O(x^{1/2+ε})` for the Mertens function. -/
theorem mertens_growth :
    ∀ ε : ℝ, ε > 0 → ∃ C > 0, ∀ x ≥ 1,
      |Kerr.ZetaClassical.Mertens x| ≤ C * x ^ (1 / 2 + ε) :=
  Kerr.Littlewood.RH_implies_Mertens_growth kerr_rh

/-- `L(x) = O(x^{1/2+ε})` for the Liouville summatory function. -/
theorem liouville_growth :
    ∀ ε : ℝ, ε > 0 → ∃ C > 0, ∀ x ≥ 1,
      |Kerr.ZetaClassical.LiouvilleSum x| ≤ C * x ^ (1 / 2 + ε) :=
  Kerr.Littlewood.RH_implies_Liouville_growth kerr_rh

/-- von Koch's bound: `|ψ(x) − x| ≤ C √x log² x` for `x ≥ 2`. -/
theorem von_koch :
    ∃ C > 0, ∀ x ≥ 2,
      |Kerr.ZetaClassical.ChebyshevPsi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 :=
  Kerr.ZetaClassical.vonKoch kerr_rh

/-- `ζ` has no zero with `Re s > 1/2`. -/
theorem zeta_ne_zero_of_half_lt_re (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have h := riemannHypothesis s hz
    (by
      rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
    (by
      intro h1
      rw [h1] at hz
      exact riemannZeta_one_ne_zero hz)
  linarith

theorem quasiRH : Kerr.TaoC8.QuasiRH := fun s hs =>
  zeta_ne_zero_of_half_lt_re s (by linarith)

theorem verified (H : ℝ) : Kerr.TaoC8.RHVerifiedTo H :=
  fun s hz h0 h1 _ _ => kerr_rh s ⟨hz, h0, h1⟩

/-- Tao's constant `C₈` (classical zero-free region) equals `2 / log γ₁`, where `γ₁` is the
lowest zero ordinate. The three hypotheses locate `γ₁`. -/
theorem c8_eq {γ₁ : ℝ} (hpos : 0 < γ₁) (hlt : γ₁ < 15)
    (hzero : riemannZeta (1 / 2 + γ₁ * I) = 0)
    (hfirst : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im|) :
    IsLeast {R : ℝ | 0 < R ∧ Kerr.TaoC8.ZeroFreeC8 R} (2 / Real.log γ₁) :=
  Kerr.TaoC8.c8_eq_lower_of_verified quasiRH (verified _) hpos hlt hzero hfirst

/-- `ζ` has a zero `1/2 + iγ` with `14 ≤ γ < 15`. -/
theorem exists_zero : ∃ γ : ℝ, 14 ≤ γ ∧ γ < 15 ∧ riemannZeta (1 / 2 + γ * I) = 0 :=
  Kerr.FirstZero.exists_zero

/-- The lowest zero ordinate `γ₁` of `ζ` exists, with `14 ≤ γ₁ < 15`. -/
theorem first_zero :
    ∃ γ₁ : ℝ, 14 ≤ γ₁ ∧ γ₁ < 15 ∧ riemannZeta (1 / 2 + γ₁ * I) = 0 ∧
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im| :=
  Kerr.FirstZero.exists_first_zero kerr_rh

/-- Tao's constant `C₈` equals `2 / log γ₁`, where `γ₁` is the lowest zero ordinate of `ζ`
and `14 ≤ γ₁ < 15`. No hypotheses. -/
theorem c8 :
    ∃ γ₁ : ℝ, 14 ≤ γ₁ ∧ γ₁ < 15 ∧ riemannZeta (1 / 2 + γ₁ * I) = 0 ∧
      (∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im|) ∧
      IsLeast {R : ℝ | 0 < R ∧ Kerr.TaoC8.ZeroFreeC8 R} (2 / Real.log γ₁) := by
  obtain ⟨γ₁, h14, h15, hz, hf⟩ := first_zero
  exact ⟨γ₁, h14, h15, hz, hf, c8_eq (by linarith) h15 hz hf⟩

end Kerr.Unconditional

#print axioms Kerr.Unconditional.kerr_rh
#print axioms Kerr.Unconditional.lindelof
#print axioms Kerr.Unconditional.mertens_growth
#print axioms Kerr.Unconditional.liouville_growth
#print axioms Kerr.Unconditional.von_koch
#print axioms Kerr.Unconditional.zeta_ne_zero_of_half_lt_re
#print axioms Kerr.Unconditional.c8_eq
#print axioms Kerr.Unconditional.exists_zero
#print axioms Kerr.Unconditional.first_zero
#print axioms Kerr.Unconditional.c8
