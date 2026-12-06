import Kerr.Zeta.ClassicalResults
import Kerr.PNT.StrongPNT

/-!
# Perron's formula, the explicit formula, von Koch

Targets (all defined in `Kerr.Zeta.ClassicalResults`, statements unchanged):
`Perron_statement`, `ExplicitFormula_statement`, `Chebyshev_bound_under_RH_statement`; and the
unconditional form `RH_iff_Chebyshev_Growth'` of `RH_iff_Chebyshev_Growth`.

## Plan (survey of what is reused)
* Rectangle contour integrals and the simple-pole residue theorem: `Kerr.PNT.Rectangle`,
  `Kerr.PNT.ResidueCalcOnRectangles` (`ResidueTheoremOnRectangleWithSimplePole`,
  `HolomorphicOn.vanishesOnRectangle`, `integral_const_div_re_add_self`,
  `RectangleIntegral'_eq_sumResiduesIn`).
* `−ζ'/ζ = ∑ Λ(n) n^{-s}` (`LogDerivativeDirichlet`, `Kerr.PNT.MediumPNT`).
* Borel–Carathéodory / Landau partial-fraction bounds for `ζ'/ζ` near `3/2 + it`
  (`LogDerivZetaFinalBound`, `FinalBound`, `ZerosBound`, `GlobalBound`, `Kerr.PNT.StrongPNT`).
* Mathlib: `deriv_riemannZeta_zero` (`ζ'(0) = −½ log 2π`), `logDeriv_riemannZeta_one_sub`
  (functional equation for `ζ'/ζ`, digamma), Jensen's inequality
  `AnalyticOnNhd.sum_divisor_le`.

Steps:
1. **Truncated Perron kernel** `K(y,c,T) = (1/2π)∫_{-T}^{T} y^{c+it}/(c+it) dt`:
   `‖K − 1‖ ≤ y^c/(πT|log y|)` (`y > 1`, rectangle to `Re s = −U`, residue `1` at `0`),
   `‖K‖ ≤ y^c/(πT|log y|)` (`y < 1`, rectangle to `Re s = U`), `K(1,c,T) = arctan(T/c)/π`.
2. **Perron** (`perron_holds`): expand `−ζ'/ζ` as a Dirichlet series, swap sum and integral,
   dominated convergence of `∑ Λ(n) K(x/n,c,T)` to `∑ Λ(n) δ(x/n) = ψ₀(x)`.
3. Truncated Perron with an error uniform in `x`; bounds for `ζ'/ζ` on vertical lines and
   horizontal segments; contour shift past `Re s = 1` (residue `x`).
4. Under RH: `ζ'/ζ ≪ log t` on `Re s ≥ 1/2 + ε` (the Landau sum over zeros in a disc of radius
   `< 1` about `3/2 + it` is empty); hence `ψ(x) − x ≪ x^{1/2+ε} log² x`, and with
   `RH_of_Chebyshev_growth` the unconditional `RH_iff_Chebyshev_Growth'`.
5. Von Koch and the explicit formula: shift further left, residues `−m x^ρ/ρ` at the zeros,
   `−log 2π` at `0`, `x^{-2k}/(2k)` at the trivial zeros; local zero counts
   `N(T+1) − N(T) ≪ log T` (Jensen) and the choice of good heights `T`.

## Status
Proved (standard axioms only):
* all four targets below;
* `perron_holds : Perron_statement` (Perron's formula for `ψ₀`, every `x > 1`, `c > 1`).
* `vonKoch : Chebyshev_bound_under_RH_statement` (RH ⇒ `|ψ(x) − x| ≤ C √x log² x`, `x ≥ 2`).
* `RH_iff_Chebyshev_Growth'` (the equivalence with no hypothesis); its forward direction
  is `EF.RH_psi_growth` (contour shift to `Re s = 1/2 + ε`), independent of von Koch.

Intermediate results, all proved: the kernel bounds `EF.kernel_gt_one`, `EF.kernel_lt_one`,
`EF.kernel_one`; truncated Perron with explicit error at half-integers `EF.perron_error_halfint`;
residue theorem with prescribed principal parts `EF.rect_principal_parts`; local structure of
`ζ'/ζ` at zeros and at `1` (`EF.logDeriv_zeta_local_zero`, `EF.logDeriv_zeta_local_one`);
the scaled Landau partial-fraction bound `EF.logDeriv_le_of_dist` and Jensen local zero counts
`EF.landau_count`, `EF.count_window`; under RH: `EF.logDerivZeta_bound_RH`, good heights
`EF.good_height_RH`, the zero sum `EF.zero_sum_RH`, the contour shift past the zeros
`EF.rect_RH_zeros`; Euler's limit for digamma `EF.tendsto_digamma` and the growth bound
`EF.norm_digamma_le` (`|ψ(s)| ≤ 2 + 9√|s|`, `Re s ≥ 1/2`); the trivial zeros
`EF.zeta_zero_of_re_nonpos` (zeros with `Re s ≤ 0` are `−2, −4, …`) and their simplicity
`EF.zeroMultiplicity_trivial`; the cotangent form of the functional equation for `ζ'/ζ`
`EF.logDeriv_zeta_reflect` and the left half-plane bound `EF.logDeriv_zeta_left`; symmetry of
multiplicities `EF.zeroMultiplicity_conj`, `EF.zeroMultiplicity_one_sub`,
`EF.zeroMultiplicity_reflect`; and the unconditional local zero count
`EF.ZeroCount_window` (`N(T+1) − N(T) ≤ C log T`, `T ≥ 3`).

* `explicitFormula_holds : ExplicitFormula_statement` (von Mangoldt's explicit formula,
  unconditional): unconditional good heights `EF.good_height` (window counts `EF.window_mult`),
  `ζ'/ζ` on whole horizontal lines `EF.logDeriv_horiz`, the full rectangle
  `[−(2K+1), 2] × [−T, T]` with residues at `1`, the nontrivial zeros, `0` (`EF.F_local_origin`)
  and `−2, …, −2K` (`EF.rect_full`), the side bounds `EF.hint_full`, `EF.vleft`, the trivial-zero
  series `EF.tendsto_triv_sum`, the bound at good heights `EF.good_identity`, and the passage to
  all heights `EF.PES_diff`.
-/

noncomputable section
open Complex Filter Topology MeasureTheory Set
open scoped Real Interval ArithmeticFunction.vonMangoldt ComplexConjugate
open Kerr.ZetaBasic

namespace Kerr.ZetaClassical
namespace EF

/-! ## The truncated Perron kernel -/

/-- The truncated Perron kernel `(1/2π) ∫_{-T}^{T} y^{c+it}/(c+it) dt`. -/
def kernel (y c T : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)

/-- Horizontal segment bound: `‖∫_a^b y^{σ+iT}/(σ+iT) dσ‖ ≤ (y^b − y^a)/(|T| log y)`. -/
lemma norm_hseg_le {y a b T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hab : a ≤ b) (hT : T ≠ 0) :
    ‖∫ σ in a..b, (y : ℂ) ^ ((σ : ℂ) + T * I) / ((σ : ℂ) + T * I)‖ ≤
      (y ^ b - y ^ a) / (|T| * Real.log y) := by
  have hT' : 0 < |T| := abs_pos.mpr hT
  have hlog : Real.log y ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact hy1 h; linarith]
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => y ^ σ / Real.log y / |T|) (y ^ σ / |T|) σ := by
    intro σ
    have := (Real.hasStrictDerivAt_const_rpow hy σ).hasDerivAt
    convert (this.div_const (Real.log y)).div_const |T| using 1
    all_goals first | rfl | field_simp
  have hcont : Continuous (fun σ : ℝ => y ^ σ / |T|) := by
    exact (continuous_const.rpow continuous_id fun _ => Or.inl hy.ne').div_const _
  calc ‖∫ σ in a..b, (y : ℂ) ^ ((σ : ℂ) + T * I) / ((σ : ℂ) + T * I)‖
      ≤ ∫ σ in a..b, y ^ σ / |T| := by
        apply intervalIntegral.norm_integral_le_of_norm_le hab
        · refine Eventually.of_forall (fun σ _ => ?_)
          rw [norm_div, norm_cpow_eq_rpow_re_of_pos hy]
          have hre : ((σ : ℂ) + T * I).re = σ := by simp
          have him : |T| ≤ ‖(σ : ℂ) + T * I‖ := by
            have := abs_im_le_norm ((σ : ℂ) + T * I); simpa using this
          rw [hre]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) hT' him
        · exact hcont.intervalIntegrable _ _
    _ = (y ^ b - y ^ a) / (|T| * Real.log y) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
          (hcont.intervalIntegrable _ _)]
        field_simp

/-- Vertical segment bound. -/
lemma norm_vseg_le {y σ T : ℝ} (hy : 0 < y) (hσ : σ ≠ 0) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, (y : ℂ) ^ ((σ : ℂ) + t * I) / ((σ : ℂ) + t * I)‖ ≤
      y ^ σ / |σ| * (2 * T) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    (C := y ^ σ / |σ|)
    (f := fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + t * I) / ((σ : ℂ) + t * I)) (fun t _ => by
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos hy]
      have hre : ((σ : ℂ) + t * I).re = σ := by simp
      have hle : |σ| ≤ ‖(σ : ℂ) + t * I‖ := by
        have := abs_re_le_norm ((σ : ℂ) + t * I); simpa using this
      rw [hre]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (abs_pos.mpr hσ) hle)
  rwa [show |T - -T| = 2 * T by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)] ]
    at this

lemma differentiable_const_cpow {y : ℝ} (hy : 0 < y) : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) :=
  fun s => (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast hy.ne'))

/-- Rectangle identity for `y > 1` (one simple pole at `0`, residue `1`). -/
lemma kernel_rect_gt_one {y c T U : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) (hU : 0 < U) :
    (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) =
      2 * π + ((∫ σ in (-U)..c, (y : ℂ) ^ ((σ : ℂ) + T * I) / ((σ : ℂ) + T * I)) -
        (∫ σ in (-U)..c, (y : ℂ) ^ ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I))) * (-I) +
        ∫ t in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + t * I) / (((-U : ℝ) : ℂ) + t * I) := by
  have hy0 : 0 < y := by linarith
  set f : ℂ → ℂ := fun s => (y : ℂ) ^ s / s with hf
  set z : ℂ := ⟨-U, -T⟩
  set w : ℂ := ⟨c, T⟩
  have hres : RectangleIntegral' f z w = 1 := by
    apply ResidueTheoremOnRectangleWithSimplePole (p := 0) (A := 1)
      (g := dslope (fun s : ℂ => (y : ℂ) ^ s) 0)
    · show -U ≤ c; linarith
    · show -T ≤ T; linarith
    · rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm]
      show (0 : ℝ) ∈ uIoo (-U) c ∧ (0 : ℝ) ∈ uIoo (-T) T
      rw [uIoo_of_le (by linarith), uIoo_of_le (by linarith)]
      exact ⟨⟨by linarith, hc⟩, ⟨by linarith, hT⟩⟩
    · exact ((differentiableOn_dslope Filter.univ_mem).2
        (differentiable_const_cpow hy0).differentiableOn).mono (subset_univ _)
    · intro s hs
      have hs0 : s ≠ 0 := hs.2
      simp only [Pi.sub_apply, hf, sub_zero]
      rw [dslope_of_ne _ hs0, slope_def_field, cpow_zero]
      field_simp
      ring
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul] at hres
  have hz1 : z.re = -U := rfl
  have hz2 : z.im = -T := rfl
  have hw1 : w.re = c := rfl
  have hw2 : w.im = T := rfl
  rw [hz1, hz2, hw1, hw2] at hres
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  rw [div_mul_eq_mul_div, one_mul, div_eq_one_iff_eq h2pi] at hres
  simp only [hf] at hres
  linear_combination (-I) * hres + ((∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))
    - 2 * π - ∫ t in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + t * I) / (((-U : ℝ) : ℂ) + t * I)) * I_sq


/-- Rectangle identity for `0 < y < 1` (no pole to the right of `Re s = c > 0`). -/
lemma kernel_rect_lt_one {y c T U : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) (hcU : c ≤ U) :
    (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) =
      (∫ t in (-T)..T, (y : ℂ) ^ ((U : ℂ) + t * I) / ((U : ℂ) + t * I)) +
      ((∫ σ in c..U, (y : ℂ) ^ ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)) -
        (∫ σ in c..U, (y : ℂ) ^ ((σ : ℂ) + T * I) / ((σ : ℂ) + T * I))) * (-I) := by
  set f : ℂ → ℂ := fun s => (y : ℂ) ^ s / s with hf
  set z : ℂ := ⟨c, -T⟩
  set w : ℂ := ⟨U, T⟩
  have hres : RectangleIntegral f z w = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := {s : ℂ | 0 < s.re}) _ ?_
    · intro s hs
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
      exact ((differentiable_const_cpow hy) s).div differentiableAt_id hs0 |>.differentiableWithinAt
    · intro s hs
      have h1 : s.re ∈ [[z.re, w.re]] := hs.1
      have : z.re = c := rfl
      rw [this, uIcc_of_le (by exact hcU)] at h1
      exact lt_of_lt_of_le hc h1.1
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul] at hres
  have hz1 : z.re = c := rfl
  have hz2 : z.im = -T := rfl
  have hw1 : w.re = U := rfl
  have hw2 : w.im = T := rfl
  rw [hz1, hz2, hw1, hw2] at hres
  simp only [hf] at hres
  linear_combination I * hres + ((∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))
    - ∫ t in (-T)..T, (y : ℂ) ^ ((U : ℂ) + t * I) / ((U : ℂ) + t * I)) * I_sq

lemma le_of_forall_le_add_div {a b K : ℝ} (h : ∀ U : ℝ, 1 ≤ U → a ≤ b + K / U) : a ≤ b := by
  have ht : Tendsto (fun U : ℝ => b + K / U) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨1, h⟩)

lemma norm_two_pi_inv : ‖(((2 * π : ℝ) : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]

/-- **Truncated Perron kernel, `y > 1`**: `‖K(y,c,T) − 1‖ ≤ y^c / (π T |log y|)`. -/
theorem kernel_gt_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖kernel y c T - 1‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  rw [abs_of_pos hlog]
  apply le_of_forall_le_add_div (K := T / π)
  intro U hU
  have hU0 : 0 < U := by linarith
  rw [kernel, kernel_rect_gt_one hy hc hT hU0]
  set Ht := ∫ σ in (-U)..c, (y : ℂ) ^ ((σ : ℂ) + T * I) / ((σ : ℂ) + T * I)
  set Hb := ∫ σ in (-U)..c, (y : ℂ) ^ ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
  set VL := ∫ t in (-T)..T, (y : ℂ) ^ (((-U : ℝ) : ℂ) + t * I) / (((-U : ℝ) : ℂ) + t * I)
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have e : ((2 * π : ℝ) : ℂ)⁻¹ * (2 * π + (Ht - Hb) * (-I) + VL) - 1 =
      ((2 * π : ℝ) : ℂ)⁻¹ * ((Ht - Hb) * (-I) + VL) := by
    field_simp; push_cast; ring
  rw [e, norm_mul, norm_two_pi_inv]
  have hHt : ‖Ht‖ ≤ y ^ c / (T * Real.log y) := by
    refine (norm_hseg_le hy0 hy.ne' (by linarith) hT.ne').trans ?_
    rw [abs_of_pos hT]
    gcongr
    linarith [Real.rpow_nonneg hy0.le (-U)]
  have hHb : ‖Hb‖ ≤ y ^ c / (T * Real.log y) := by
    refine (norm_hseg_le hy0 hy.ne' (by linarith) (by simpa using hT.ne')).trans ?_
    rw [abs_neg, abs_of_pos hT]
    gcongr
    linarith [Real.rpow_nonneg hy0.le (-U)]
  have hVL : ‖VL‖ ≤ 2 * T / U := by
    refine (norm_vseg_le hy0 (by linarith : (-U : ℝ) ≠ 0) hT.le).trans ?_
    rw [abs_neg, abs_of_pos hU0]
    have : y ^ (-U) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
    calc y ^ (-U) / U * (2 * T) ≤ 1 / U * (2 * T) := by gcongr
      _ = 2 * T / U := by ring
  have hsum : ‖(Ht - Hb) * (-I) + VL‖ ≤ 2 * (y ^ c / (T * Real.log y)) + 2 * T / U := by
    calc ‖(Ht - Hb) * (-I) + VL‖ ≤ ‖Ht - Hb‖ * ‖-I‖ + ‖VL‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (‖Ht‖ + ‖Hb‖) * 1 + ‖VL‖ := by
          rw [norm_neg, norm_I]; gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  calc (2 * π)⁻¹ * ‖(Ht - Hb) * (-I) + VL‖
      ≤ (2 * π)⁻¹ * (2 * (y ^ c / (T * Real.log y)) + 2 * T / U) := by
        gcongr
    _ = y ^ c / (π * T * Real.log y) + T / π / U := by
        field_simp

/-- **Truncated Perron kernel, `0 < y < 1`**: `‖K(y,c,T)‖ ≤ y^c / (π T |log y|)`. -/
theorem kernel_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖kernel y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hlog : Real.log y < 0 := Real.log_neg hy0 hy
  rw [abs_of_neg hlog]
  apply le_of_forall_le_add_div (K := T / π)
  intro U' hU'
  set U := max U' c with hUdef
  have hcU : c ≤ U := le_max_right _ _
  have hU'U : U' ≤ U := le_max_left _ _
  have hU0 : 0 < U := by linarith
  rw [kernel, kernel_rect_lt_one hy0 hc hT hcU]
  set Ht := ∫ σ in c..U, (y : ℂ) ^ ((σ : ℂ) + T * I) / ((σ : ℂ) + T * I)
  set Hb := ∫ σ in c..U, (y : ℂ) ^ ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
  set VR := ∫ t in (-T)..T, (y : ℂ) ^ ((U : ℂ) + t * I) / ((U : ℂ) + t * I)
  rw [norm_mul, norm_two_pi_inv]
  have key : ∀ T' : ℝ, |T'| = T → ‖∫ σ in c..U, (y : ℂ) ^ ((σ : ℂ) + T' * I) / ((σ : ℂ) + T' * I)‖
      ≤ y ^ c / (T * -Real.log y) := by
    intro T' hT'
    have hT'0 : T' ≠ 0 := by intro h; rw [h, abs_zero] at hT'; linarith
    refine (norm_hseg_le hy0 hy.ne hcU hT'0).trans ?_
    have hden : 0 < T * -Real.log y := mul_pos hT (neg_pos.2 hlog)
    rw [hT', ← neg_div_neg_eq, neg_sub, ← mul_neg]
    exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hy0.le U]) hden.le
  have hHt : ‖Ht‖ ≤ y ^ c / (T * -Real.log y) := key T (abs_of_pos hT)
  have hHb : ‖Hb‖ ≤ y ^ c / (T * -Real.log y) := key (-T) (by rw [abs_neg, abs_of_pos hT])
  have hVR : ‖VR‖ ≤ 2 * T / U' := by
    refine (norm_vseg_le hy0 hU0.ne' hT.le).trans ?_
    rw [abs_of_pos hU0]
    have : y ^ U ≤ 1 := Real.rpow_le_one hy0.le hy.le hU0.le
    calc y ^ U / U * (2 * T) ≤ 1 / U' * (2 * T) := by
          gcongr
      _ = 2 * T / U' := by ring
  have hsum : ‖VR + (Hb - Ht) * (-I)‖ ≤ 2 * (y ^ c / (T * -Real.log y)) + 2 * T / U' := by
    calc ‖VR + (Hb - Ht) * (-I)‖ ≤ ‖VR‖ + ‖Hb - Ht‖ * ‖-I‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ‖VR‖ + (‖Hb‖ + ‖Ht‖) * 1 := by
          rw [norm_neg, norm_I]; gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  calc (2 * π)⁻¹ * ‖VR + (Hb - Ht) * (-I)‖
      ≤ (2 * π)⁻¹ * (2 * (y ^ c / (T * -Real.log y)) + 2 * T / U') := by gcongr
    _ = y ^ c / (π * T * -Real.log y) + T / π / U' := by
        field_simp

/-- **Truncated Perron kernel, `y = 1`**: `K(1,c,T) = arctan(T/c)/π`. -/
theorem kernel_one {c T : ℝ} (hc : 0 < c) : kernel 1 c T = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  rw [kernel]
  simp only [ofReal_one, one_cpow]
  rw [integral_const_div_re_add_self hc.ne']
  have hL : Real.log ((-T) ^ 2 + (-c) ^ 2) = Real.log (T ^ 2 + (-c) ^ 2) := by rw [neg_sq T]
  have hA1 : Real.arctan (T / -c) = -Real.arctan (T / c) := by rw [div_neg, Real.arctan_neg]
  have hA2 : Real.arctan (-T / -c) = Real.arctan (T / c) := by rw [neg_div_neg_eq]
  rw [hL, hA1, hA2, ofReal_div, ofReal_neg]
  set A : ℂ := ((Real.arctan (T / c) : ℝ) : ℂ)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem tendsto_kernel_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T => kernel 1 c T) atTop (𝓝 (1 / 2 : ℂ)) := by
  simp_rw [kernel_one hc]
  have h : Tendsto (fun T : ℝ => Real.arctan (T / c) / π) atTop (𝓝 ((π / 2) / π)) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hc)).div_const π
  rw [show (π / 2) / π = (1 / 2 : ℝ) by field_simp] at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact (continuous_ofReal.tendsto _).comp h

theorem tendsto_kernel_gt_one {y c : ℝ} (hy : 1 < y) (hc : 0 < c) :
    Tendsto (fun T => kernel y c T) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog : 0 < |Real.log y| := abs_pos.mpr (Real.log_pos hy).ne'
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.2 ⟨1, fun T hT => kernel_gt_one hy hc (by linarith)⟩) ?_
  have : Tendsto (fun T : ℝ => y ^ c / (π * |Real.log y|) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine this.congr' (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  field_simp

theorem tendsto_kernel_lt_one {y c : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c) :
    Tendsto (fun T => kernel y c T) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.2 ⟨1, fun T hT => kernel_lt_one hy0 hy hc (by linarith)⟩) ?_
  have : Tendsto (fun T : ℝ => y ^ c / (π * |Real.log y|) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine this.congr' (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  field_simp

/-- `δ(y)`: the pointwise limit of the Perron kernel (`1`, `1/2`, `0` for `y > 1`, `= 1`, `< 1`). -/
def delta (y : ℝ) : ℂ := if 1 < y then 1 else if y = 1 then 1 / 2 else 0

theorem tendsto_kernel {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Tendsto (fun T => kernel y c T) atTop (𝓝 (delta y)) := by
  unfold delta
  split_ifs with h1 h2
  · exact tendsto_kernel_gt_one h1 hc
  · subst h2; exact tendsto_kernel_one hc
  · exact tendsto_kernel_lt_one hy (lt_of_le_of_ne (not_lt.1 h1) h2) hc

/-- A `T`-uniform bound for the kernel (`T ≥ 1`). -/
theorem norm_kernel_le {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 1 ≤ T) :
    ‖kernel y c T‖ ≤ (if 1 ≤ y then 1 else 0) + y ^ c / (π * |Real.log y|) := by
  have hT0 : 0 < T := by linarith
  have hB : 0 ≤ y ^ c / (π * |Real.log y|) :=
    div_nonneg (Real.rpow_nonneg hy.le _) (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  have hdiv : y ^ c / (π * T * |Real.log y|) ≤ y ^ c / (π * |Real.log y|) := by
    rcases eq_or_ne (Real.log y) 0 with h | h
    · simp [h]
    · have hl : 0 < |Real.log y| := abs_pos.mpr h
      apply div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (by positivity)
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hl.le) (sub_nonneg.2 hT)]
  rcases lt_trichotomy y 1 with h | h | h
  · rw [if_neg (not_le.2 h), zero_add]
    exact (kernel_lt_one hy h hc hT0).trans hdiv
  · subst h
    rw [if_pos le_rfl, kernel_one hc, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 < Real.arctan (T / c) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_pos hT0 hc)
    have h2 := Real.arctan_lt_pi_div_two (T / c)
    rw [abs_of_pos (div_pos h1 Real.pi_pos)]
    have : Real.arctan (T / c) / π ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_pos]
    linarith
  · rw [if_pos h.le]
    calc ‖kernel y c T‖ ≤ ‖kernel y c T - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ y ^ c / (π * T * |Real.log y|) + 1 := by
          rw [norm_one]; gcongr; exact kernel_gt_one h hc hT0
      _ ≤ _ := by linarith

/-! ## Perron's formula for `ψ₀` -/

lemma vonMangoldt_term_eq {x : ℝ} (hx : 0 < x) (n : ℕ) (s : ℂ) :
    (Λ n : ℂ) / (n : ℂ) ^ s * ((x : ℂ) ^ s / s) = (Λ n : ℂ) * (((x / n : ℝ) : ℂ) ^ s / s) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    rw [ofReal_div, div_cpow_ofReal_nonneg hx.le hn.le, ofReal_natCast]
    have : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push_neg; intro h'; exact absurd h' (by exact_mod_cast h.ne')
    field_simp

lemma norm_vonMangoldt_term_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (n : ℕ) (t : ℝ) :
    ‖(Λ n : ℂ) * (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))‖ ≤
      x ^ c / c * ‖(Λ n : ℂ) / (n : ℂ) ^ (c : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    have hxn : 0 < x / n := div_pos hx hn
    rw [norm_mul, norm_div, norm_div, norm_cpow_eq_rpow_re_of_pos hxn,
      norm_natCast_cpow_of_pos h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    have hcn : c ≤ ‖(c : ℂ) + t * I‖ := by
      have := abs_re_le_norm ((c : ℂ) + t * I); simp at this; linarith [le_abs_self c]
    rw [Real.div_rpow hx.le hn.le]
    have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    have hnc : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn c
    have hxc : 0 ≤ x ^ c := Real.rpow_nonneg hx.le c
    calc Λ n * (x ^ c / (n : ℝ) ^ c / ‖(c : ℂ) + t * I‖)
        ≤ Λ n * (x ^ c / (n : ℝ) ^ c / c) := by gcongr
      _ = x ^ c / c * (Λ n / (n : ℝ) ^ c) := by ring

lemma summable_vonMangoldt_norm {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ‖(Λ n : ℂ) / (n : ℂ) ^ (c : ℂ)‖) :=
  (vonMangoldtLSeriesSummable (s := (c : ℂ)) (by simpa using hc)).norm

/-- `PerronTruncated` as a series of truncated kernels. -/
theorem perronTruncated_eq_tsum {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 ≤ T) :
    PerronTruncated x c T = ∑' n : ℕ, (Λ n : ℂ) * kernel (x / n) c T := by
  have hc0 : 0 < c := by linarith
  set F : ℕ → ℝ → ℂ := fun n t =>
    (Λ n : ℂ) * (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) with hF
  have hs0 : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hpt : ∀ t : ℝ, (-(deriv riemannZeta ((c : ℂ) + t * I))) / riemannZeta ((c : ℂ) + t * I) *
      ((x : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) = ∑' n, F n t := by
    intro t
    rw [LogDerivativeDirichlet _ (by simpa using hc), ← tsum_mul_right]
    exact tsum_congr fun n => vonMangoldt_term_eq hx n _
  have hcont : ∀ n, Continuous (F n) := by
    intro n
    refine continuous_const.mul (Continuous.div ?_ (by fun_prop) hs0)
    exact (by fun_prop : Continuous fun t : ℝ => (c : ℂ) + t * I).const_cpow (Or.inr hs0)
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioc (-T) T)) :=
    fun n => (hcont n).integrableOn_Ioc
  have hsum : Summable fun n => ∫ t, ‖F n t‖ ∂(volume.restrict (Ioc (-T) T)) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_vonMangoldt_norm hc).mul_left (x ^ c / c * (2 * T)))
    calc ∫ t, ‖F n t‖ ∂(volume.restrict (Ioc (-T) T))
        ≤ ∫ t, x ^ c / c * ‖(Λ n : ℂ) / (n : ℂ) ^ (c : ℂ)‖ ∂(volume.restrict (Ioc (-T) T)) :=
          integral_mono (hint n).norm (integrable_const _)
            (fun t => norm_vonMangoldt_term_le hx hc0 n t)
      _ = x ^ c / c * (2 * T) * ‖(Λ n : ℂ) / (n : ℂ) ^ (c : ℂ)‖ := by
          rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
            show T - -T = 2 * T by ring, max_eq_left (by linarith)]
          ring
  unfold PerronTruncated kernel
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [intervalIntegral.integral_of_le (by linarith), hF]
  simp only
  rw [integral_const_mul]
  ring

/-- `ψ₀(x) = ∑ Λ(n) δ(x/n)`. -/
theorem psi0_eq_tsum {x : ℝ} (hx : 1 < x) :
    ((ChebyshevPsi0 x : ℝ) : ℂ) = ∑' n : ℕ, (Λ n : ℂ) * delta (x / n) := by
  set N := ⌊x⌋.toNat with hN
  have hx0 : 0 < x := by linarith
  have hfl : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0.le
  have hNx : (N : ℝ) ≤ x := by
    rw [hN]; have := Int.floor_le x
    rw [← Int.toNat_of_nonneg hfl] at this; exact_mod_cast this
  have hNx' : x < N + 1 := by
    rw [hN]; have := Int.lt_floor_add_one x
    rw [← Int.toNat_of_nonneg hfl] at this; exact_mod_cast this
  have hsupp : ∀ n ∉ Finset.range (N + 1), (Λ n : ℂ) * delta (x / n) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : x < n := by
      have : ((N + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this; linarith
    have hn0 : (0 : ℝ) < n := by linarith
    have : x / n < 1 := (div_lt_one hn0).2 hn'
    simp [delta, not_lt.2 this.le, this.ne]
  rw [tsum_eq_sum hsupp]
  have hpsi : ChebyshevPsi x = ∑ n ∈ Finset.range (N + 1), Λ n := by
    unfold ChebyshevPsi vonMangoldt
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · subst h; simp
    · rfl
  by_cases hint : ((⌊x⌋ : ℤ) : ℝ) = x
  · -- `x = N` is an integer
    have hxN : x = N := by
      rw [← hint, hN]; exact_mod_cast (Int.toNat_of_nonneg hfl).symm
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := hxN ▸ hx
      exact_mod_cast this.le
    unfold ChebyshevPsi0
    rw [if_pos hint, hpsi, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : delta (x / N) = 1 / 2 := by
      rw [hxN, div_self (by positivity)]; simp [delta]
    have hrest : ∀ n ∈ Finset.range N, (Λ n : ℂ) * delta (x / n) = Λ n := by
      intro n hn
      rw [Finset.mem_range] at hn
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
        have : (n : ℝ) < x := by rw [hxN]; exact_mod_cast hn
        have h1 : 1 < x / n := (one_lt_div hn0).2 this
        simp [delta, h1]
    rw [Finset.sum_congr rfl hrest, hlast]
    rw [← hN, show vonMangoldt N = Λ N from if_neg (by omega)]
    push_cast
    ring
  · have hrest : ∀ n ∈ Finset.range (N + 1), (Λ n : ℂ) * delta (x / n) = Λ n := by
      intro n hn
      rw [Finset.mem_range] at hn
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
        have hle : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
        have hne : (n : ℝ) ≠ x := by
          intro h; apply hint
          have : ⌊x⌋ = (n : ℤ) := by rw [← h]; exact Int.floor_natCast n
          rw [this, ← h]; norm_cast
        have : (n : ℝ) < x := lt_of_le_of_ne (hle.trans hNx) hne
        have h1 : 1 < x / n := (one_lt_div hn0).2 this
        simp [delta, h1]
    unfold ChebyshevPsi0
    rw [if_neg hint, hpsi, Finset.sum_congr rfl hrest]
    push_cast
    ring

end EF

/-- **Perron's formula for `ψ₀`** (the target `Perron_statement`): for `x > 1`, `c > 1`,
`(1/2π) ∫_{-T}^{T} (−ζ'/ζ)(c+it) x^{c+it}/(c+it) dt → ψ₀(x)` as `T → ∞`. -/
theorem perron_holds : Perron_statement := by
  open EF in
  intro x hx c hc
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by linarith
  rw [psi0_eq_tsum hx]
  have heq : (fun T => PerronTruncated x c T) =ᶠ[atTop]
      fun T => ∑' n : ℕ, (Λ n : ℂ) * kernel (x / n) c T :=
    eventually_atTop.2 ⟨0, fun T hT => perronTruncated_eq_tsum hx0 hc hT⟩
  refine Tendsto.congr' heq.symm ?_
  set M : ℕ → ℝ := fun n =>
    Λ n * ((if 1 ≤ x / n then 1 else 0) + (x / n) ^ c / (π * |Real.log (x / n)|)) with hM
  refine tendsto_tsum_of_dominated_convergence (bound := M) ?_ ?_ ?_
  · -- summability of the bound
    obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * x ≤ K := exists_nat_ge (2 * x)
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_vonMangoldt_norm hc).mul_left (x ^ c / (π * Real.log 2))) ?_
    refine eventually_atTop.2 ⟨K + 1, fun n hn => ?_⟩
    have hnK : (2 * x : ℝ) < n := by
      have : ((K + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this; linarith
    have hn0 : (0 : ℝ) < n := by linarith
    have hn : 0 < n := by exact_mod_cast hn0
    have hxn : x / n < 1 := (div_lt_one hn0).2 (by linarith)
    have hxn0 : 0 < x / n := div_pos hx0 hn0
    have hlog : Real.log 2 ≤ |Real.log (x / n)| := by
      rw [abs_of_neg (Real.log_neg hxn0 hxn), ← Real.log_inv, inv_div]
      exact Real.log_le_log (by norm_num) ((le_div_iff₀ hx0).2 (by linarith))
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hM]; simp only [if_neg (not_le.2 hxn), zero_add]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (div_nonneg (Real.rpow_nonneg hxn0.le _) (by positivity))), norm_div,
      norm_natCast_cpow_of_pos hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [ofReal_re]
    rw [Real.div_rpow hx0.le hn0.le]
    have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    have hnc : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn0 c
    have hxc : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le c
    calc Λ n * (x ^ c / (n : ℝ) ^ c / (π * |Real.log (x / n)|))
        ≤ Λ n * (x ^ c / (n : ℝ) ^ c / (π * Real.log 2)) := by
          gcongr
      _ = x ^ c / (π * Real.log 2) * (Λ n / (n : ℝ) ^ c) := by ring
  · intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast h
      exact (tendsto_kernel (div_pos hx0 hn0) hc0).const_mul _
  · refine eventually_atTop.2 ⟨1, fun T hT n => ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [hM]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hM]
      exact mul_le_mul_of_nonneg_left (norm_kernel_le (div_pos hx0 hn0) hc0 hT)
        ArithmeticFunction.vonMangoldt_nonneg

namespace EF

/-! ## Truncated Perron with an explicit error at half-integers (`c = 2`) -/

/-- `∑ Λ(n)/n²`. -/
def S2 : ℝ := ∑' n : ℕ, ‖(Λ n : ℂ) / (n : ℂ) ^ ((2 : ℝ) : ℂ)‖

lemma S2_nonneg : 0 ≤ S2 := tsum_nonneg fun _ => norm_nonneg _

/-- At a half-integer `x = N + 1/2`, `|log (x/n)| ≥ 1/(4x)` for every `n ≥ 1`. -/
lemma halfint_log_bound {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    1 / (4 * ((N : ℝ) + 1 / 2)) ≤ |Real.log (((N : ℝ) + 1 / 2) / n)| := by
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rcases le_or_gt (n : ℝ) N with h | h
  · -- `n ≤ N < x`: `log(x/n) ≥ 1 − n/x ≥ 1/(2x)`
    have hxn : 1 < x / n := (one_lt_div hn0).2 (by linarith)
    rw [abs_of_pos (Real.log_pos hxn)]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn0)
    rw [inv_div] at h1
    have h2 : 1 / (4 * x) ≤ 1 - n / x := by
      rw [div_le_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, mul_comm (n : ℝ) (4 * x),
        mul_div_assoc, show (4 * x * ((n : ℝ) / x)) = 4 * n by field_simp]
      linarith
    linarith
  · -- `n ≥ N + 1 > x`: `−log(x/n) ≥ 1 − x/n ≥ 1/(2n) ≥ ...`
    have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast (show N + 1 ≤ n by exact_mod_cast h)
    have hxn : x / n < 1 := (div_lt_one hn0).2 (by linarith)
    rw [abs_of_neg (Real.log_neg (div_pos hx0 hn0) hxn)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hn0)
    have h2 : 1 / (4 * x) ≤ 1 - x / n := by
      rw [show 1 - x / n = (n - x) / n by field_simp, div_le_div_iff₀ (by positivity) hn0]
      nlinarith
    linarith

lemma delta_halfint {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ((N : ℝ) + 1 / 2) / n ≠ 1 := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_one_iff_eq hn0.ne'] at h
  have : (2 * N + 1 : ℤ) = 2 * n := by
    have : (2 * (N : ℝ) + 1) = 2 * n := by linarith
    exact_mod_cast this
  omega

/-- Termwise Perron error at a half-integer. -/
lemma norm_term_error_halfint {N n : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) :
    ‖(Λ n : ℂ) * (kernel (((N : ℝ) + 1 / 2) / n) 2 T - delta (((N : ℝ) + 1 / 2) / n))‖ ≤
      4 * ((N : ℝ) + 1 / 2) ^ 3 / (π * T) * ‖(Λ n : ℂ) / (n : ℂ) ^ ((2 : ℝ) : ℂ)‖ := by
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hn' : 1 ≤ n := hn
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < x / n := div_pos hx0 hn0
  have hlog := halfint_log_bound hN hn'
  rw [← hx] at hlog
  have hlogpos : 0 < |Real.log (x / n)| := lt_of_lt_of_le (by positivity) hlog
  have hK : ‖kernel (x / n) 2 T - delta (x / n)‖ ≤ (x / n) ^ (2 : ℝ) / (π * T * |Real.log (x / n)|) := by
    rcases lt_or_gt_of_ne (delta_halfint hN hn') with h | h
    · rw [← hx] at h
      have : delta (x / n) = 0 := by
        simp [delta, not_lt.2 h.le, h.ne]
      rw [this, sub_zero]; exact kernel_lt_one hy0 h two_pos hT
    · rw [← hx] at h
      have : delta (x / n) = 1 := by simp [delta, h]
      rw [this]; exact kernel_gt_one h two_pos hT
  have hK' : ‖kernel (x / n) 2 T - delta (x / n)‖ ≤ (x / n) ^ (2 : ℝ) * (4 * x) / (π * T) := by
    refine hK.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 1 ≤ 4 * x * |Real.log (x / n)| := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 4 * x)
      rwa [mul_one_div_cancel (by positivity)] at this
    have hy2 : 0 ≤ (x / n) ^ (2 : ℝ) := by positivity
    have hpT : 0 < π * T := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hy2 hpT.le)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_div, norm_natCast_cpow_of_pos hn,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simp only [ofReal_re]
  have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  calc Λ n * ‖kernel (x / n) 2 T - delta (x / n)‖
      ≤ Λ n * ((x / n) ^ (2 : ℝ) * (4 * x) / (π * T)) := by gcongr
    _ = 4 * x ^ 3 / (π * T) * (Λ n / (n : ℝ) ^ (2 : ℝ)) := by
        rw [Real.div_rpow hx0.le hn0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        field_simp

lemma summable_delta_terms (x : ℝ) : Summable fun n : ℕ => (Λ n : ℂ) * delta (x / n) := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌈|x|⌉₊ + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have hn' : |x| < n := by
    have := Nat.le_ceil |x|
    have : ((⌈|x|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg x) hn'
  have : x / n < 1 := (div_lt_one hn0).2 (lt_of_le_of_lt (le_abs_self x) hn')
  simp [delta, not_lt.2 this.le, this.ne]

/-- **Truncated Perron formula with explicit error at half-integers**: for `x = N + 1/2`,
`N ≥ 1`, `T > 0`, `‖PerronTruncated x 2 T − ψ(x)‖ ≤ 4 x³ S₂ / (π T)`. -/
theorem perron_error_halfint {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) :
    ‖PerronTruncated ((N : ℝ) + 1 / 2) 2 T - (ChebyshevPsi ((N : ℝ) + 1 / 2) : ℂ)‖ ≤
      4 * ((N : ℝ) + 1 / 2) ^ 3 / (π * T) * S2 := by
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  -- `ψ₀ = ψ` at a non-integer
  have hpsi0 : ChebyshevPsi0 x = ChebyshevPsi x := by
    unfold ChebyshevPsi0
    rw [if_neg, sub_zero]
    intro h
    have : ⌊x⌋ = N := by
      rw [hx, Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this] at h; push_cast at h; linarith
  have hsumE : Summable fun n : ℕ => (Λ n : ℂ) * (kernel (x / n) 2 T - delta (x / n)) :=
    Summable.of_norm_bounded ((summable_vonMangoldt_norm one_lt_two).mul_left _)
      (fun n => norm_term_error_halfint hN hT)
  have hsplit : PerronTruncated x 2 T - (ChebyshevPsi x : ℂ) =
      ∑' n : ℕ, (Λ n : ℂ) * (kernel (x / n) 2 T - delta (x / n)) := by
    rw [perronTruncated_eq_tsum hx0 one_lt_two hT.le, ← hpsi0, psi0_eq_tsum hx1]
    have hK : ∑' n : ℕ, (Λ n : ℂ) * kernel (x / n) 2 T = ∑' n : ℕ,
        ((Λ n : ℂ) * (kernel (x / n) 2 T - delta (x / n)) + (Λ n : ℂ) * delta (x / n)) :=
      tsum_congr fun n => by ring
    rw [hK, hsumE.tsum_add (summable_delta_terms x)]
    ring
  rw [hsplit]
  refine (norm_tsum_le_tsum_norm hsumE.norm).trans ?_
  rw [S2, ← tsum_mul_left]
  exact hsumE.norm.tsum_le_tsum (fun n => norm_term_error_halfint hN hT)
    ((summable_vonMangoldt_norm one_lt_two).mul_left _)

/-! ## `ζ'/ζ` under RH on `Re s ≥ 1/2 + ε` -/

lemma zeta_ne_zero_of_RH (hRH : RiemannHypothesis') {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro h
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 h
  · have := hRH s ⟨h, by linarith, by linarith⟩
    unfold IsOnCriticalLine at this; linarith

/-- **Under RH, `‖ζ'/ζ(σ+it)‖ ≤ K log|t|` for `1/2 + ε ≤ σ ≤ 2`, `|t| ≥ 2`.** The Landau
partial-fraction bound `LogDerivZetaFinalBound` about `3/2 + it` (radius `< 1`) has an empty
sum over zeros, since under RH every zero is at distance `≥ 1` from `3/2 + it`. -/
theorem logDerivZeta_bound_RH (hRH : RiemannHypothesis') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K > 0, ∀ σ t : ℝ, 1 / 2 + ε ≤ σ → σ ≤ 2 → 2 ≤ |t| →
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ K * Real.log |t| := by
  set r' : ℝ := 1 - ε
  set r : ℝ := 1 - ε / 2
  set R' : ℝ := 1 - ε / 4
  set R : ℝ := 1 - ε / 8
  obtain ⟨C, hC, hb⟩ := LogDerivZetaFinalBound (r' := r') (r := r) (R' := R') (R := R)
    (by simp only [r']; linarith) (by simp only [r', r]; linarith) (by simp only [r]; linarith)
    (by simp only [r, R']; linarith) (by simp only [R', R]; linarith) (by simp only [R]; linarith)
  set A : ℝ := 16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))
  have hR'0 : 0 < R' := by simp only [R']; linarith
  have hRR' : R' < R := by simp only [R', R]; linarith
  have hA : 0 < A := by
    have h1 : 0 < r - r' := by simp only [r, r']; linarith
    have h2 : 0 < R ^ 2 / R' - R' := by
      rw [sub_pos, lt_div_iff₀ hR'0]; nlinarith
    have h3 : 0 < Real.log (R / R') := Real.log_pos ((one_lt_div hR'0).2 hRR')
    positivity
  refine ⟨A * C, mul_pos hA hC, fun σ t hσ hσ2 ht => ?_⟩
  set f : ℂ → ℂ := fun z => riemannZeta (z + 3 / 2 + I * t) with hf
  have hfin := ZetaShiftFiniteZeros ht hf
  set z : ℂ := ((σ - 3 / 2 : ℝ) : ℂ)
  have hz : z + 3 / 2 + I * t = σ + t * I := by simp only [z]; push_cast; ring
  have hzball : z ∈ Metric.closedBall (0 : ℂ) r' := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    simp only [r']; constructor <;> linarith
  have hzre : 1 / 2 < (σ + t * I : ℂ).re := by simp; linarith
  have hznot : z ∉ SetOfZeros R' f := by
    rintro ⟨-, h0⟩
    simp only [hf, hz] at h0
    exact zeta_ne_zero_of_RH hRH hzre h0
  have hempty : (finiteSetOfZeros_mono (show r < 1 by simp only [r]; linarith) hfin).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρr, hρ0⟩ := hρ
    simp only [hf] at hρ0
    apply zeta_ne_zero_of_RH hRH _ hρ0
    have : -r ≤ ρ.re := by
      have := neg_abs_le ρ.re; have := (abs_re_le_norm ρ).trans hρr; linarith
    simp only [add_re, I_re, mul_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, sub_zero]
    norm_num; simp only [r] at this; linarith
  have key := hb t ht hfin z ⟨hzball, hznot⟩
  rw [hempty, Finset.sum_empty, sub_zero] at key
  have hderiv : deriv f z = deriv riemannZeta (σ + t * I) := by
    have : f = fun w => riemannZeta (w + (3 / 2 + I * t)) := by
      funext w; simp only [hf, add_assoc]
    rw [this, deriv_comp_add_const, ← add_assoc, hz]
  have hfz : f z = riemannZeta (σ + t * I) := by simp only [hf, hz]
  rw [hderiv] at key
  beta_reduce at key
  rw [hz] at key
  calc _ ≤ A * (C * Real.log |t|) := key
    _ = A * C * Real.log |t| := by ring

/-- Under RH, `ζ'/ζ` is bounded on the segment `σ₁ + it`, `|t| ≤ 2`, for `1/2 < σ₁ < 1`. -/
theorem logDerivZeta_bound_short (hRH : RiemannHypothesis') {σ₁ : ℝ} (hσ : 1 / 2 < σ₁)
    (hσ1 : σ₁ < 1) :
    ∃ B ≥ 0, ∀ t : ℝ, |t| ≤ 2 →
      ‖deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I)‖ ≤ B := by
  have hcont : ContinuousOn (fun t : ℝ =>
      deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I)) (Icc (-2) 2) := by
    intro t _
    have hne : (σ₁ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hre : 1 / 2 < ((σ₁ : ℂ) + t * I).re := by simp; linarith
    have hg : ContinuousAt (fun t : ℝ => (σ₁ : ℂ) + t * I) t := by fun_prop
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => deriv riemannZeta ((σ₁ : ℂ) + t * I)) t :=
      ContinuousAt.comp (g := deriv riemannZeta) (differentiableAt_deriv_riemannZeta hne).continuousAt hg
    have h2 : ContinuousAt (fun t : ℝ => riemannZeta ((σ₁ : ℂ) + t * I)) t :=
      ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt hg
    exact h1.div h2 (zeta_ne_zero_of_RH hRH hre)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right _ _, fun t ht => (hB t ⟨by linarith [neg_abs_le t],
    by linarith [le_abs_self t]⟩).trans (le_max_left _ _)⟩

/-! ## The contour shift under RH -/

/-- The Perron integrand `−ζ'/ζ(s) · x^s/s`. -/
def F (x : ℝ) (s : ℂ) : ℂ := (-(deriv riemannZeta s)) / riemannZeta s * ((x : ℂ) ^ s / s)

/-- **Contour shift under RH**: the rectangle `[σ₁, 2] × [−T, T]` contains only the pole at
`s = 1` (residue `x`). -/
theorem rect_RH (hRH : RiemannHypothesis') {x σ₁ T : ℝ} (hx : 0 < x) (hσ : 1 / 2 < σ₁)
    (hσ1 : σ₁ < 1) (hT : 0 < T) :
    (∫ t in (-T)..T, F x ((2 : ℝ) + t * I)) = 2 * π * x + (∫ t in (-T)..T, F x (σ₁ + t * I)) +
      ((∫ σ in σ₁..2, F x (σ + T * I)) - ∫ σ in σ₁..2, F x (σ + (-T : ℝ) * I)) * (-I) := by
  obtain ⟨U, hU, hbdd⟩ := riemannZetaLogDerivResidue
  set h : ℂ → ℂ := -(deriv riemannZeta / riemannZeta) - fun s => (s - 1)⁻¹ with hh
  set W : Set ℂ := interior U ∩ {s | 1 / 2 < s.re} with hW
  have hWo : IsOpen W := isOpen_interior.inter (isOpen_lt continuous_const continuous_re)
  have hW1 : W ∈ 𝓝 (1 : ℂ) := hWo.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hU, by simp; norm_num⟩
  have hdiffh : ∀ s : ℂ, s ≠ 1 → 1 / 2 < s.re → DifferentiableAt ℂ h s := by
    intro s hs1 hs
    have h1 : DifferentiableAt ℂ (deriv riemannZeta / riemannZeta) s :=
      (differentiableAt_deriv_riemannZeta hs1).div (differentiableAt_riemannZeta hs1)
        (zeta_ne_zero_of_RH hRH hs)
    exact h1.neg.sub ((differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.2 hs1))
  have hg0 := Complex.differentiableOn_update_limUnder_of_bddAbove hW1
    (fun s hs => (hdiffh s hs.2 hs.1.2).differentiableWithinAt)
    (hbdd.mono (image_mono (sdiff_subset_sdiff_left (inter_subset_left.trans interior_subset))))
  set g0 := Function.update h 1 (limUnder (𝓝[≠] (1 : ℂ)) h) with hg0def
  have hg0at : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ g0 s := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1; exact hg0.differentiableAt hW1
    · refine (hdiffh s hs1 hs).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hs1] with w hw
      simp [hg0def, Function.update_of_ne hw]
  set φ : ℂ → ℂ := fun s => (x : ℂ) ^ s / s with hφ
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hφd : DifferentiableOn ℂ φ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
    exact ((differentiableAt_id.const_cpow (Or.inl hxne)).div differentiableAt_id hs0)
      |>.differentiableWithinAt
  have hHo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hdsl := (differentiableOn_dslope (hHo.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp))).2 hφd
  set g : ℂ → ℂ := fun s => g0 s * φ s + dslope φ 1 s with hg
  set z : ℂ := ⟨σ₁, -T⟩
  set w : ℂ := ⟨2, T⟩
  have hres : RectangleIntegral' (F x) z w = x := by
    apply ResidueTheoremOnRectangleWithSimplePole (p := 1) (A := (x : ℂ)) (g := g)
    · show σ₁ ≤ 2; linarith
    · show -T ≤ T; linarith
    · rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm]
      show (1 : ℝ) ∈ uIoo σ₁ 2 ∧ (0 : ℝ) ∈ uIoo (-T) T
      rw [uIoo_of_le (by linarith), uIoo_of_le (by linarith)]
      exact ⟨⟨hσ1, by norm_num⟩, ⟨by linarith, hT⟩⟩
    · intro s hs
      have hre : σ₁ ≤ s.re := by
        have h1 : s.re ∈ [[z.re, w.re]] := hs.1
        have : z.re = σ₁ := rfl
        have : w.re = 2 := rfl
        rw [‹z.re = σ₁›, this, uIcc_of_le (by linarith)] at h1; exact h1.1
      have hs' : 1 / 2 < s.re := by linarith
      have hs0 : 0 < s.re := by linarith
      exact ((hg0at s hs').mul (hφd.differentiableAt (hHo.mem_nhds hs0))
        |>.add (hdsl.differentiableAt (hHo.mem_nhds hs0))).differentiableWithinAt
    · intro s hs
      have hs1 : s ≠ 1 := hs.2
      simp only [Pi.sub_apply, hg, hg0def, Function.update_of_ne hs1, hh, F, hφ]
      rw [dslope_of_ne _ hs1, slope_def_field, cpow_one, div_one]
      have : s - 1 ≠ 0 := sub_ne_zero.2 hs1
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
      field_simp
      ring
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul] at hres
  have hz1 : z.re = σ₁ := rfl
  have hz2 : z.im = -T := rfl
  have hw1 : w.re = 2 := rfl
  have hw2 : w.im = T := rfl
  rw [hz1, hz2, hw1, hw2] at hres
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff h2pi] at hres
  linear_combination (-I) * hres + ((∫ t in (-T)..T, F x ((2 : ℝ) + t * I))
    - 2 * π * x - ∫ t in (-T)..T, F x (σ₁ + t * I)) * I_sq

/-! ## Integral bounds -/

lemma integral_inv_one_add_abs {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, (1 + |t|)⁻¹ = 2 * Real.log (1 + T) := by
  have hc : Continuous fun t : ℝ => (1 + |t|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ (fun t => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne')
  have hpos : ∫ t in (0 : ℝ)..T, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    have e : ∫ t in (0 : ℝ)..T, (1 + |t|)⁻¹ = ∫ t in (0 : ℝ)..T, (1 + t)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      simp only [abs_of_nonneg ht.1]
    rw [e, intervalIntegral.integral_comp_add_left (fun t => t⁻¹), add_zero,
      integral_inv_of_pos one_pos (by linarith), div_one]
  have hneg : ∫ t in (-T)..0, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    rw [← hpos, ← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp only [neg_zero, abs_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hneg, hpos]
  ring

/-- Absorbing lower-order terms into `P · L²` (`P ≥ 1`, `L ≥ L₀ > 0`). -/
lemma absorb_terms {a b c d P L L0 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hP : 1 ≤ P) (hL0 : 0 < L0) (hL : L0 ≤ L) :
    a + b * P * L + c * P * L ^ 2 + d * L ≤ (a / L0 ^ 2 + b / L0 + c + d / L0) * (P * L ^ 2) := by
  have hL' : 0 < L := lt_of_lt_of_le hL0 hL
  have hPL : 0 ≤ P * L := by positivity
  have h1 : a ≤ a / L0 ^ 2 * (P * L ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : L0 ^ 2 ≤ P * L ^ 2 := by nlinarith
    nlinarith
  have h2 : b * P * L ≤ b / L0 * (P * L ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    have : P * L * L0 ≤ P * L ^ 2 := by nlinarith
    nlinarith
  have h4 : d * L ≤ d / L0 * (P * L ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    have : L * L0 ≤ P * L ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-! ## RH ⇒ `ψ(x) − x ≪ x^{1/2+ε} log² x` -/

lemma norm_F_le {x σ t : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    ‖F x (σ + t * I)‖ ≤ ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ * x ^ σ /
      max σ |t| := by
  have hn : max σ |t| ≤ ‖(σ : ℂ) + t * I‖ := by
    refine max_le ?_ ?_
    · have := abs_re_le_norm ((σ : ℂ) + t * I); simp at this; linarith [le_abs_self σ]
    · have := abs_im_le_norm ((σ : ℂ) + t * I); simpa using this
  have hm : 0 < max σ |t| := lt_max_of_lt_left hσ
  have e : ‖F x (σ + t * I)‖ = ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ *
      (x ^ σ / ‖(σ : ℂ) + t * I‖) := by
    rw [F, neg_div, neg_mul, norm_neg, norm_mul, norm_div ((x : ℂ) ^ _),
      norm_cpow_eq_rpow_re_of_pos hx]
    simp
  rw [e, mul_div_assoc]
  gcongr

/-- Under RH: the left vertical integral is `≪ x^{σ₁} log² T`. -/
theorem vint_bound_RH (hRH : RiemannHypothesis') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ A ≥ 0, ∀ x T : ℝ, 1 ≤ x → 2 ≤ T →
      ‖∫ t in (-T)..T, F x ((1 / 2 + ε : ℝ) + t * I)‖ ≤
        A * x ^ (1 / 2 + ε) * (1 + Real.log T) * Real.log (1 + T) := by
  set σ₁ : ℝ := 1 / 2 + ε with hσ₁
  obtain ⟨K, hK, hKb⟩ := logDerivZeta_bound_RH hRH hε hε1
  obtain ⟨B, hB, hBb⟩ := logDerivZeta_bound_short hRH (σ₁ := σ₁) (by linarith) (by linarith)
  refine ⟨6 * (2 * B + K), by positivity, fun x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hσ0 : 0 < σ₁ := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hpt : ∀ t ∈ Ι (-T) T, ‖F x (σ₁ + t * I)‖ ≤
      3 * (2 * B + K * Real.log T) * x ^ σ₁ * (1 + |t|)⁻¹ := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    have htT : |t| ≤ T := abs_le.2 ⟨ht.1.le, ht.2⟩
    have hxs : 0 ≤ x ^ σ₁ := Real.rpow_nonneg hx0.le _
    refine (norm_F_le hx0 hσ0).trans ?_
    have h1t : 0 < 1 + |t| := by positivity
    rcases le_or_gt |t| 2 with h2 | h2
    · have hz := hBb t h2
      have hm : 1 / 2 ≤ max σ₁ |t| := le_max_of_le_left (by linarith)
      calc ‖deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I)‖ * x ^ σ₁ / max σ₁ |t|
          ≤ B * x ^ σ₁ / (1 / 2) := by gcongr
        _ = 2 * B * x ^ σ₁ := by ring
        _ ≤ 3 * (2 * B + K * Real.log T) * x ^ σ₁ * (1 + |t|)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ h1t]
          have : 0 ≤ K * Real.log T := by positivity
          nlinarith [mul_nonneg hB hxs, mul_nonneg this hxs]
    · have hz := hKb σ₁ t le_rfl (by linarith) h2.le
      have hlt : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith) htT
      have hm : |t| ≤ max σ₁ |t| := le_max_right _ _
      calc ‖deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I)‖ * x ^ σ₁ / max σ₁ |t|
          ≤ K * Real.log T * x ^ σ₁ / |t| := by
            gcongr; exact hz.trans (by gcongr)
        _ ≤ 3 * (2 * B + K * Real.log T) * x ^ σ₁ * (1 + |t|)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) h1t]
          have : 0 ≤ K * Real.log T * x ^ σ₁ := by positivity
          nlinarith [mul_nonneg hB hxs]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T ≤ T)
    (Eventually.of_forall fun t ht => hpt t (by rw [uIoc_of_le (by linarith)]; exact ht))
    ((((continuous_const.add continuous_abs).inv₀ (fun t => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne')).const_mul
      (3 * (2 * B + K * Real.log T) * x ^ σ₁)).intervalIntegrable (-T) T)
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_abs (by linarith)] at hint
  refine hint.trans ?_
  have hlog1 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hxs : 0 ≤ x ^ σ₁ := Real.rpow_nonneg hx0.le _
  have : 2 * B + K * Real.log T ≤ (2 * B + K) * (1 + Real.log T) := by nlinarith
  calc 3 * (2 * B + K * Real.log T) * x ^ σ₁ * (2 * Real.log (1 + T))
      ≤ 3 * ((2 * B + K) * (1 + Real.log T)) * x ^ σ₁ * (2 * Real.log (1 + T)) := by gcongr
    _ = 6 * (2 * B + K) * x ^ σ₁ * (1 + Real.log T) * Real.log (1 + T) := by ring

/-- Under RH: the horizontal integrals are `≪ x² log T / T`. -/
theorem hint_bound_RH (hRH : RiemannHypothesis') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K > 0, ∀ x T T' : ℝ, 1 ≤ x → 2 ≤ T → |T'| = T →
      ‖∫ σ in (1 / 2 + ε : ℝ)..2, F x (σ + T' * I)‖ ≤ 2 * K * Real.log T * x ^ 2 / T := by
  obtain ⟨K, hK, hKb⟩ := logDerivZeta_bound_RH hRH hε hε1
  refine ⟨K, hK, fun x T T' hx hT hT' => ?_⟩
  have hx0 : 0 < x := by linarith
  have hb : ∀ σ ∈ Ι (1 / 2 + ε : ℝ) 2, ‖F x (σ + T' * I)‖ ≤ K * Real.log T * x ^ 2 / T := by
    intro σ hσ
    rw [uIoc_of_le (by linarith)] at hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    refine (norm_F_le hx0 hσ0).trans ?_
    have hz := hKb σ T' hσ.1.le hσ.2 (by rw [hT']; exact hT)
    rw [hT'] at hz
    have hm : T ≤ max σ |T'| := by rw [hT']; exact le_max_right _ _
    have hxσ : x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hσ.2
    rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at hxσ
    have : 0 ≤ K * Real.log T := mul_nonneg hK.le (Real.log_nonneg (by linarith))
    exact div_le_div₀ (by positivity) (mul_le_mul hz hxσ (by positivity) this) (by linarith) hm
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  refine this.trans ?_
  rw [abs_of_pos (by linarith)]
  have : 0 ≤ K * Real.log T * x ^ 2 / T := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T by linarith); positivity
  have h2 := mul_le_mul_of_nonneg_left (show 2 - (1 / 2 + ε) ≤ 2 by linarith) this
  rw [show 2 * K * Real.log T * x ^ 2 / T = K * Real.log T * x ^ 2 / T * 2 by ring]
  exact h2

/-- Under RH, at half-integers `x = N + 1/2`: `|ψ(x) − x| ≤ C x^{1/2+ε} log² x`. -/
theorem RH_psi_halfint (hRH : RiemannHypothesis') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      |ChebyshevPsi ((N : ℝ) + 1 / 2) - ((N : ℝ) + 1 / 2)| ≤
        C * ((N : ℝ) + 1 / 2) ^ (1 / 2 + ε) * Real.log ((N : ℝ) + 1 / 2) ^ 2 := by
  obtain ⟨A, hA, hAb⟩ := vint_bound_RH hRH hε hε1
  obtain ⟨K, hK, hKb⟩ := hint_bound_RH hRH hε hε1
  set L0 : ℝ := Real.log (3 / 2)
  have hL0 : 0 < L0 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 ≤ 2 * L0 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨(4 * S2 / π) / L0 ^ 2 + 0 / L0 + 5 * A * (1 / L0 + 3) + 12 * K / L0, by
    have := S2_nonneg; positivity, fun N hN => ?_⟩
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx32 : 3 / 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set T : ℝ := x ^ 3 with hT
  have hT2 : 2 ≤ T := by
    have : (3 / 2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx32 3
    rw [hT]; norm_num at this; linarith
  have hT0 : 0 < T := by linarith
  set L : ℝ := Real.log x with hL
  have hLL0 : L0 ≤ L := Real.log_le_log (by norm_num) hx32
  have hL0' : 0 < L := lt_of_lt_of_le hL0 hLL0
  have hlogT : Real.log T = 3 * L := by rw [hT, Real.log_pow]; push_cast; ring
  set P : ℝ := x ^ (1 / 2 + ε) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hx1 (by linarith)
  -- the pieces
  set σ₁ : ℝ := 1 / 2 + ε with hσ₁
  have hrect := rect_RH hRH hx0 (σ₁ := σ₁) (by linarith) (by linarith) hT0
  set V2 := ∫ t in (-T)..T, F x ((2 : ℝ) + t * I)
  set V1 := ∫ t in (-T)..T, F x (σ₁ + t * I)
  set Ht := ∫ σ in σ₁..2, F x (σ + T * I)
  set Hb := ∫ σ in σ₁..2, F x (σ + (-T : ℝ) * I)
  have hPerron : PerronTruncated x 2 T = ((2 * π : ℝ) : ℂ)⁻¹ * V2 := rfl
  have hV1 : ‖V1‖ ≤ A * P * (1 + Real.log T) * Real.log (1 + T) := hAb x T hx1 hT2
  have hHt : ‖Ht‖ ≤ 2 * K * Real.log T * x ^ 2 / T := hKb x T T hx1 hT2 (abs_of_pos hT0)
  have hHb : ‖Hb‖ ≤ 2 * K * Real.log T * x ^ 2 / T :=
    hKb x T (-T) hx1 hT2 (by rw [abs_neg, abs_of_pos hT0])
  have hxT : x ^ 2 / T ≤ 1 := by
    rw [div_le_one hT0, hT]; nlinarith
  have hH : 2 * K * Real.log T * x ^ 2 / T ≤ 6 * K * L := by
    rw [hlogT, show 2 * K * (3 * L) * x ^ 2 / T = 6 * K * L * (x ^ 2 / T) by ring]
    have : 0 ≤ 6 * K * L := by positivity
    nlinarith
  have hlog1T : Real.log (1 + T) ≤ 5 * L := by
    have : Real.log (1 + T) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne', hlogT] at this
    linarith
  have hV1' : ‖V1‖ ≤ 5 * A * (1 / L0 + 3) * P * L ^ 2 := by
    refine hV1.trans ?_
    have h1 : 1 + Real.log T ≤ (1 / L0 + 3) * L := by
      rw [hlogT]
      have : 1 ≤ L / L0 := (one_le_div hL0).2 hLL0
      have : 1 / L0 * L = L / L0 := by ring
      nlinarith
    have hlogT0 : 0 ≤ 1 + Real.log T := by rw [hlogT]; positivity
    have hlog10 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
    calc A * P * (1 + Real.log T) * Real.log (1 + T)
        ≤ A * P * ((1 / L0 + 3) * L) * (5 * L) := by gcongr
      _ = 5 * A * (1 / L0 + 3) * P * L ^ 2 := by ring
  -- Perron − x
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hPx : PerronTruncated x 2 T - (x : ℂ) =
      ((2 * π : ℝ) : ℂ)⁻¹ * (V1 + (Ht - Hb) * (-I)) := by
    rw [hPerron, hrect]; field_simp; push_cast; ring
  have hPxn : ‖PerronTruncated x 2 T - (x : ℂ)‖ ≤ ‖V1‖ + ‖Ht‖ + ‖Hb‖ := by
    rw [hPx, norm_mul, norm_two_pi_inv]
    have h2pi : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have : ‖V1 + (Ht - Hb) * (-I)‖ ≤ ‖V1‖ + ‖Ht‖ + ‖Hb‖ := by
      calc ‖V1 + (Ht - Hb) * (-I)‖ ≤ ‖V1‖ + ‖Ht - Hb‖ * ‖-I‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖V1‖ + (‖Ht‖ + ‖Hb‖) * 1 := by
            rw [norm_neg, norm_I]; gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    calc (2 * π)⁻¹ * ‖V1 + (Ht - Hb) * (-I)‖ ≤ 1 * (‖V1‖ + ‖Ht‖ + ‖Hb‖) := by
          gcongr
      _ = _ := one_mul _
  have hPE := perron_error_halfint hN hT0
  rw [← hx] at hPE
  have hPE' : 4 * x ^ 3 / (π * T) * S2 = 4 * S2 / π := by
    rw [hT]; field_simp
  rw [hPE'] at hPE
  -- combine
  have hmain : |ChebyshevPsi x - x| ≤ 4 * S2 / π + 0 * P * L + 5 * A * (1 / L0 + 3) * P * L ^ 2
      + 12 * K * L := by
    have e : (|ChebyshevPsi x - x| : ℝ) =
        ‖((ChebyshevPsi x : ℝ) : ℂ) - PerronTruncated x 2 T + (PerronTruncated x 2 T - x)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev] at hPE
    linarith
  refine hmain.trans ?_
  have := absorb_terms (a := 4 * S2 / π) (b := 0) (c := 5 * A * (1 / L0 + 3)) (d := 12 * K)
    (by have := S2_nonneg; positivity) le_rfl (by positivity) (by positivity) hP1 hL0 hLL0
  calc _ ≤ _ := this
    _ = _ := by ring

lemma ChebyshevPsi_eq_of_floor_eq {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : ChebyshevPsi x = ChebyshevPsi y := by
  unfold ChebyshevPsi; rw [h]

/-- **RH ⇒ `|ψ(x) − x| ≤ C x^{1/2+ε} log² x` for all `x ≥ 2`** (`0 < ε < 1/2`). -/
theorem RH_psi_growth (hRH : RiemannHypothesis') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C > 0, ∀ x ≥ 2, |ChebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε) * Real.log x ^ 2 := by
  obtain ⟨C0, hC0, hb⟩ := RH_psi_halfint hRH hε hε1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 * C0 + 1 / (2 * Real.log 2 ^ 2) + 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hfl : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0.le
  set N : ℕ := ⌊x⌋.toNat with hN
  have hNfl : ((N : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by rw [hN, Int.toNat_of_nonneg hfl]
  have hNx : (N : ℝ) ≤ x := by
    have := Int.floor_le x; rw [← hNfl] at this; exact_mod_cast this
  have hxN : x < N + 1 := by
    have := Int.lt_floor_add_one x; rw [← hNfl] at this; exact_mod_cast this
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N + 1 := by linarith
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  set x' : ℝ := (N : ℝ) + 1 / 2 with hx'
  have hfloor : ⌊x'⌋ = ⌊x⌋ := by
    rw [Int.floor_eq_iff, ← hNfl]; push_cast; constructor <;> linarith
  have hpsi : ChebyshevPsi x = ChebyshevPsi x' := ChebyshevPsi_eq_of_floor_eq hfloor.symm
  have hb' := hb N hN1
  rw [← hx'] at hb'
  set σ : ℝ := 1 / 2 + ε
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := by linarith
  have hx'0 : 0 < x' := by positivity
  have hx'2 : x' ≤ 2 * x := by linarith
  have hPx : x' ^ σ ≤ 2 * x ^ σ := by
    calc x' ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow hx'0.le hx'2 hσ0
      _ = 2 ^ σ * x ^ σ := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 ^ (1 : ℝ) * x ^ σ := by
          gcongr; · norm_num
      _ = 2 * x ^ σ := by norm_num
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLx' : Real.log x' ≤ 2 * Real.log x := by
    have : Real.log x' ≤ Real.log (2 * x) := Real.log_le_log hx'0 hx'2
    rw [Real.log_mul (by norm_num) hx0.ne'] at this; linarith
  have hLx'0 : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
  have hP1 : 1 ≤ x ^ σ := Real.one_le_rpow (by linarith) hσ0
  have hxσ : 0 ≤ x ^ σ := by linarith
  have hsq : Real.log x' ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
  have h1 : C0 * x' ^ σ * Real.log x' ^ 2 ≤ 8 * C0 * x ^ σ * Real.log x ^ 2 := by
    calc C0 * x' ^ σ * Real.log x' ^ 2 ≤ C0 * (2 * x ^ σ) * (4 * Real.log x ^ 2) := by
          gcongr
      _ = 8 * C0 * x ^ σ * Real.log x ^ 2 := by ring
  have h2 : (1 / 2 : ℝ) ≤ 1 / (2 * Real.log 2 ^ 2) * x ^ σ * Real.log x ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have : Real.log 2 ^ 2 ≤ Real.log x ^ 2 := by nlinarith
    nlinarith
  have hlx2 : 0 ≤ x ^ σ * Real.log x ^ 2 := by positivity
  calc |ChebyshevPsi x - x| ≤ |ChebyshevPsi x' - x'| + |x' - x| := by
        rw [hpsi]; exact (abs_sub_le _ _ _).trans_eq (by rw [abs_sub_comm x' x])
    _ ≤ C0 * x' ^ σ * Real.log x' ^ 2 + 1 / 2 := by
        gcongr
        rw [abs_le]; constructor <;> linarith
    _ ≤ 8 * C0 * x ^ σ * Real.log x ^ 2 + 1 / (2 * Real.log 2 ^ 2) * x ^ σ * Real.log x ^ 2 +
        1 * (x ^ σ * Real.log x ^ 2) := by linarith
    _ = (8 * C0 + 1 / (2 * Real.log 2 ^ 2) + 1) * x ^ σ * Real.log x ^ 2 := by ring

/-! ## Residue theorem on rectangles with finitely many prescribed principal parts

The first three lemmas are copies of private lemmas of `Kerr.PNT.ResidueCalcOnRectangles`
(PrimeNumberTheoremAnd, Apache-2.0), which cannot be imported because they are `private`. -/

lemma rect_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩

lemma sum_div_rectBorderIntegrable {z w : ℂ} {S : Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

lemma rectIntegral'_sum_div_sub {z w : ℂ} (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S →
      RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rect_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w = ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border : RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w := by
        simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun : (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
          (fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      rw [hfun, RectangleIntegral', RectangleBorderIntegrable.add hterm_border
        (h_partial_border S' hSsub), smul_add]
      rw [← RectangleIntegral', ← RectangleIntegral', h_term_integral haFin, ih hSsub,
        Finset.sum_insert ha]
  exact h_partial_integral S subset_rfl

/-- **Residue theorem with prescribed principal parts.** If `f` is differentiable at every point
of the closed rectangle outside a finite set `S` of interior points, and near each `p ∈ S`,
`f(s) = c(p)/(s − p) + H(p)(s)` on a punctured neighbourhood with `H(p)` differentiable at `p`,
then `(1/2πi) ∮ f = ∑_{p ∈ S} c(p)`. -/
theorem rect_principal_parts {f : ℂ → ℂ} {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (S : Finset ℂ) (hS : (S : Set ℂ) ⊆ Rectangle z w) (hSb : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ)
    (hdiff : ∀ s ∈ Rectangle z w, s ∉ S → DifferentiableAt ℂ f s)
    (hloc' : ∀ p ∈ S, ∃ h : ℂ → ℂ, DifferentiableAt ℂ h p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = c p / (s - p) + h s) :
    RectangleIntegral' f z w = ∑ p ∈ S, c p := by
  classical
  choose! H hH hloc using hloc'
  set P : ℂ → ℂ := fun s ↦ ∑ p ∈ S, c p / (s - p) with hP
  -- the regular part, corrected on `S`
  set K : ℂ → ℂ → ℂ := fun p s ↦ H p s - ∑ q ∈ S.erase p, c q / (s - q) with hK
  set G : ℂ → ℂ := fun s ↦ if s ∈ S then K s s else f s - P s with hG
  have hSclosed : ∀ p : ℂ, ∀ᶠ s in 𝓝 p, s ∈ S → s = p := by
    intro p
    have hfin : ((S.erase p : Finset ℂ) : Set ℂ).Finite := (S.erase p).finite_toSet
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (by simp)] with s hs hsS
    by_contra hne
    exact hs (by simp [hne, hsS])
  have hGdiff : ∀ s ∈ Rectangle z w, DifferentiableAt ℂ G s := by
    intro s hs
    by_cases hsS : s ∈ S
    · -- near `s`, `G = K s`
      have hKd : DifferentiableAt ℂ (K s) s := by
        refine (hH s hsS).sub ?_
        refine DifferentiableAt.fun_sum fun q hq => ?_
        have : s ≠ q := fun h => (Finset.ne_of_mem_erase hq) h.symm
        exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.2 this)
      refine hKd.congr_of_eventuallyEq ?_
      have h1 := hloc s hsS
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1, hSclosed s] with u hu hu2
      by_cases hus : u = s
      · subst hus; simp [hG, hsS]
      · have huS : u ∉ S := fun h => hus (hu2 h)
        simp only [hG, huS, if_false, hK, hP]
        rw [hu hus, ← Finset.add_sum_erase S _ hsS]
        ring
    · -- away from `S`, `G = f − P`
      have hPd : DifferentiableAt ℂ P s := by
        refine DifferentiableAt.fun_sum fun q hq => ?_
        have : s ≠ q := fun h => hsS (h ▸ hq)
        exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.2 this)
      refine ((hdiff s hs hsS).sub hPd).congr_of_eventuallyEq ?_
      have hopen : ((S : Set ℂ)ᶜ) ∈ 𝓝 s := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hsS
      filter_upwards [hopen] with u hu
      have hu' : u ∉ S := hu
      simp [hG, hu']
  have hGholo : HolomorphicOn G (Rectangle z w) := fun s hs => (hGdiff s hs).differentiableWithinAt
  have hG0 : RectangleIntegral G z w = 0 := hGholo.vanishesOnRectangle subset_rfl
  have hEq : Set.EqOn f (G + P) (RectangleBorder z w) := by
    intro s hs
    have hsS : s ∉ S := fun h => Set.disjoint_left.mp hSb hs h
    simp [hG, hsS]
  rw [RectangleIntegral'_congr hEq, RectangleIntegral',
    RectangleBorderIntegrable.add hGholo.rectangleBorderIntegrable
      (sum_div_rectBorderIntegrable hSb c), hG0, zero_add, ← RectangleIntegral']
  exact rectIntegral'_sum_div_sub hzw hzw' hS hSb c

/-! ## Local structure of `ζ'/ζ` at zeros and at `s = 1` -/

/-- At a zero `ρ ≠ 1` of `ζ`, `ζ'/ζ(s) = m/(s − ρ) + h(s)` near `ρ`, `m = zeroMultiplicity ρ`,
with `h` differentiable at `ρ`. -/
theorem logDeriv_zeta_local_zero {ρ : ℂ} (hρ1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
      deriv riemannZeta s / riemannZeta s = (zeroMultiplicity ρ : ℂ) / (s - ρ) + h s := by
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta hρ1
  have hne : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 := eventually_ne_zero_nhdsNE ρ
    have h2 : ∀ᶠ w in 𝓝[≠] ρ, riemannZeta w = 0 := htop.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw1, hw2⟩ := (h1.and h2).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have hmult : zeroMultiplicity ρ = n := by
    unfold zeroMultiplicity; rw [← hn]; rfl
  obtain ⟨g, hgA, hg0, hev⟩ := (hA.analyticOrderAt_eq_natCast).mp hn.symm
  have hn1 : n ≠ 0 := by
    rintro rfl
    have := hev.self_of_nhds
    simp only [pow_zero, one_smul] at this
    exact hg0 (this ▸ hz)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn1
  refine ⟨fun s => deriv g s / g s, (hgA.deriv.differentiableAt).div hgA.differentiableAt hg0, ?_⟩
  have hgev : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ g s ∧ g s ≠ 0 :=
    hgA.eventually_analyticAt.and (hgA.continuousAt.eventually_ne hg0)
  have hev2 := hev.eventually_nhds
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hgev, hev2, hev] with s ⟨hgs, hgs0⟩ hs2 hs1 hsρ
  have hsub : s - ρ ≠ 0 := sub_ne_zero.2 hsρ
  have hd : deriv riemannZeta s =
      ((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k * g s + (s - ρ) ^ (k + 1) * deriv g s := by
    have hs2' : riemannZeta =ᶠ[𝓝 s] fun z => (z - ρ) ^ (k + 1) • g z := hs2
    rw [hs2'.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => (z - ρ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k) s := by
      have := (hasDerivAt_pow (k + 1) (s - ρ)).comp s ((hasDerivAt_id s).sub_const ρ)
      convert this using 1 <;> first | rfl | (funext z; simp) | simp
    have := h1.mul hgs.differentiableAt.hasDerivAt
    simp only [smul_eq_mul] at this ⊢
    exact this.deriv
  rw [hd, hs1, hmult, smul_eq_mul]
  field_simp
  push_cast
  ring

/-- Near `s = 1`: `ζ'/ζ(s) = −1/(s − 1) + h(s)` with `h` differentiable at `1`. -/
theorem logDeriv_zeta_local_one :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      deriv riemannZeta s / riemannZeta s = -1 / (s - 1) + h s := by
  refine ⟨fun s => deriv riemannZeta₁ s / riemannZeta₁ s, ?_, ?_⟩
  · have hd : Differentiable ℂ riemannZeta₁ := differentiable_riemannZeta₁
    exact ((hd.analyticAt 1).deriv.differentiableAt).div (hd 1) (by simp)
  · filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add] with s hs
    rw [hs, neg_div, one_div]

/-! ## A scaled Landau lemma: the disc of radius `7/5` about `3/2 + it` -/

/-- `|ζ(s)| ≤ 2 + |s|/δ` for `Re s ≥ δ > 0`, `|s − 1| ≥ 1` (from `ZetaAltFormula`). -/
lemma norm_zeta_le_of_re {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (hs1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 2 + ‖s‖ / δ := by
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hs1; linarith
  rw [ZetaAltFormula hs0 hsne, riemannZeta1]
  have h1 : ‖(1 : ℂ) + 1 / (s - 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_one]
    have : 1 / ‖s - 1‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
    linarith
  have domBound {x : ℝ} (hu : x ∈ Ioi 1) : |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖
      ≤ x ^ (-s.re - 1) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : Integrable (fun x : ℝ => x ^ (-s.re - 1)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : ‖∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 1 / s.re := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
    simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
    simp only [Complex.norm_mul, norm_real, Real.norm_eq_abs, ← hI]
    refine integral_mono_ae (domIntegral.mono' (((measurable_fract.abs).mul
      ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
      (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx using domBound hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_abs, norm_norm]
    exact domBound hx
  have hmul : ‖s * ∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ / δ := by
    rw [norm_mul]
    calc ‖s‖ * ‖∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖
        ≤ ‖s‖ * (1 / s.re) := by gcongr
      _ ≤ ‖s‖ * (1 / δ) := by gcongr
      _ = ‖s‖ / δ := by ring
  exact (norm_sub_le _ _).trans (by linarith)

/-- The centre `3/2 + it`. -/
def cT (t : ℝ) : ℂ := 3 / 2 + I * t

/-- `f_t(z) = ζ(7z/5 + 3/2 + it) / ζ(3/2 + it)`. -/
def fz (t : ℝ) (z : ℂ) : ℂ := riemannZeta (7 / 5 * z + cT t) / riemannZeta (cT t)

lemma cT_re (t : ℝ) : (cT t).re = 3 / 2 := by simp [cT]
lemma cT_im (t : ℝ) : (cT t).im = t := by simp [cT]

lemma zeta_cT_ne (t : ℝ) : riemannZeta (cT t) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by rw [cT_re]; norm_num)

/-- `b₀ = |ζ(3)/ζ(3/2)|`, a lower bound for `|ζ(3/2 + it)|`. -/
def b0 : ℝ := ‖riemannZeta 3 / riemannZeta (3 / 2)‖

lemma b0_pos : 0 < b0 := by
  unfold b0
  rw [norm_pos_iff]
  exact div_ne_zero (riemannZeta_ne_zero_of_one_le_re (by norm_num))
    (riemannZeta_ne_zero_of_one_le_re (by norm_num))

lemma b0_le (t : ℝ) : b0 ≤ ‖riemannZeta (cT t)‖ := by
  have := ZetaFixedLowerBound t
  unfold b0 cT
  exact_mod_cast this

lemma affine_mem {t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 / 10 ≤ (7 / 5 * z + cT t).re ∧ |t| - 7 / 5 ≤ |(7 / 5 * z + cT t).im| ∧
      ‖7 / 5 * z + cT t‖ ≤ |t| + 3 := by
  have hre := abs_le.1 ((abs_re_le_norm z).trans hz)
  have him := abs_le.1 ((abs_im_le_norm z).trans hz)
  have e1 : (7 / 5 * z + cT t).re = 7 / 5 * z.re + 3 / 2 := by simp [cT]
  have e2 : (7 / 5 * z + cT t).im = 7 / 5 * z.im + t := by simp [cT]
  refine ⟨by rw [e1]; linarith, ?_, ?_⟩
  · rw [e2]
    cases abs_cases t <;> cases abs_cases (7 / 5 * z.im + t) <;> linarith
  · calc ‖7 / 5 * z + cT t‖ ≤ ‖7 / 5 * z‖ + ‖cT t‖ := norm_add_le _ _
      _ ≤ 7 / 5 * 1 + (3 / 2 + |t|) := by
          gcongr
          · rw [norm_mul]; simp only [norm_div, Complex.norm_ofNat]; gcongr
          · unfold cT
            refine (norm_add_le _ _).trans ?_
            simp only [norm_div, Complex.norm_ofNat, norm_mul, norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs]; norm_num
      _ = |t| + 29 / 10 := by ring
      _ ≤ |t| + 3 := by linarith

lemma affine_ne_one {t : ℝ} (ht : 2 ≤ |t|) {z : ℂ} (hz : ‖z‖ ≤ 1) : 7 / 5 * z + cT t ≠ 1 := by
  intro h
  have := (affine_mem (t := t) hz).2.1
  rw [h] at this; simp at this; linarith

lemma fz_analytic {t : ℝ} (ht : 2 ≤ |t|) : AnalyticOnNhd ℂ (fz t) (Metric.closedBall 0 1) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have h1 : AnalyticAt ℂ riemannZeta (7 / 5 * z + cT t) := analyticAt_riemannZeta (affine_ne_one ht hz)
  have h2 : AnalyticAt ℂ (fun z : ℂ => 7 / 5 * z + cT t) z := by fun_prop
  have h3 : AnalyticAt ℂ (fun z => riemannZeta (7 / 5 * z + cT t)) z :=
    AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => 7 / 5 * z + cT t) h1 h2
  exact h3.div analyticAt_const (zeta_cT_ne t)

lemma fz_zero (t : ℝ) : fz t 0 = 1 := by
  simp [fz, zeta_cT_ne t]

lemma fz_eq_zero_iff {t : ℝ} {z : ℂ} : fz t z = 0 ↔ riemannZeta (7 / 5 * z + cT t) = 0 := by
  simp [fz, zeta_cT_ne t]

lemma fz_finite {t : ℝ} (ht : 2 ≤ |t|) : (SetOfZeros 1 (fz t)).Finite := by
  have hK : IsCompact (Metric.closedBall (cT t) (7 / 5)) := isCompact_closedBall _ _
  have hfin := finite_zeros_ne_one_of_isCompact hK
  have hinj : Set.InjOn (fun z : ℂ => 7 / 5 * z + cT t)
      ((fun z : ℂ => 7 / 5 * z + cT t) ⁻¹' {s ∈ Metric.closedBall (cT t) (7 / 5) |
        riemannZeta s = 0 ∧ s ≠ 1}) := by
    intro a _ b _ hab
    simp only at hab
    have : (7 / 5 : ℂ) * a = 7 / 5 * b := by linear_combination hab
    exact mul_left_cancel₀ (by norm_num) this
  refine (hfin.preimage hinj).subset ?_
  rintro z ⟨hz1, hz0⟩
  refine ⟨?_, fz_eq_zero_iff.1 hz0, affine_ne_one ht hz1⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_mul]
  simp only [norm_div, Complex.norm_ofNat]
  nlinarith [norm_nonneg z]

/-- The bound `B(t)` for `|f_t|` on the unit disc. -/
def Bt (t : ℝ) : ℝ := (10 * |t| + 32) / b0 + 1

lemma one_lt_Bt (t : ℝ) : 1 < Bt t := by
  unfold Bt; have := b0_pos; have := abs_nonneg t; have : 0 < (10 * |t| + 32) / b0 := by positivity
  linarith

lemma fz_bound {t : ℝ} (ht : 3 ≤ |t|) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖fz t z‖ ≤ Bt t := by
  obtain ⟨h1, h2, h3⟩ := affine_mem (t := t) hz
  have hs1 : 1 ≤ ‖7 / 5 * z + cT t - 1‖ := by
    have := abs_im_le_norm (7 / 5 * z + cT t - 1)
    simp only [sub_im, one_im, sub_zero] at this
    linarith
  have hζ := norm_zeta_le_of_re (δ := 1 / 10) (by norm_num) h1 hs1
  unfold fz Bt
  rw [norm_div]
  have hb := b0_le t
  have hb0 := b0_pos
  calc ‖riemannZeta (7 / 5 * z + cT t)‖ / ‖riemannZeta (cT t)‖
      ≤ (10 * |t| + 32) / b0 := by
        apply div_le_div₀ (by positivity) _ hb0 hb
        calc ‖riemannZeta (7 / 5 * z + cT t)‖ ≤ 2 + ‖7 / 5 * z + cT t‖ / (1 / 10) := hζ
          _ ≤ 2 + (|t| + 3) / (1 / 10) := by gcongr
          _ = 10 * |t| + 32 := by ring
    _ ≤ _ := by linarith

lemma log_Bt_le : ∃ C > 0, ∀ t : ℝ, 3 ≤ |t| → Real.log (Bt t) ≤ C * Real.log |t| := by
  have hb := b0_pos
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set D : ℝ := 43 / b0 + 1
  have hD : 0 < D := by positivity
  refine ⟨Real.log D / Real.log 3 + 1, by
    have : 1 ≤ D := by have : 0 < 43 / b0 := by positivity
                       linarith
    have := Real.log_nonneg this; positivity, fun t ht => ?_⟩
  have ht0 : 0 < |t| := by linarith
  have hBt : Bt t ≤ D * |t| := by
    unfold Bt D
    have h1 : (10 * |t| + 32) / b0 ≤ 43 / b0 * |t| := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]; linarith
    linarith
  have hlogt : Real.log 3 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  calc Real.log (Bt t) ≤ Real.log (D * |t|) := Real.log_le_log (by linarith [one_lt_Bt t]) hBt
    _ = Real.log D + Real.log |t| := Real.log_mul hD.ne' ht0.ne'
    _ ≤ Real.log D / Real.log 3 * Real.log |t| + Real.log |t| := by
        gcongr
        have : 1 ≤ D := by have : 0 < 43 / b0 := by positivity
                           simp only [D]; linarith
        have h0 := Real.log_nonneg this
        rw [div_mul_eq_mul_div, le_div_iff₀ hl3]
        nlinarith
    _ = _ := by ring

lemma zr_fin {t : ℝ} (ht : 2 ≤ |t|) : (SetOfZeros (93 / 100) (fz t)).Finite :=
  finiteSetOfZeros_mono (by norm_num) (fz_finite ht)

/-- The Landau constant for `r' = 9/10, r = 93/100, R' = 24/25, R = 99/100`. -/
def AL : ℝ := 16 * (93 / 100) ^ 2 / (93 / 100 - 9 / 10) ^ 3 +
  1 / (((99 / 100) ^ 2 / (24 / 25) - 24 / 25) * Real.log ((99 / 100) / (24 / 25)))

lemma AL_pos : 0 < AL := by
  unfold AL
  have : 0 < Real.log ((99 / 100 : ℝ) / (24 / 25)) := Real.log_pos (by norm_num)
  have h2 : (0 : ℝ) < (99 / 100) ^ 2 / (24 / 25) - 24 / 25 := by norm_num
  positivity

/-- `log(R/r)` with `R = 99/100`, `r = 93/100`. -/
def LRr : ℝ := Real.log ((99 / 100) / (93 / 100))

lemma LRr_pos : 0 < LRr := Real.log_pos (by norm_num)

/-- **Local zero count** (Jensen, via `ZerosBound`): the zeros of `f_t` in `|z| ≤ 93/100`
(i.e. zeros of `ζ` in `|s − (3/2+it)| ≤ 1.302`), with multiplicity, number at most
`log B(t) / log(R/r)`. -/
theorem landau_count {t : ℝ} (ht : 3 ≤ |t|) :
    ((∑ ρ ∈ (zr_fin (by linarith : 2 ≤ |t|)).toFinset, analyticOrderNatAt (fz t) ρ : ℕ) : ℝ) ≤
      Real.log (Bt t) / LRr := by
  have h := ZerosBound (B := Bt t) (r := 93 / 100) (R := 99 / 100) (f := fz t) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fz_analytic (by linarith)) (fz_zero t)
    (fz_finite (by linarith)) (fun z hz => fz_bound ht (by linarith))
  unfold LRr
  calc _ ≤ 1 / Real.log ((99 / 100) / (93 / 100)) * Real.log (Bt t) := by exact_mod_cast h
    _ = _ := by ring

lemma deriv_fz {t : ℝ} (ht : 2 ≤ |t|) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (fz t) z = 7 / 5 * deriv riemannZeta (7 / 5 * z + cT t) / riemannZeta (cT t) := by
  have h1 : HasDerivAt riemannZeta (deriv riemannZeta (7 / 5 * z + cT t)) (7 / 5 * z + cT t) :=
    (differentiableAt_riemannZeta (affine_ne_one ht hz)).hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => 7 / 5 * z + cT t) (7 / 5) z := by
    simpa using ((hasDerivAt_id z).const_mul (7 / 5 : ℂ)).add_const (cT t)
  have h3 := (h1.comp z h2).div_const (riemannZeta (cT t))
  rw [show fz t = (fun x => (riemannZeta ∘ fun z : ℂ => 7 / 5 * z + cT t) x /
    riemannZeta (cT t)) from rfl, h3.deriv]
  ring

/-- **Landau's partial-fraction bound at height `t`**, with an a-priori lower bound `δ` for the
distance from `s` to the nearby zeros:
`|ζ'/ζ(s)| ≤ (count)/δ + A_L log B(t)` for `|s − (3/2+it)| ≤ 1.26`. -/
theorem logDeriv_le_of_dist {t : ℝ} (ht : 3 ≤ |t|) {s : ℂ} (hs : ‖s - cT t‖ ≤ 7 / 5 * (9 / 10))
    (hzs : riemannZeta s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ ρ : ℂ, riemannZeta ρ = 0 → ‖ρ - cT t‖ ≤ 7 / 5 * (93 / 100) → δ ≤ ‖s - ρ‖) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ Real.log (Bt t) / LRr / δ + AL * Real.log (Bt t) := by
  have ht2 : 2 ≤ |t| := by linarith
  set z : ℂ := (s - cT t) / (7 / 5) with hzdef
  have hzs' : 7 / 5 * z + cT t = s := by simp only [hzdef]; field_simp; ring
  have hz : ‖z‖ ≤ 9 / 10 := by
    rw [hzdef, norm_div]; simp only [norm_div, Complex.norm_ofNat]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) (9 / 10) \ SetOfZeros (24 / 25) (fz t) := by
    refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], fun h => hzs ?_⟩
    have := fz_eq_zero_iff.1 h.2; rwa [hzs'] at this
  have hfb := FinalBound (B := Bt t) (r' := 9 / 10) (r := 93 / 100) (R' := 24 / 25)
    (R := 99 / 100) (f := fz t) (z := z) (one_lt_Bt t) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fz_analytic ht2) (fz_zero t) (fz_finite ht2)
    (fun w hw => fz_bound ht (by linarith)) hzmem
  rw [deriv_fz ht2 (by linarith), hzs'] at hfb
  have hfz : fz t z = riemannZeta s / riemannZeta (cT t) := by
    simp only [fz, hzs']
  rw [hfz] at hfb
  have hc := zeta_cT_ne t
  have hL : 7 / 5 * deriv riemannZeta s / riemannZeta (cT t) /
      (riemannZeta s / riemannZeta (cT t)) = 7 / 5 * (deriv riemannZeta s / riemannZeta s) := by
    field_simp
  rw [hL] at hfb
  set Z := (finiteSetOfZeros_mono (show (93 / 100 : ℝ) < 1 by norm_num) (fz_finite ht2)).toFinset
  have hsum : ‖∑ ρ ∈ Z, (analyticOrderNatAt (fz t) ρ : ℂ) / (z - ρ)‖ ≤
      7 / 5 * ((∑ ρ ∈ Z, analyticOrderNatAt (fz t) ρ : ℕ) : ℝ) / δ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρr, hρ0⟩ := hρ
    have hzero : riemannZeta (7 / 5 * ρ + cT t) = 0 := fz_eq_zero_iff.1 hρ0
    have hnear : ‖(7 / 5 * ρ + cT t) - cT t‖ ≤ 7 / 5 * (93 / 100) := by
      rw [add_sub_cancel_right, norm_mul]; simp only [norm_div, Complex.norm_ofNat]
      linarith
    have hdist := hd _ hzero hnear
    have hzρ : z - ρ = (s - (7 / 5 * ρ + cT t)) / (7 / 5) := by
      rw [hzdef]; field_simp; ring
    have hzρn : 5 / 7 * δ ≤ ‖z - ρ‖ := by
      rw [hzρ, norm_div]; simp only [norm_div, Complex.norm_ofNat]
      rw [le_div_iff₀ (by norm_num)]; linarith
    have hpos : 0 < ‖z - ρ‖ := lt_of_lt_of_le (by positivity) hzρn
    rw [norm_div, Complex.norm_natCast]
    rw [div_le_div_iff₀ hpos hδ]
    have hm : (0 : ℝ) ≤ analyticOrderNatAt (fz t) ρ := Nat.cast_nonneg _
    nlinarith
  have hcount := landau_count ht
  have hB0 : 0 ≤ Real.log (Bt t) := (Real.log_pos (one_lt_Bt t)).le
  have hmain : 7 / 5 * ‖deriv riemannZeta s / riemannZeta s‖ ≤
      7 / 5 * ((∑ ρ ∈ Z, analyticOrderNatAt (fz t) ρ : ℕ) : ℝ) / δ + AL * Real.log (Bt t) := by
    have h1 := norm_sub_norm_le (7 / 5 * (deriv riemannZeta s / riemannZeta s))
      (∑ ρ ∈ Z, (analyticOrderNatAt (fz t) ρ : ℂ) / (z - ρ))
    have h75 : ‖(7 / 5 : ℂ)‖ = 7 / 5 := by norm_num
    rw [norm_mul, h75] at h1
    have h2 : AL * Real.log (Bt t) = (16 * (93 / 100) ^ 2 / (93 / 100 - 9 / 10) ^ 3 +
        1 / (((99 / 100) ^ 2 / (24 / 25) - 24 / 25) * Real.log ((99 / 100) / (24 / 25)))) *
        Real.log (Bt t) := rfl
    linarith
  have hcount' : ((∑ ρ ∈ Z, analyticOrderNatAt (fz t) ρ : ℕ) : ℝ) ≤ Real.log (Bt t) / LRr := hcount
  have hAL := AL_pos
  have : ‖deriv riemannZeta s / riemannZeta s‖ ≤
      ((∑ ρ ∈ Z, analyticOrderNatAt (fz t) ρ : ℕ) : ℝ) / δ + 5 / 7 * (AL * Real.log (Bt t)) := by
    have := hmain; rw [mul_div_assoc] at this; nlinarith
  refine this.trans ?_
  have h57 : 5 / 7 * (AL * Real.log (Bt t)) ≤ AL * Real.log (Bt t) := by nlinarith [mul_nonneg hAL.le hB0]
  have : ((∑ ρ ∈ Z, analyticOrderNatAt (fz t) ρ : ℕ) : ℝ) / δ ≤ Real.log (Bt t) / LRr / δ :=
    div_le_div_of_nonneg_right hcount' hδ.le
  linarith

/-- Multiplicities transport along `z ↦ 7z/5 + 3/2 + it`. -/
lemma fz_order {t : ℝ} (ht : 2 ≤ |t|) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    analyticOrderNatAt (fz t) z = zeroMultiplicity (7 / 5 * z + cT t) := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 7 / 5 * z + cT t) z := by fun_prop
  have hg' : deriv (fun z : ℂ => 7 / 5 * z + cT t) z ≠ 0 := by
    have : HasDerivAt (fun z : ℂ => 7 / 5 * z + cT t) (7 / 5) z := by
      simpa using ((hasDerivAt_id z).const_mul (7 / 5 : ℂ)).add_const (cT t)
    rw [this.deriv]; norm_num
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero
    (f := fun w => riemannZeta w / riemannZeta (cT t)) hg hg'
  have hdiv := analyticOrderNatAt_fun_div_const (zeta_cT_ne t)
    (analyticAt_riemannZeta (affine_ne_one ht hz))
  show analyticOrderNatAt (fz t) z = analyticOrderNatAt riemannZeta (7 / 5 * z + cT t)
  rw [← hdiv]
  unfold analyticOrderNatAt
  rw [← hcomp]
  rfl

/-- **Local zero count with true multiplicities**: zeros of `ζ` within `1.302` of
`3/2 + it` number at most `log B(t)/log(R/r)`, with multiplicity. -/
theorem count_window {t : ℝ} (ht : 3 ≤ |t|) (W : Finset ℂ)
    (hW : ∀ ρ ∈ W, riemannZeta ρ = 0 ∧ ‖ρ - cT t‖ ≤ 7 / 5 * (93 / 100)) :
    ((∑ ρ ∈ W, zeroMultiplicity ρ : ℕ) : ℝ) ≤ Real.log (Bt t) / LRr := by
  have ht2 : 2 ≤ |t| := by linarith
  set g : ℂ → ℂ := fun ρ => (ρ - cT t) / (7 / 5)
  have hginj : Set.InjOn g W := by
    intro a _ b _ hab
    simp only [g] at hab
    have := congrArg (· * (7 / 5 : ℂ)) hab
    simp only [div_mul_cancel₀ _ (show (7 / 5 : ℂ) ≠ 0 by norm_num)] at this
    linear_combination this
  have hgW : ∀ ρ ∈ W, ‖g ρ‖ ≤ 93 / 100 := by
    intro ρ hρ
    simp only [g, norm_div, Complex.norm_ofNat]
    rw [div_le_iff₀ (by norm_num)]; linarith [(hW ρ hρ).2]
  have hginv : ∀ ρ, 7 / 5 * g ρ + cT t = ρ := by intro ρ; simp only [g]; field_simp; ring
  have hsub : W.image g ⊆ (zr_fin ht2).toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hz
    rw [Set.Finite.mem_toFinset]
    refine ⟨hgW ρ hρ, ?_⟩
    rw [fz_eq_zero_iff, hginv]; exact (hW ρ hρ).1
  have hterm : ∀ ρ ∈ W, zeroMultiplicity ρ = analyticOrderNatAt (fz t) (g ρ) := by
    intro ρ hρ
    rw [fz_order ht2 (by linarith [hgW ρ hρ]), hginv]
  calc ((∑ ρ ∈ W, zeroMultiplicity ρ : ℕ) : ℝ)
      = ((∑ z ∈ W.image g, analyticOrderNatAt (fz t) z : ℕ) : ℝ) := by
        rw [Finset.sum_image hginj]; congr 1; exact Finset.sum_congr rfl hterm
    _ ≤ ((∑ z ∈ (zr_fin ht2).toFinset, analyticOrderNatAt (fz t) z : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset hsub
    _ ≤ _ := landau_count ht

lemma zeroMultiplicity_pos {ρ : ℂ} (hρ1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    1 ≤ zeroMultiplicity ρ := by
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta hρ1
  have hne : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 := eventually_ne_zero_nhdsNE ρ
    have h2 : ∀ᶠ w in 𝓝[≠] ρ, riemannZeta w = 0 := htop.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw1, hw2⟩ := (h1.and h2).exists
    exact hw1 hw2
  have h0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, hA.analyticOrderAt_eq_zero]; exact not_not.2 hz
  unfold zeroMultiplicity
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at h0 ⊢
  simp only [ENat.toNat_natCast]
  have : n ≠ 0 := by intro h; apply h0; rw [h]; rfl
  omega

/-! ## Bounds for `ζ'/ζ` under RH near the critical line -/

lemma zero_re_pos_isNonTrivial {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) :
    IsNonTrivialZero ρ :=
  ⟨hz, h0, lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz⟩

lemma near_zero_re {t : ℝ} {ρ : ℂ} (h : ‖ρ - cT t‖ ≤ 7 / 5 * (93 / 100)) : 0 < ρ.re := by
  have := abs_le.1 ((abs_re_le_norm (ρ - cT t)).trans h)
  rw [sub_re, cT_re] at this; linarith [this.1]

lemma norm_logDeriv_conj (s : ℂ) :
    ‖deriv riemannZeta (conj s) / riemannZeta (conj s)‖ =
      ‖deriv riemannZeta s / riemannZeta s‖ := by
  rw [deriv_riemannZeta_conj, riemannZeta_conj, ← map_div₀, Complex.norm_conj]

/-- Under RH, `ζ'/ζ` is bounded on `σ + it`, `|t| ≤ M`, for `0 < σ < 1`, `σ ≠ 1/2`. -/
theorem logDerivZeta_bound_seg (hRH : RiemannHypothesis') {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hσh : σ ≠ 1 / 2) (M : ℝ) :
    ∃ B ≥ 0, ∀ t : ℝ, |t| ≤ M →
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ B := by
  have hcont : ContinuousOn (fun t : ℝ =>
      deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)) (Icc (-M) M) := by
    intro t _
    have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hz : riemannZeta ((σ : ℂ) + t * I) ≠ 0 := by
      intro h
      have := hRH _ (zero_re_pos_isNonTrivial h (by simpa using hσ0))
      unfold IsOnCriticalLine at this; simp at this; exact hσh (by rw [this]; norm_num)
    have hg : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => deriv riemannZeta ((σ : ℂ) + t * I)) t :=
      ContinuousAt.comp (g := deriv riemannZeta) (differentiableAt_deriv_riemannZeta hne).continuousAt hg
    have h2 : ContinuousAt (fun t : ℝ => riemannZeta ((σ : ℂ) + t * I)) t :=
      ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt hg
    exact h1.div h2 hz
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max B 0, le_max_right _ _, fun t ht => (hB t ⟨by linarith [neg_abs_le t],
    by linarith [le_abs_self t]⟩).trans (le_max_left _ _)⟩

/-- Under RH: `‖ζ'/ζ(1/4 + it)‖ ≤ C log|t|` for `|t| ≥ 3`. -/
theorem logDerivZeta_quarter_RH (hRH : RiemannHypothesis') :
    ∃ C > 0, ∀ t : ℝ, 3 ≤ |t| →
      ‖deriv riemannZeta ((1 / 4 : ℝ) + t * I) / riemannZeta ((1 / 4 : ℝ) + t * I)‖ ≤
        C * Real.log |t| := by
  obtain ⟨C1, hC1, hlog⟩ := log_Bt_le
  refine ⟨C1 * (4 / LRr + AL), by have := LRr_pos; have := AL_pos; positivity, fun t ht => ?_⟩
  set s : ℂ := (1 / 4 : ℝ) + t * I
  have hsre : s.re = 1 / 4 := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hs : ‖s - cT t‖ ≤ 7 / 5 * (9 / 10) := by
    have : s - cT t = (-5 / 4 : ℂ) := by simp only [s, cT]; push_cast; ring
    rw [this]; norm_num
  have hzs : riemannZeta s ≠ 0 := by
    intro h
    have := hRH _ (zero_re_pos_isNonTrivial h (by rw [hsre]; norm_num))
    unfold IsOnCriticalLine at this; rw [hsre] at this; norm_num at this
  have hb := logDeriv_le_of_dist ht hs hzs (δ := 1 / 4) (by norm_num) (fun ρ hρ hnear => by
    have hnt := zero_re_pos_isNonTrivial hρ (near_zero_re hnear)
    have h12 := hRH ρ hnt
    unfold IsOnCriticalLine at h12
    have := abs_re_le_norm (s - ρ)
    rw [sub_re, hsre, h12] at this
    calc (1 / 4 : ℝ) = |(1 / 4 : ℝ) - 1 / 2| := by norm_num
      _ ≤ _ := this)
  have hB : 0 ≤ Real.log (Bt t) := (Real.log_pos (one_lt_Bt t)).le
  have hl := hlog t ht
  refine hb.trans ?_
  have hL := LRr_pos
  have hA := AL_pos
  calc Real.log (Bt t) / LRr / (1 / 4) + AL * Real.log (Bt t)
      = (4 / LRr + AL) * Real.log (Bt t) := by field_simp
    _ ≤ (4 / LRr + AL) * (C1 * Real.log |t|) := by gcongr
    _ = _ := by ring

/-- Pigeonhole: in `[a, a+1]` there is a point at distance `≥ 1/(2(n+1))` from every point of a
finite set of `n` reals. -/
lemma exists_far_point (a : ℝ) (Γ : Finset ℝ) :
    ∃ T ∈ Icc a (a + 1), ∀ γ ∈ Γ, 1 / (2 * ((Γ.card : ℝ) + 1)) ≤ |T - γ| := by
  classical
  set n := Γ.card
  set δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  set P : ℕ → ℝ := fun k => a + k / ((n : ℝ) + 1)
  -- the bad indices for `γ`
  set bad : ℝ → Finset ℕ := fun γ => (Finset.range (n + 2)).filter fun k => |P k - γ| < δ
  have hbad1 : ∀ γ, (bad γ).card ≤ 1 := by
    intro γ
    rw [Finset.card_le_one]
    intro k hk l hl
    simp only [bad, Finset.mem_filter] at hk hl
    have h1 : |P k - P l| < 2 * δ := by
      calc |P k - P l| = |(P k - γ) - (P l - γ)| := by ring_nf
        _ ≤ |P k - γ| + |P l - γ| := abs_sub _ _
        _ < δ + δ := add_lt_add hk.2 hl.2
        _ = 2 * δ := by ring
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have h2 : |P k - P l| = |(k : ℝ) - l| / ((n : ℝ) + 1) := by
      simp only [P]; rw [show a + k / ((n : ℝ) + 1) - (a + l / ((n : ℝ) + 1)) =
        ((k : ℝ) - l) / ((n : ℝ) + 1) by field_simp; ring, abs_div, abs_of_pos hn1]
    rw [h2] at h1
    have h3 : |(k : ℝ) - l| < 1 := by
      have : 2 * δ = 1 / ((n : ℝ) + 1) := by simp only [δ]; field_simp
      rw [this, div_lt_div_iff_of_pos_right hn1] at h1; exact h1
    have : (k : ℤ) = l := by
      have h4 : |((k : ℤ) - l : ℤ)| < 1 := by exact_mod_cast h3
      have h5 := abs_lt.1 h4
      omega
    exact_mod_cast this
  have hcard : (Γ.biUnion bad).card < (Finset.range (n + 2)).card := by
    calc (Γ.biUnion bad).card ≤ ∑ γ ∈ Γ, (bad γ).card := Finset.card_biUnion_le
      _ ≤ ∑ γ ∈ Γ, 1 := Finset.sum_le_sum fun γ _ => hbad1 γ
      _ = n := by simp [n]
      _ < n + 2 := by omega
      _ = _ := (Finset.card_range _).symm
  obtain ⟨k, hk, hknot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk' : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  refine ⟨P k, ⟨?_, ?_⟩, fun γ hγ => ?_⟩
  · simp only [P]; have : (0 : ℝ) ≤ k / ((n : ℝ) + 1) := by positivity
    linarith
  · simp only [P]
    have : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk'
    linarith
  · by_contra hlt
    push_neg at hlt
    exact hknot (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_filter.2 ⟨hk, hlt⟩⟩)

lemma norm_le_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt h

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

/-- Under RH, a nontrivial zero with `|Im ρ − (t)| ≤ 4/5` lies within `1.302` of `3/2 + it`. -/
lemma near_of_RH (hRH : RiemannHypothesis') {ρ : ℂ} (hρ : IsNonTrivialZero ρ) {t : ℝ}
    (ht : |ρ.im - t| ≤ 4 / 5) : ‖ρ - cT t‖ ≤ 7 / 5 * (93 / 100) := by
  have h12 := hRH ρ hρ
  unfold IsOnCriticalLine at h12
  apply norm_le_of_sq (by norm_num)
  rw [sub_re, sub_im, cT_re, cT_im, h12]
  have := sq_abs (ρ.im - t)
  have : (ρ.im - t) ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  nlinarith

/-- **Good heights under RH.** In every `[a, a+1]` (`a ≥ 3`) there is `T` with no zero of height
`T` and `‖ζ'/ζ(σ + iT)‖ ≤ C log² T` for `1/4 ≤ σ ≤ 2`. -/
theorem good_height_RH (hRH : RiemannHypothesis') :
    ∃ C > 0, ∀ a : ℝ, 3 ≤ a → ∃ T ∈ Icc a (a + 1),
      (∀ ρ : ℂ, IsNonTrivialZero ρ → ρ.im ≠ T) ∧
      ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
        ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ 2 := by
  obtain ⟨C1, hC1, hlog⟩ := log_Bt_le
  have hL := LRr_pos
  have hA := AL_pos
  refine ⟨C1 / LRr * (16 / 3 + 4 * C1 / LRr) + AL * C1, by positivity, fun a ha => ?_⟩
  classical
  set W : Finset ℂ := (zerosUpTo_finite (a + 2)).toFinset.filter
    (fun ρ => a - 3 / 10 ≤ ρ.im ∧ ρ.im ≤ a + 13 / 10) with hW
  set Γ : Finset ℝ := W.image Complex.im
  have hWmem : ∀ ρ ∈ W, IsNonTrivialZero ρ ∧ a - 3 / 10 ≤ ρ.im ∧ ρ.im ≤ a + 13 / 10 := by
    intro ρ hρ
    rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.2⟩
  have ht0 : 3 ≤ |a + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hcountW := count_window ht0 W (fun ρ hρ => by
    obtain ⟨hnt, h1, h2⟩ := hWmem ρ hρ
    refine ⟨hnt.1, near_of_RH hRH hnt ?_⟩
    rw [abs_le]; constructor <;> linarith)
  have hcardΓ : ((Γ.card : ℕ) : ℝ) ≤ Real.log (Bt (a + 1 / 2)) / LRr := by
    refine le_trans ?_ hcountW
    have h1 : Γ.card ≤ W.card := Finset.card_image_le
    have h2 : W.card ≤ ∑ ρ ∈ W, zeroMultiplicity ρ := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨hnt, -⟩ := hWmem ρ hρ
      refine zeroMultiplicity_pos ?_ hnt.1
      intro h; have := hnt.2.2; rw [h] at this; simp at this
    exact_mod_cast h1.trans h2
  obtain ⟨T, hT, hfar⟩ := exists_far_point a Γ
  set δ : ℝ := 1 / (10 / 3 + 2 * ((Γ.card : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 3 / 10 := by
    rw [hδdef, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg Γ.card : (0 : ℝ) ≤ _)]
  have hδ2 : δ ≤ 1 / (2 * ((Γ.card : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hT3 : 3 ≤ T := by linarith [hT.1]
  have hfarall : ∀ ρ : ℂ, IsNonTrivialZero ρ → δ ≤ |T - ρ.im| := by
    intro ρ hρ
    by_cases hin : a - 3 / 10 ≤ ρ.im ∧ ρ.im ≤ a + 13 / 10
    · have hρW : ρ ∈ W := by
        rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨⟨hρ, ?_⟩, hin⟩
        rw [abs_le]; constructor <;> linarith [hin.1, hin.2]
      exact hδ2.trans (hfar _ (Finset.mem_image_of_mem _ hρW))
    · rw [not_and_or, not_le, not_le] at hin
      rcases hin with h | h
      · rw [abs_of_pos (by linarith [hT.1])]; linarith [hT.1]
      · rw [abs_of_neg (by linarith [hT.2])]; linarith [hT.2]
  refine ⟨T, hT, fun ρ hρ h => ?_, fun σ hσ1 hσ2 => ?_⟩
  · have := hfarall ρ hρ; rw [h, sub_self, abs_zero] at this; linarith
  set s : ℂ := (σ : ℂ) + T * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = T := by simp [s]
  have hTabs : 3 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT3
  have hs : ‖s - cT T‖ ≤ 7 / 5 * (9 / 10) := by
    have : s - cT T = ((σ - 3 / 2 : ℝ) : ℂ) := by simp only [s, cT]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzs : riemannZeta s ≠ 0 := by
    intro h
    have hnt := zero_re_pos_isNonTrivial h (by rw [hsre]; linarith)
    have := hfarall s hnt; rw [hsim, sub_self, abs_zero] at this; linarith
  have hb := logDeriv_le_of_dist hTabs hs hzs hδ (fun ρ hρ hnear => by
    have hnt := zero_re_pos_isNonTrivial hρ (near_zero_re hnear)
    have h1 := hfarall ρ hnt
    have h2 := abs_im_le_norm (s - ρ)
    rw [sub_im, hsim] at h2
    linarith)
  refine hb.trans ?_
  -- constants
  set L : ℝ := Real.log T
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (by norm_num) hT3; linarith [one_lt_log_three]
  have hBT : Real.log (Bt T) ≤ C1 * L := by
    have := hlog T hTabs; rwa [abs_of_pos (by linarith)] at this
  have hBa : Real.log (Bt (a + 1 / 2)) ≤ 2 * C1 * L := by
    have h1 := hlog (a + 1 / 2) ht0
    rw [abs_of_pos (by linarith)] at h1
    have h2 : Real.log (a + 1 / 2) ≤ 2 * L := by
      have : a + 1 / 2 ≤ T ^ 2 := by nlinarith [hT.1]
      calc Real.log (a + 1 / 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    nlinarith
  have hinvδ : 1 / δ ≤ (16 / 3 + 4 * C1 / LRr) * L := by
    rw [hδdef, one_div_one_div]
    have : (Γ.card : ℝ) ≤ 2 * C1 * L / LRr :=
      hcardΓ.trans (div_le_div_of_nonneg_right hBa hL.le)
    have h4 : 2 * C1 * L / LRr = 2 * C1 / LRr * L := by ring
    rw [h4] at this
    have h6 : (16 / 3 + 4 * C1 / LRr) * L = 16 / 3 * L + 2 * (2 * C1 / LRr * L) := by ring
    rw [h6]
    linarith
  have hB0 : 0 ≤ Real.log (Bt T) := (Real.log_pos (one_lt_Bt T)).le
  calc Real.log (Bt T) / LRr / δ + AL * Real.log (Bt T)
      = Real.log (Bt T) / LRr * (1 / δ) + AL * Real.log (Bt T) := by ring
    _ ≤ C1 * L / LRr * ((16 / 3 + 4 * C1 / LRr) * L) + AL * (C1 * L) := by
        exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right hBT hL.le) hinvδ
          (one_div_nonneg.2 hδ.le) (div_nonneg (mul_nonneg hC1.le (by linarith)) hL.le))
          (mul_le_mul_of_nonneg_left hBT hA.le)
    _ ≤ C1 * L / LRr * ((16 / 3 + 4 * C1 / LRr) * L) + AL * (C1 * L ^ 2) := by
        have hLL : L ≤ L ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL hC1.le) hA.le
        linarith
    _ = (C1 / LRr * (16 / 3 + 4 * C1 / LRr) + AL * C1) * L ^ 2 := by ring

lemma im_ge_fourteen {ρ : ℂ} (hρ : IsNonTrivialZero ρ) : 14 ≤ |ρ.im| := by
  by_contra h
  exact zeta_ne_zero_strip_lt_fourteen hρ.2.1 hρ.2.2 (not_le.1 h) hρ.1

/-- Under RH: `∑_{|Im ρ| ≤ T} m(ρ)/|ρ| ≤ C log² T` for `T ≥ 3`. -/
theorem zero_sum_RH (hRH : RiemannHypothesis') :
    ∃ C > 0, ∀ T : ℝ, 3 ≤ T →
      ∑ ρ ∈ (zerosUpTo_finite T).toFinset, (zeroMultiplicity ρ : ℝ) / ‖ρ‖ ≤
        C * Real.log T ^ 2 := by
  obtain ⟨C1, hC1, hlog⟩ := log_Bt_le
  have hL := LRr_pos
  refine ⟨8 * C1 / LRr, by positivity, fun T hT => ?_⟩
  classical
  set Z := (zerosUpTo_finite T).toFinset with hZ
  have hZmem : ∀ ρ ∈ Z, IsNonTrivialZero ρ ∧ |ρ.im| ≤ T := by
    intro ρ hρ; rw [hZ, Set.Finite.mem_toFinset] at hρ; exact hρ
  set N : ℕ := ⌊T⌋₊
  set k : ℂ → ℕ := fun ρ => ⌊|ρ.im|⌋₊
  have hk : ∀ ρ ∈ Z, k ρ ∈ Finset.Icc 14 N := by
    intro ρ hρ
    obtain ⟨hnt, hle⟩ := hZmem ρ hρ
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.le_floor (by have := im_ge_fourteen hnt; exact_mod_cast this)
    · exact Nat.floor_le_floor hle
  rw [← Finset.sum_fiberwise_of_maps_to hk]
  have hL3 : 1 ≤ Real.log T := by
    have := Real.log_le_log (by norm_num) hT; linarith [one_lt_log_three]
  -- each fiber
  have hfib : ∀ j ∈ Finset.Icc 14 N,
      ∑ ρ ∈ Z with k ρ = j, (zeroMultiplicity ρ : ℝ) / ‖ρ‖ ≤
        2 * C1 * Real.log (T + 1) / LRr * (j : ℝ)⁻¹ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj0 : (14 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjN : (j : ℝ) ≤ T := (Nat.cast_le.2 hj.2).trans (Nat.floor_le (by linarith))
    set F := Z.filter (fun ρ => k ρ = j)
    have hFmem : ∀ ρ ∈ F, IsNonTrivialZero ρ ∧ (j : ℝ) ≤ |ρ.im| ∧ |ρ.im| < j + 1 := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hnt, -⟩ := hZmem ρ hρ.1
      have h1 : k ρ = j := hρ.2
      refine ⟨hnt, ?_, ?_⟩
      · rw [← h1]; exact Nat.floor_le (abs_nonneg _)
      · rw [← h1]; exact Nat.lt_floor_add_one _
    -- bound `1/|ρ| ≤ 1/j`
    have hterm : ∀ ρ ∈ F, (zeroMultiplicity ρ : ℝ) / ‖ρ‖ ≤ (zeroMultiplicity ρ : ℝ) * (j : ℝ)⁻¹ := by
      intro ρ hρ
      obtain ⟨-, h1, -⟩ := hFmem ρ hρ
      have hjpos : (0 : ℝ) < j := by linarith
      rw [div_eq_mul_inv]
      gcongr
      exact h1.trans (abs_im_le_norm ρ)
    -- count with multiplicity: split by the sign of `Im ρ`
    have hcount : ((∑ ρ ∈ F, zeroMultiplicity ρ : ℕ) : ℝ) ≤ 2 * C1 * Real.log (T + 1) / LRr := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => 0 < ρ.im), Nat.cast_add]
      have hlogj : Real.log ((j : ℝ) + 1 / 2) ≤ Real.log (T + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hpos : ((∑ ρ ∈ F with 0 < ρ.im, zeroMultiplicity ρ : ℕ) : ℝ) ≤
          C1 * Real.log (T + 1) / LRr := by
        have ht3 : 3 ≤ |(j : ℝ) + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
        refine (count_window ht3 _ fun ρ hρ => ?_).trans ?_
        · rw [Finset.mem_filter] at hρ
          obtain ⟨hnt, h1, h2⟩ := hFmem ρ hρ.1
          rw [abs_of_pos hρ.2] at h1 h2
          refine ⟨hnt.1, near_of_RH hRH hnt ?_⟩
          rw [abs_le]; constructor <;> linarith
        · have := hlog _ ht3
          rw [abs_of_pos (by linarith)] at this
          apply div_le_div_of_nonneg_right _ hL.le
          nlinarith
      have hneg : ((∑ ρ ∈ F with ¬ 0 < ρ.im, zeroMultiplicity ρ : ℕ) : ℝ) ≤
          C1 * Real.log (T + 1) / LRr := by
        have ht3 : 3 ≤ |-((j : ℝ) + 1 / 2)| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
        refine (count_window ht3 _ fun ρ hρ => ?_).trans ?_
        · rw [Finset.mem_filter] at hρ
          obtain ⟨hnt, h1, h2⟩ := hFmem ρ hρ.1
          have hneg : ρ.im ≤ 0 := not_lt.1 hρ.2
          rw [abs_of_nonpos hneg] at h1 h2
          refine ⟨hnt.1, near_of_RH hRH hnt ?_⟩
          rw [abs_le]; constructor <;> linarith
        · have := hlog _ ht3
          rw [abs_neg, abs_of_pos (by linarith)] at this
          apply div_le_div_of_nonneg_right _ hL.le
          nlinarith
      have h2 : 2 * C1 * Real.log (T + 1) / LRr =
          C1 * Real.log (T + 1) / LRr + C1 * Real.log (T + 1) / LRr := by ring
      linarith
    calc ∑ ρ ∈ F, (zeroMultiplicity ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ F, (zeroMultiplicity ρ : ℝ) * (j : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = ((∑ ρ ∈ F, zeroMultiplicity ρ : ℕ) : ℝ) * (j : ℝ)⁻¹ := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ 2 * C1 * Real.log (T + 1) / LRr * (j : ℝ)⁻¹ := by gcongr
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hharm : ∑ j ∈ Finset.Icc 14 N, (j : ℝ)⁻¹ ≤ 1 + Real.log T := by
    have h1 : ∑ j ∈ Finset.Icc 14 N, (j : ℝ)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
        (fun _ _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
    have h2 : ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    have h3 := harmonic_le_one_add_log N
    have h4 : Real.log N ≤ Real.log T := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
    linarith
  have hlogT1 : Real.log (T + 1) ≤ 2 * Real.log T := by
    have : T + 1 ≤ T ^ 2 := by nlinarith
    calc Real.log (T + 1) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hc0 : 0 ≤ 2 * C1 * Real.log (T + 1) / LRr := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 1 by linarith); positivity
  calc 2 * C1 * Real.log (T + 1) / LRr * ∑ j ∈ Finset.Icc 14 N, (j : ℝ)⁻¹
      ≤ 2 * C1 * Real.log (T + 1) / LRr * (1 + Real.log T) := by gcongr
    _ ≤ 2 * C1 * (2 * Real.log T) / LRr * (2 * Real.log T) := by
        gcongr
        · linarith
    _ = 8 * C1 / LRr * Real.log T ^ 2 := by ring

/-! ## The contour shift past the zeros -/

lemma not_mem_border {z w p : ℂ} (h1 : p.re ≠ z.re) (h2 : p.re ≠ w.re) (h3 : p.im ≠ z.im)
    (h4 : p.im ≠ w.im) : p ∉ RectangleBorder z w := by
  simp [RectangleBorder, mem_reProdIm, h1, h2, h3, h4]

lemma isNonTrivialZero_conj {ρ : ℂ} (h : IsNonTrivialZero ρ) : IsNonTrivialZero (conj ρ) := by
  refine ⟨?_, by simpa using h.2.1, by simpa using h.2.2⟩
  rw [riemannZeta_conj, h.1, map_zero]

lemma differentiableAt_F {x : ℝ} (hx : 0 < x) {s : ℂ} (hs1 : s ≠ 1) (hs0 : s ≠ 0)
    (hz : riemannZeta s ≠ 0) : DifferentiableAt ℂ (F x) s := by
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  exact ((differentiableAt_deriv_riemannZeta hs1).neg.div (differentiableAt_riemannZeta hs1) hz).mul
    ((differentiableAt_id.const_cpow (Or.inl hxne)).div differentiableAt_id hs0)

/-- Local principal part of `F` at a zero `ρ` of `ζ` (`ρ ≠ 0, 1`). -/
lemma F_local_zero {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ1 : ρ ≠ 1) (hρ0 : 0 < ρ.re)
    (hz : riemannZeta ρ = 0) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
      F x s = -(zeroMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) / (s - ρ) + h s := by
  obtain ⟨h, hd, hev⟩ := logDeriv_zeta_local_zero hρ1 hz
  set φ : ℂ → ℂ := fun s => (x : ℂ) ^ s / s with hφ
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hHo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hφd : DifferentiableOn ℂ φ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
    exact ((differentiableAt_id.const_cpow (Or.inl hxne)).div differentiableAt_id hs0)
      |>.differentiableWithinAt
  have hdsl := (differentiableOn_dslope (hHo.mem_nhds hρ0)).2 hφd
  refine ⟨fun s => -(zeroMultiplicity ρ : ℂ) * dslope φ ρ s - h s * φ s, ?_, ?_⟩
  · exact ((differentiableAt_const _).mul (hdsl.differentiableAt (hHo.mem_nhds hρ0))).sub
      (hd.mul (hφd.differentiableAt (hHo.mem_nhds hρ0)))
  · filter_upwards [hev, self_mem_nhdsWithin] with s hs hsρ
    have hsub : s - ρ ≠ 0 := sub_ne_zero.2 hsρ
    simp only [F]
    rw [neg_div, hs, dslope_of_ne _ hsρ, slope_def_field]
    simp only [hφ]
    field_simp
    ring

/-- Local principal part of `F` at `s = 1`. -/
lemma F_local_one {x : ℝ} (hx : 0 < x) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      F x s = (x : ℂ) / (s - 1) + h s := by
  obtain ⟨h, hd, hev⟩ := logDeriv_zeta_local_one
  set φ : ℂ → ℂ := fun s => (x : ℂ) ^ s / s with hφ
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hHo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hφd : DifferentiableOn ℂ φ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
    exact ((differentiableAt_id.const_cpow (Or.inl hxne)).div differentiableAt_id hs0)
      |>.differentiableWithinAt
  have hdsl := (differentiableOn_dslope (hHo.mem_nhds h1)).2 hφd
  refine ⟨fun s => dslope φ 1 s - h s * φ s, ?_, ?_⟩
  · exact (hdsl.differentiableAt (hHo.mem_nhds h1)).sub
      (hd.mul (hφd.differentiableAt (hHo.mem_nhds h1)))
  · filter_upwards [hev, self_mem_nhdsWithin] with s hs hs1
    have hsub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    simp only [F]
    rw [neg_div, hs, dslope_of_ne _ hs1, slope_def_field]
    simp only [hφ, cpow_one, div_one]
    field_simp
    ring

/-- **Contour shift under RH past the zeros**: for a height `T ≥ 3` carrying no zero, the
rectangle `[1/4, 2] × [−T, T]` gives
`∫_{(2)} F = 2π (x − ∑_{|γ| ≤ T} m x^ρ/ρ) + ∫_{(1/4)} F + (horizontal sides)`. -/
theorem rect_RH_zeros (hRH : RiemannHypothesis') {x T : ℝ} (hx : 0 < x) (hT : 3 ≤ T)
    (hgood : ∀ ρ : ℂ, IsNonTrivialZero ρ → ρ.im ≠ T) :
    (∫ t in (-T)..T, F x ((2 : ℝ) + t * I)) =
      2 * π * (x - PartialExplicitSum x T) + (∫ t in (-T)..T, F x ((1 / 4 : ℝ) + t * I)) +
      ((∫ σ in (1 / 4 : ℝ)..2, F x (σ + T * I)) -
        ∫ σ in (1 / 4 : ℝ)..2, F x (σ + (-T : ℝ) * I)) * (-I) := by
  classical
  set Z := (zerosUpTo_finite T).toFinset with hZ
  have hZmem : ∀ ρ ∈ Z, IsNonTrivialZero ρ ∧ |ρ.im| ≤ T := by
    intro ρ hρ; rw [hZ, Set.Finite.mem_toFinset] at hρ; exact hρ
  have h1Z : (1 : ℂ) ∉ Z := by
    intro h; have := (hZmem 1 h).1.2.2; simp at this
  set S : Finset ℂ := insert 1 Z
  set z : ℂ := ⟨1 / 4, -T⟩
  set w : ℂ := ⟨2, T⟩
  have hzw : z.re ≤ w.re := by show (1 / 4 : ℝ) ≤ 2; norm_num
  have hzw' : z.im ≤ w.im := by show -T ≤ T; linarith
  set c : ℂ → ℂ := fun p => if p = 1 then (x : ℂ) else
    -(zeroMultiplicity p : ℂ) * ((x : ℂ) ^ p / p) with hc
  have hzre : z.re = 1 / 4 := rfl
  have hzim : z.im = -T := rfl
  have hwre : w.re = 2 := rfl
  have hwim : w.im = T := rfl
  have hreZ : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => hRH ρ (hZmem ρ hρ).1
  have himZ : ∀ ρ ∈ Z, ρ.im ≠ T ∧ ρ.im ≠ -T := by
    intro ρ hρ
    refine ⟨hgood ρ (hZmem ρ hρ).1, fun h => hgood _ (isNonTrivialZero_conj (hZmem ρ hρ).1) ?_⟩
    simp [h]
  have hS : (S : Set ℂ) ⊆ Rectangle z w := by
    intro p hp
    rw [mem_Rect hzw hzw', hzre, hzim, hwre, hwim]
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp; constructor <;> linarith
    · have h1 := hreZ p hp
      have h2 := abs_le.1 (hZmem p hp).2
      rw [h1]; refine ⟨by norm_num, by norm_num, h2.1, h2.2⟩
  have hSb : Disjoint (RectangleBorder z w) S := by
    rw [Set.disjoint_right]
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · apply not_mem_border <;> simp [hzre, hzim, hwre, hwim] <;> linarith
    · have h1 := hreZ p hp
      obtain ⟨h3, h4⟩ := himZ p hp
      apply not_mem_border
      · rw [hzre, h1]; norm_num
      · rw [hwre, h1]; norm_num
      · rw [hzim]; exact h4
      · rw [hwim]; exact h3
  have hres : RectangleIntegral' (F x) z w = ∑ p ∈ S, c p := by
    apply rect_principal_parts hzw hzw' S hS hSb c
    · intro s hs hsS
      have hre : 1 / 4 ≤ s.re := by
        have := (mem_Rect hzw hzw' s).1 hs; rw [hzre] at this; exact this.1
      have him : |s.im| ≤ T := by
        have := (mem_Rect hzw hzw' s).1 hs; rw [hzim, hwim] at this
        exact abs_le.2 ⟨this.2.2.1, this.2.2.2⟩
      have hs1 : s ≠ 1 := fun h => hsS (h ▸ Finset.mem_insert_self _ _)
      have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre; linarith
      refine differentiableAt_F hx hs1 hs0 fun hzero => hsS ?_
      refine Finset.mem_insert_of_mem ?_
      rw [hZ, Set.Finite.mem_toFinset]
      exact ⟨zero_re_pos_isNonTrivial hzero (by linarith), him⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · obtain ⟨h, hd, hev⟩ := F_local_one hx
        refine ⟨h, hd, ?_⟩
        simp only [hc, if_pos]
        exact hev
      · have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hp)
        obtain ⟨h, hd, hev⟩ := F_local_zero hx hp1 (hZmem p hp).1.2.1 (hZmem p hp).1.1
        refine ⟨h, hd, ?_⟩
        simp only [hc, if_neg hp1]
        exact hev
  have hsum : ∑ p ∈ S, c p = x - PartialExplicitSum x T := by
    rw [Finset.sum_insert h1Z]
    simp only [hc, if_pos]
    have : ∑ p ∈ Z, (if p = 1 then (x : ℂ) else -(zeroMultiplicity p : ℂ) * ((x : ℂ) ^ p / p)) =
        ∑ p ∈ Z, -((zeroMultiplicity p : ℂ) * ((x : ℂ) ^ p / p)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hp)
      rw [if_neg hp1]; ring
    rw [this, Finset.sum_neg_distrib, PartialExplicitSum,
      finsum_mem_eq_finite_toFinset_sum _ (zerosUpTo_finite T), ← hZ]
    ring
  rw [hsum] at hres
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul] at hres
  rw [hzre, hzim, hwre, hwim] at hres
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff h2pi] at hres
  linear_combination (-I) * hres + ((∫ t in (-T)..T, F x ((2 : ℝ) + t * I))
    - 2 * π * (x - PartialExplicitSum x T) - ∫ t in (-T)..T, F x ((1 / 4 : ℝ) + t * I)) * I_sq

/-! ## Von Koch -/

/-- Vertical-line bound from a bound `B` on `|t| ≤ 3` and `K log|t|` on `|t| ≥ 3`. -/
lemma vint_bound_gen {σ B K x T : ℝ} (hσ : 0 < σ) (hx : 1 ≤ x) (hT : 3 ≤ T) (hB : 0 ≤ B)
    (hK : 0 ≤ K)
    (hBb : ∀ t : ℝ, |t| ≤ 3 → ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ B)
    (hKb : ∀ t : ℝ, 3 ≤ |t| →
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ K * Real.log |t|) :
    ‖∫ t in (-T)..T, F x (σ + t * I)‖ ≤
      2 * (4 * B / σ + 2 * K) * x ^ σ * (1 + Real.log T) * Real.log (1 + T) := by
  have hx0 : 0 < x := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hxs : 0 ≤ x ^ σ := Real.rpow_nonneg hx0.le _
  set M : ℝ := (4 * B / σ + 2 * K * Real.log T) * x ^ σ
  have hpt : ∀ t ∈ Ι (-T) T, ‖F x (σ + t * I)‖ ≤ M * (1 + |t|)⁻¹ := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    have htT : |t| ≤ T := abs_le.2 ⟨ht.1.le, ht.2⟩
    refine (norm_F_le hx0 hσ).trans ?_
    have h1t : 0 < 1 + |t| := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1t]
    rcases le_or_gt |t| 3 with h3 | h3
    · have hz := hBb t h3
      have hm : σ ≤ max σ |t| := le_max_left _ _
      have e1 : ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ * x ^ σ / max σ |t|
          ≤ B * x ^ σ / σ := by gcongr
      have e2 : B * x ^ σ / σ * (1 + |t|) ≤ 4 * B / σ * x ^ σ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
        have : (4 * B / σ * x ^ σ) * σ = 4 * B * x ^ σ := by field_simp
        rw [this]; nlinarith [mul_nonneg hB hxs]
      have e3 : 4 * B / σ * x ^ σ ≤ M := by
        simp only [M]; have : 0 ≤ 2 * K * Real.log T * x ^ σ := by positivity
        nlinarith
      calc _ ≤ B * x ^ σ / σ * (1 + |t|) := by gcongr
        _ ≤ _ := e2.trans e3
    · have hz := hKb t h3.le
      have hlt : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith) htT
      have hm : |t| ≤ max σ |t| := le_max_right _ _
      have ht0 : 0 < |t| := by linarith
      have e1 : ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ * x ^ σ / max σ |t|
          ≤ K * Real.log T * x ^ σ / |t| := by
        gcongr; exact hz.trans (by gcongr)
      have e2 : K * Real.log T * x ^ σ / |t| * (1 + |t|) ≤ 2 * K * Real.log T * x ^ σ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
        have : 0 ≤ K * Real.log T * x ^ σ := by positivity
        nlinarith
      have e3 : 2 * K * Real.log T * x ^ σ ≤ M := by
        simp only [M]; have : 0 ≤ 4 * B / σ * x ^ σ := by positivity
        nlinarith
      calc _ ≤ K * Real.log T * x ^ σ / |t| * (1 + |t|) := by gcongr
        _ ≤ _ := e2.trans e3
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T ≤ T)
    (Eventually.of_forall fun t ht => hpt t (by rw [uIoc_of_le (by linarith)]; exact ht))
    ((((continuous_const.add continuous_abs).inv₀
      (fun t => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne')).const_mul
      M).intervalIntegrable (-T) T)
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_abs (by linarith)] at hint
  refine hint.trans ?_
  have hlog1 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hM : M ≤ (4 * B / σ + 2 * K) * (1 + Real.log T) * x ^ σ := by
    simp only [M]
    have : 4 * B / σ + 2 * K * Real.log T ≤ (4 * B / σ + 2 * K) * (1 + Real.log T) := by
      have : 0 ≤ 4 * B / σ := by positivity
      nlinarith
    gcongr
  calc M * (2 * Real.log (1 + T)) ≤ (4 * B / σ + 2 * K) * (1 + Real.log T) * x ^ σ *
        (2 * Real.log (1 + T)) := by gcongr
    _ = _ := by ring

lemma conj_vline (σ T : ℝ) : (σ : ℂ) + ((-T : ℝ) : ℂ) * I = conj ((σ : ℂ) + (T : ℂ) * I) := by
  apply Complex.ext <;> simp

/-- **Von Koch at half-integers** (under RH): `|ψ(x) − x| ≤ C √x log² x`, `x = N + 1/2`,
`N ≥ 3`. -/
theorem vonKoch_halfint (hRH : RiemannHypothesis') :
    ∃ C ≥ 0, ∀ N : ℕ, 3 ≤ N →
      |ChebyshevPsi ((N : ℝ) + 1 / 2) - ((N : ℝ) + 1 / 2)| ≤
        C * Real.sqrt ((N : ℝ) + 1 / 2) * Real.log ((N : ℝ) + 1 / 2) ^ 2 := by
  obtain ⟨Ch, hCh, hgoodh⟩ := good_height_RH hRH
  obtain ⟨Cz, hCz, hzs⟩ := zero_sum_RH hRH
  obtain ⟨B, hB, hBb⟩ := logDerivZeta_bound_seg hRH (σ := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) 3
  obtain ⟨K, hK, hKb⟩ := logDerivZeta_quarter_RH hRH
  have hS2 := S2_nonneg
  refine ⟨4 * S2 / π + 16 * Cz + 40 * (16 * B + 2 * K) + 56 * Ch, by positivity,
    fun N hN => ?_⟩
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hx72 : 7 / 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx3 : 3 ≤ x ^ 3 := by
    have : (7 / 2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx72 3
    norm_num at this; linarith
  obtain ⟨T, hT, hgood, hhor⟩ := hgoodh (x ^ 3) hx3
  have hT3 : 3 ≤ T := le_trans hx3 hT.1
  have hT0 : 0 < T := by linarith
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlogT : Real.log T ≤ 4 * L := by
    have h1 : T ≤ 2 * x ^ 3 := by linarith [hT.2]
    have h2 : Real.log T ≤ Real.log (2 * x ^ 3) := Real.log_le_log hT0 h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2; linarith
  have hlogT1 : Real.log (1 + T) ≤ 4 * L := by
    have h1 : 1 + T ≤ 2 * x ^ 3 := by linarith [hT.2]
    have h2 : Real.log (1 + T) ≤ Real.log (2 * x ^ 3) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2; linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hsq : Real.log T ^ 2 ≤ 16 * L ^ 2 := by nlinarith
  set P : ℝ := Real.sqrt x with hP
  have hP1 : 1 ≤ P := by rw [hP, Real.one_le_sqrt]; linarith
  -- pieces
  have hrect := rect_RH_zeros hRH hx0 hT3 hgood
  set V2 := ∫ t in (-T)..T, F x ((2 : ℝ) + t * I)
  set V1 := ∫ t in (-T)..T, F x ((1 / 4 : ℝ) + t * I)
  set Ht := ∫ σ in (1 / 4 : ℝ)..2, F x (σ + T * I)
  set Hb := ∫ σ in (1 / 4 : ℝ)..2, F x (σ + (-T : ℝ) * I)
  set PES := PartialExplicitSum x T
  have hPerron : PerronTruncated x 2 T = ((2 * π : ℝ) : ℂ)⁻¹ * V2 := rfl
  -- Perron error
  have hPE := perron_error_halfint (by omega : 1 ≤ N) hT0
  rw [← hx] at hPE
  have hPE' : 4 * x ^ 3 / (π * T) * S2 ≤ 4 * S2 / π := by
    rw [show 4 * x ^ 3 / (π * T) * S2 = 4 * S2 / π * (x ^ 3 / T) by field_simp]
    have : x ^ 3 / T ≤ 1 := (div_le_one hT0).2 hT.1
    have : 0 ≤ 4 * S2 / π := by positivity
    nlinarith
  -- the zero sum
  have hPES : ‖PES‖ ≤ 16 * Cz * P * L ^ 2 := by
    have hfin := zerosUpTo_finite T
    have e : PES = ∑ ρ ∈ hfin.toFinset, (zeroMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
      simp only [PES, PartialExplicitSum]; exact finsum_mem_eq_finite_toFinset_sum _ hfin
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ρ ∈ hfin.toFinset, ‖(zeroMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ =
        P * ((zeroMultiplicity ρ : ℝ) / ‖ρ‖) := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      have h12 : ρ.re = 1 / 2 := hRH ρ hρ.1
      rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hx0, h12, Complex.norm_natCast, hP,
        Real.sqrt_eq_rpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    calc P * ∑ ρ ∈ hfin.toFinset, (zeroMultiplicity ρ : ℝ) / ‖ρ‖ ≤ P * (Cz * Real.log T ^ 2) := by
          gcongr; exact hzs T hT3
      _ ≤ P * (Cz * (16 * L ^ 2)) := by gcongr
      _ = 16 * Cz * P * L ^ 2 := by ring
  -- the vertical line `Re s = 1/4`
  have hV1 : ‖V1‖ ≤ 40 * (16 * B + 2 * K) * P * L ^ 2 := by
    have h := vint_bound_gen (σ := 1 / 4) (B := B) (K := K) (x := x) (T := T) (by norm_num) hx1
      hT3 hB hK.le (fun t ht => hBb t ht) (fun t ht => hKb t ht)
    refine h.trans ?_
    have hx14 : x ^ (1 / 4 : ℝ) ≤ P := by
      rw [hP, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h1 : 1 + Real.log T ≤ 5 * L := by linarith
    have hlog10 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
    have hc : 0 ≤ 2 * (4 * B / (1 / 4) + 2 * K) := by positivity
    calc 2 * (4 * B / (1 / 4) + 2 * K) * x ^ (1 / 4 : ℝ) * (1 + Real.log T) * Real.log (1 + T)
        ≤ 2 * (4 * B / (1 / 4) + 2 * K) * P * (5 * L) * (4 * L) := by
          gcongr
      _ = 40 * (16 * B + 2 * K) * P * L ^ 2 := by ring
  -- the horizontal sides
  have hHor : ∀ T' : ℝ, |T'| = T → ‖∫ σ in (1 / 4 : ℝ)..2, F x (σ + T' * I)‖ ≤ 28 * Ch * P * L ^ 2 := by
    intro T' hT'
    have hb : ∀ σ ∈ Ι (1 / 4 : ℝ) 2, ‖F x (σ + T' * I)‖ ≤ Ch * Real.log T ^ 2 * x ^ 2 / T := by
      intro σ hσ
      rw [uIoc_of_le (by norm_num)] at hσ
      have hσ0 : 0 < σ := by linarith [hσ.1]
      refine (norm_F_le hx0 hσ0).trans ?_
      have hz : ‖deriv riemannZeta (σ + T' * I) / riemannZeta (σ + T' * I)‖ ≤
          Ch * Real.log T ^ 2 := by
        rcases abs_eq (by linarith : (0 : ℝ) ≤ T) |>.1 hT' with h | h
        · rw [h]; exact hhor σ hσ.1.le hσ.2
        · rw [h, conj_vline, norm_logDeriv_conj]; exact hhor σ hσ.1.le hσ.2
      have hm : T ≤ max σ |T'| := by rw [hT']; exact le_max_right _ _
      have hxσ : x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hσ.2
      rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at hxσ
      have : 0 ≤ Ch * Real.log T ^ 2 := by positivity
      exact div_le_div₀ (by positivity) (mul_le_mul hz hxσ (by positivity) this) hT0 hm
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hxT : x ^ 2 / T ≤ 1 := by
      rw [div_le_one hT0]; nlinarith [hT.1]
    have e : Ch * Real.log T ^ 2 * x ^ 2 / T * |2 - 1 / 4| =
        7 / 4 * (Ch * Real.log T ^ 2) * (x ^ 2 / T) := by
      rw [show |(2 : ℝ) - 1 / 4| = 7 / 4 by norm_num]; ring
    rw [e]
    have h0 : 0 ≤ Ch * Real.log T ^ 2 := by positivity
    calc 7 / 4 * (Ch * Real.log T ^ 2) * (x ^ 2 / T) ≤ 7 / 4 * (Ch * Real.log T ^ 2) * 1 := by
          gcongr
      _ ≤ 7 / 4 * (Ch * (16 * L ^ 2)) * P := by
          have : Ch * Real.log T ^ 2 ≤ Ch * (16 * L ^ 2) := by gcongr
          nlinarith [mul_nonneg hCh.le (sq_nonneg L)]
      _ = 28 * Ch * P * L ^ 2 := by ring
  have hHt := hHor T (abs_of_pos hT0)
  have hHb := hHor (-T) (by rw [abs_neg, abs_of_pos hT0])
  -- assemble
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hPx : PerronTruncated x 2 T - (x : ℂ) =
      -PES + ((2 * π : ℝ) : ℂ)⁻¹ * (V1 + (Ht - Hb) * (-I)) := by
    rw [hPerron, hrect]; field_simp; push_cast; ring
  have hPxn : ‖PerronTruncated x 2 T - (x : ℂ)‖ ≤ ‖PES‖ + ‖V1‖ + ‖Ht‖ + ‖Hb‖ := by
    rw [hPx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_two_pi_inv]
    have h2pi : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have : ‖V1 + (Ht - Hb) * (-I)‖ ≤ ‖V1‖ + ‖Ht‖ + ‖Hb‖ := by
      calc ‖V1 + (Ht - Hb) * (-I)‖ ≤ ‖V1‖ + ‖Ht - Hb‖ * ‖-I‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖V1‖ + (‖Ht‖ + ‖Hb‖) * 1 := by
            rw [norm_neg, norm_I]; gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    have : (2 * π)⁻¹ * ‖V1 + (Ht - Hb) * (-I)‖ ≤ ‖V1‖ + ‖Ht‖ + ‖Hb‖ := by
      calc (2 * π)⁻¹ * ‖V1 + (Ht - Hb) * (-I)‖ ≤ 1 * (‖V1‖ + ‖Ht‖ + ‖Hb‖) := by gcongr
        _ = _ := one_mul _
    linarith
  have hmain : |ChebyshevPsi x - x| ≤ 4 * S2 / π +
      (16 * Cz + 40 * (16 * B + 2 * K) + 56 * Ch) * (P * L ^ 2) := by
    have e : (|ChebyshevPsi x - x| : ℝ) =
        ‖((ChebyshevPsi x : ℝ) : ℂ) - PerronTruncated x 2 T + (PerronTruncated x 2 T - x)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev] at hPE
    have e2 : (16 * Cz + 40 * (16 * B + 2 * K) + 56 * Ch) * (P * L ^ 2) =
        16 * Cz * P * L ^ 2 + 40 * (16 * B + 2 * K) * P * L ^ 2 + 28 * Ch * P * L ^ 2 +
          28 * Ch * P * L ^ 2 := by ring
    linarith
  refine hmain.trans ?_
  have hPL : 1 ≤ P * L ^ 2 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hL1)
  have : 4 * S2 / π ≤ 4 * S2 / π * (P * L ^ 2) :=
    le_mul_of_one_le_right (by positivity) hPL
  calc 4 * S2 / π + (16 * Cz + 40 * (16 * B + 2 * K) + 56 * Ch) * (P * L ^ 2)
      ≤ 4 * S2 / π * (P * L ^ 2) + (16 * Cz + 40 * (16 * B + 2 * K) + 56 * Ch) * (P * L ^ 2) := by
        linarith
    _ = _ := by ring

end EF

/-- **Von Koch (1901)** (the target `Chebyshev_bound_under_RH_statement`): under RH,
`|ψ(x) − x| ≤ C √x log² x` for all `x ≥ 2`. -/
theorem vonKoch : Chebyshev_bound_under_RH_statement := by
  intro hRH
  obtain ⟨C0, hC0, hb⟩ := EF.vonKoch_halfint hRH
  obtain ⟨C1, hC1, hsmall⟩ := EF.RH_psi_growth hRH (ε := 1 / 4) (by norm_num) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 * C0 + 1 / (2 * Real.log 2 ^ 2) + 2 * C1 + 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  have hS : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  have hfinal : ∀ A : ℝ, 0 ≤ A → A ≤ 8 * C0 + 1 / (2 * Real.log 2 ^ 2) + 2 * C1 + 1 →
      A * Real.sqrt x * Real.log x ^ 2 ≤
        (8 * C0 + 1 / (2 * Real.log 2 ^ 2) + 2 * C1 + 1) * Real.sqrt x * Real.log x ^ 2 := by
    intro A hA hAle
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hAle hS
  rcases lt_or_ge x 4 with h4 | h4
  · -- small `x`: `x^{3/4} ≤ 2 √x`
    have h := hsmall x hx
    have hx34 : x ^ (1 / 2 + 1 / 4 : ℝ) ≤ 2 * Real.sqrt x := by
      rw [Real.rpow_add hx0, Real.sqrt_eq_rpow, mul_comm]
      gcongr
      calc x ^ (1 / 4 : ℝ) ≤ 4 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx0.le h4.le (by norm_num)
        _ ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc |ChebyshevPsi x - x| ≤ C1 * x ^ (1 / 2 + 1 / 4 : ℝ) * Real.log x ^ 2 := h
      _ ≤ C1 * (2 * Real.sqrt x) * Real.log x ^ 2 := by gcongr
      _ = (2 * C1) * Real.sqrt x * Real.log x ^ 2 := by ring
      _ ≤ _ := by
          have h0 : 0 ≤ 8 * C0 + 1 / (2 * Real.log 2 ^ 2) := by positivity
          exact hfinal _ (by positivity) (by linarith)
  · have hfl : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0.le
    set N : ℕ := ⌊x⌋.toNat with hN
    have hNfl : ((N : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by rw [hN, Int.toNat_of_nonneg hfl]
    have hNx : (N : ℝ) ≤ x := by
      have := Int.floor_le x; rw [← hNfl] at this; exact_mod_cast this
    have hxN : x < N + 1 := by
      have := Int.lt_floor_add_one x; rw [← hNfl] at this; exact_mod_cast this
    have hN3 : 3 ≤ N := by
      have : (2 : ℝ) < N := by linarith
      have : 2 < N := by exact_mod_cast this
      omega
    set x' : ℝ := (N : ℝ) + 1 / 2 with hx'
    have hfloor : ⌊x'⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff, ← hNfl]; push_cast; constructor <;> linarith
    have hpsi : ChebyshevPsi x = ChebyshevPsi x' := EF.ChebyshevPsi_eq_of_floor_eq hfloor.symm
    have hb' := hb N hN3
    rw [← hx'] at hb'
    have hx'0 : 0 < x' := by positivity
    have hx'2 : x' ≤ 2 * x := by linarith
    have hsq : Real.sqrt x' ≤ 2 * Real.sqrt x := by
      calc Real.sqrt x' ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hx'2
        _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
        _ ≤ 2 * Real.sqrt x := by
            gcongr
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hLx' : Real.log x' ≤ 2 * Real.log x := by
      have : Real.log x' ≤ Real.log (2 * x) := Real.log_le_log hx'0 hx'2
      rw [Real.log_mul (by norm_num) hx0.ne'] at this; linarith
    have hLx'0 : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
    have hsq2 : Real.log x' ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
    have h1 : C0 * Real.sqrt x' * Real.log x' ^ 2 ≤ 8 * C0 * Real.sqrt x * Real.log x ^ 2 := by
      calc C0 * Real.sqrt x' * Real.log x' ^ 2 ≤ C0 * (2 * Real.sqrt x) * (4 * Real.log x ^ 2) := by
            gcongr
        _ = 8 * C0 * Real.sqrt x * Real.log x ^ 2 := by ring
    have h2 : (1 / 2 : ℝ) ≤ 1 / (2 * Real.log 2 ^ 2) * Real.sqrt x * Real.log x ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have : Real.log 2 ^ 2 ≤ Real.log x ^ 2 := by nlinarith
      nlinarith
    calc |ChebyshevPsi x - x| ≤ |ChebyshevPsi x' - x'| + |x' - x| := by
          rw [hpsi]; exact (abs_sub_le _ _ _).trans_eq (by rw [abs_sub_comm x' x])
      _ ≤ C0 * Real.sqrt x' * Real.log x' ^ 2 + 1 / 2 := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ ≤ (8 * C0 + 1 / (2 * Real.log 2 ^ 2)) * Real.sqrt x * Real.log x ^ 2 := by
          nlinarith
      _ ≤ _ := hfinal _ (by positivity) (by linarith)

/-- **`RH_iff_Chebyshev_Growth` without hypotheses**: RH holds iff
`|ψ(x) − x| ≤ C x^{1/2+ε} log² x` (for every `ε > 0`, some `C`, all `x ≥ 2`). The forward
direction is `EF.RH_psi_growth` (contour shift to `Re s = 1/2 + ε`); the converse is
`RH_of_Chebyshev_growth`. -/
theorem RH_iff_Chebyshev_Growth' :
    RiemannHypothesis' ↔ ∀ ε : ℝ, ε > 0 → ∃ C > 0, ∀ x ≥ 2,
      |ChebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε) * (Real.log x) ^ 2 := by
  refine ⟨fun hRH ε hε => ?_, RH_of_Chebyshev_growth⟩
  set ε' : ℝ := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C, hC, hb⟩ := EF.RH_psi_growth hRH hε' hε'1
  refine ⟨C, hC, fun x hx => (hb x hx).trans ?_⟩
  have : x ^ (1 / 2 + ε') ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left ε (1 / 4)])
  have hl : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  gcongr

namespace EF

/-! ## Digamma: Euler's limit formula and a growth bound -/

/-- `g_n(x) = 1_{(0,n]}(x) (1 − x/n)^n`. -/
def gseq (n : ℕ) (x : ℝ) : ℝ := Set.indicator (Ioc 0 (n : ℝ)) (fun x => (1 - x / n) ^ n) x

lemma gseq_nonneg (n : ℕ) (x : ℝ) : 0 ≤ gseq n x := by
  unfold gseq
  by_cases hx : x ∈ Ioc 0 (n : ℝ)
  · rw [indicator_of_mem hx]
    have hn : (0 : ℝ) < n := lt_of_lt_of_le hx.1 hx.2
    exact pow_nonneg (sub_nonneg.2 ((div_le_one hn).2 hx.2)) _
  · rw [indicator_of_notMem hx]

lemma gseq_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : gseq n x ≤ Real.exp (-x) := by
  unfold gseq
  by_cases hxm : x ∈ Ioc 0 (n : ℝ)
  · rw [indicator_of_mem hxm]
    exact Real.one_sub_div_pow_le_exp_neg hxm.2
  · rw [indicator_of_notMem hxm]; exact (Real.exp_pos _).le

lemma gseq_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => gseq n x) atTop (𝓝 (Real.exp (-x))) := by
  apply Tendsto.congr'
  · show ∀ᶠ n : ℕ in atTop, (1 - x / n) ^ n = gseq n x
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [Nat.ceil_le] at hn
    unfold gseq
    rw [indicator_of_mem (show x ∈ Ioc 0 (n : ℝ) from ⟨hx, hn⟩)]
  · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
    ext1 n
    rw [neg_div, ← sub_eq_add_neg]

lemma gseq_measurable (n : ℕ) : Measurable (gseq n) := by
  unfold gseq
  exact Measurable.indicator (by fun_prop) measurableSet_Ioc

lemma rpow_le_add_rpow {x a b σ : ℝ} (hx : 0 < x) (ha : a ≤ σ) (hb : σ ≤ b) :
    x ^ (σ - 1) ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hx h (by linarith : a - 1 ≤ σ - 1)
    linarith [Real.rpow_nonneg hx.le (b - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : σ - 1 ≤ b - 1)
    linarith [Real.rpow_nonneg hx.le (a - 1)]

lemma integrableOn_gseq_cpow {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (gseq n x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent hs).mono' ?_ ?_
  · refine ((Complex.measurable_ofReal.comp (gseq_measurable n)).mul ?_).aestronglyMeasurable
    exact (Complex.measurable_ofReal.pow_const _)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gseq_nonneg n x),
      norm_cpow_eq_rpow_re_of_pos hx]
    simp only [sub_re, one_re]
    exact mul_le_mul_of_nonneg_right (gseq_le_exp n (le_of_lt hx)) (Real.rpow_nonneg hx.le _)

lemma GammaSeq_eq_integral_gseq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq s n = ∫ x in Ioi (0 : ℝ), (gseq n x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  have e : ∀ x : ℝ, (gseq n x : ℂ) * (x : ℂ) ^ (s - 1) =
      Set.indicator (Ioc 0 (n : ℝ)) (fun x : ℝ => ((1 - x / n) ^ n : ℝ) * (x : ℂ) ^ (s - 1)) x := by
    intro x
    unfold gseq
    by_cases hx : x ∈ Ioc 0 (n : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  simp_rw [e]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

/-- **Uniform Euler limit**: `‖Γₙ(s) − Γ(s)‖ ≤ εₙ(a,b)` for `a ≤ Re s ≤ b`. -/
lemma norm_GammaSeq_sub_Gamma_le {a b : ℝ} (ha : 0 < a) {s : ℂ} (hsa : a ≤ s.re)
    (hsb : s.re ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖GammaSeq s n - Gamma s‖ ≤
      ∫ x in Ioi (0 : ℝ), |gseq n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)) := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hb : 0 < b := lt_of_lt_of_le hs hsb
  rw [GammaSeq_eq_integral_gseq hs hn, Gamma_eq_integral hs, GammaIntegral,
    ← integral_sub (integrableOn_gseq_cpow hs n) (GammaIntegral_convergent hs)]
  have hdom : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1))
      (Ioi 0) := (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)
  have hint : IntegrableOn
      (fun x : ℝ => |gseq n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))) (Ioi 0) := by
    refine hdom.mono' ?_ ?_
    · refine (((gseq_measurable n).sub (by fun_prop)).abs.mul ?_).aestronglyMeasurable
      exact (measurable_id.pow_const _).add (measurable_id.pow_const _)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have h1 := gseq_nonneg n x
      have h2 := gseq_le_exp n (le_of_lt hx)
      have hab : 0 ≤ x ^ (a - 1) + x ^ (b - 1) :=
        add_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.rpow_nonneg (le_of_lt hx) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hab)]
      have : |gseq n x - Real.exp (-x)| ≤ Real.exp (-x) := by
        rw [abs_le]; constructor <;> linarith
      calc |gseq n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))
          ≤ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1)) := by gcongr
        _ = _ := by ring
  apply norm_integral_le_of_norm_le hint
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  rw [← sub_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp only [sub_re, one_re]
  rw [show ((gseq n x : ℂ) - ((Real.exp (-x) : ℝ) : ℂ)) = ((gseq n x - Real.exp (-x) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (rpow_le_add_rpow hx hsa hsb) (abs_nonneg _)

lemma tendsto_gseq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ),
      |gseq n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))) atTop (𝓝 0) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hdom : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1))
      (Ioi 0) := (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)
  suffices h : Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ),
      |gseq n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (0 : ℝ))) by simpa using h
  refine tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun x => Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1)) ?_ hdom ?_ ?_
  · intro n
    refine (((gseq_measurable n).sub (by fun_prop)).abs.mul ?_).aestronglyMeasurable
    exact (measurable_id.pow_const _).add (measurable_id.pow_const _)
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have h1 := gseq_nonneg n x
    have h2 := gseq_le_exp n (le_of_lt hx)
    have hab' : 0 ≤ x ^ (a - 1) + x ^ (b - 1) :=
      add_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.rpow_nonneg (le_of_lt hx) _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hab')]
    have : |gseq n x - Real.exp (-x)| ≤ Real.exp (-x) := by
      rw [abs_le]; constructor <;> linarith
    calc |gseq n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))
        ≤ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1)) := by gcongr
      _ = _ := by ring
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have := ((gseq_tendsto hx).sub_const (Real.exp (-x))).abs.mul_const (x ^ (a - 1) + x ^ (b - 1))
    simpa using this

lemma prod_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

lemma differentiableAt_GammaSeq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    DifferentiableAt ℂ (fun s => GammaSeq s n) s := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  unfold GammaSeq
  refine ((differentiableAt_id.const_cpow (Or.inl hn0)).mul_const _).div ?_
    (prod_ne_zero_of_re_pos hs n)
  exact DifferentiableAt.fun_finset_prod fun j _ => differentiableAt_id.add_const _

/-! ### Lemmas of current Mathlib that are not in the pinned Mathlib (ported, Apache-2.0) -/

theorem logDeriv_fun_mul {f g : ℂ → ℂ} (x : ℂ) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt ℂ f x) (hdg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x :=
  logDeriv_mul x hf hg hdf hdg

theorem logDeriv_fun_div {f g : ℂ → ℂ} (x : ℂ) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt ℂ f x) (hdg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f z / g z) x = logDeriv f x - logDeriv g x :=
  logDeriv_div x hf hg hdf hdg

theorem logDeriv_fun_comp {f g : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f (g x))
    (hg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f (g z)) x = logDeriv f (g x) * deriv g x :=
  logDeriv_comp hf hg

theorem logDeriv_fun_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, f i x ≠ 0) (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    logDeriv (fun z => ∏ i ∈ s, f i z) x = ∑ i ∈ s, logDeriv (f i) x := by
  first
    | exact logDeriv_prod hf hd
    | (have h := logDeriv_prod hf hd
       have e : (∏ i ∈ s, f i) = fun z => ∏ i ∈ s, f i z := by funext z; simp [Finset.prod_apply]
       rwa [e] at h)

/-- Port of Mathlib's `Complex.digamma_one_sub`. -/
theorem digamma_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    digamma (1 - s) = digamma s + π * cot (π * s) := by
  have (m : ℕ) : s ≠ -m := by simpa using hs (-m)
  have (m : ℕ) : 1 - s ≠ -m := fun _ ↦ hs (1 + m) (by push_cast; grind)
  have := congr(logDeriv $(funext Gamma_mul_Gamma_one_sub) s)
  rw [logDeriv_fun_mul, logDeriv_fun_div, ← Function.comp_def Gamma, ← Function.comp_def sin,
    logDeriv_comp, logDeriv_comp] at this <;>
    try first | fun_prop | grind [sin_eq_zero_iff, ofReal_ne_zero, Real.pi_ne_zero]
  simp [digamma_def] at this ⊢
  grind

lemma logDeriv_GammaSeq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    logDeriv (fun s => GammaSeq s n) s =
      Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hfac : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have e : (fun s => GammaSeq s n) = fun s : ℂ => ((n : ℂ) ^ s * (Nat.factorial n : ℂ)) /
      (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) := by
    funext s; rfl
  rw [e, logDeriv_div]
  · rw [logDeriv_mul_const _ _ hfac]
    have h1 : logDeriv (fun s : ℂ => (n : ℂ) ^ s) s = Complex.log n := by
      rw [logDeriv_apply]
      have := (hasStrictDerivAt_const_cpow (x := (n : ℂ)) (y := s) (Or.inl hn0)).hasDerivAt
      rw [this.deriv]
      have hne : (n : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
      field_simp
    rw [h1]
    have h2 : logDeriv (fun s : ℂ => ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) s =
        ∑ j ∈ Finset.range (n + 1), 1 / (s + j) := by
      have := logDeriv_fun_prod (s := Finset.range (n + 1)) (f := fun (j : ℕ) (s : ℂ) => s + (j : ℂ))
        (x := s) (fun j _ => by
          intro h; have := congrArg Complex.re h; simp at this
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith) (fun j _ => differentiableAt_id.add_const _)
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [logDeriv_apply]
      have : deriv (fun s : ℂ => s + (j : ℂ)) s = 1 := by
        rw [deriv_add_const, deriv_id'']
      rw [this]
    rw [h2]
  · exact mul_ne_zero (by rw [Ne, cpow_eq_zero_iff]; tauto) hfac
  · exact prod_ne_zero_of_re_pos hs n
  · exact (differentiableAt_id.const_cpow (Or.inl hn0)).mul_const _
  · exact DifferentiableAt.fun_finset_prod fun j _ => differentiableAt_id.add_const _

/-- **Euler's limit for the digamma function** (`Re s > 0`):
`ψ(s) = lim (log n − ∑_{j ≤ n} 1/(s+j))`. -/
theorem tendsto_digamma {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)) atTop
      (𝓝 (digamma s)) := by
  set a : ℝ := s.re / 2
  set b : ℝ := s.re + 1
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by simp only [a, b]; linarith
  set U : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hsU : s ∈ U := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have hunif : TendstoUniformlyOn (fun (n : ℕ) (w : ℂ) => GammaSeq w n) Gamma atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tendsto_gseq_integral ha hab
    filter_upwards [(ht.eventually (gt_mem_nhds hε)), eventually_ne_atTop 0] with n hn hn0 w hw
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (norm_GammaSeq_sub_Gamma_le ha hw.1.le hw.2.le hn0) hn
  have hder := hunif.tendstoLocallyUniformlyOn.deriv
    (eventually_ne_atTop 0 |>.mono fun n hn w hw =>
      (differentiableAt_GammaSeq (lt_trans ha hw.1) hn).differentiableWithinAt) hUo
  have h1 : Tendsto (fun n : ℕ => deriv (fun w => GammaSeq w n) s) atTop (𝓝 (deriv Gamma s)) :=
    hder.tendsto_at hsU
  have h2 : Tendsto (fun n : ℕ => GammaSeq s n) atTop (𝓝 (Gamma s)) := GammaSeq_tendsto_Gamma s
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have h3 := h1.div h2 hG
  rw [digamma_def, logDeriv_apply]
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← logDeriv_GammaSeq hs hn, logDeriv_apply]; rfl

lemma rpow_three_halves_telescope {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      2 * ((j : ℝ) ^ (-(1 / 2 : ℝ)) - ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (0 : ℝ) < j + 1 := by linarith
  have e1 : ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = 1 / (Real.sqrt ((j : ℝ) + 1)) ^ 3 := by
    rw [Real.rpow_neg hj1.le, show (3 / 2 : ℝ) = (1 / 2) * 3 by norm_num, Real.rpow_mul hj1.le,
      ← Real.sqrt_eq_rpow, one_div]
    norm_cast
  have e2 : (j : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt j := by
    rw [Real.rpow_neg hj0.le, ← Real.sqrt_eq_rpow, one_div]
  have e3 : ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((j : ℝ) + 1) := by
    rw [Real.rpow_neg hj1.le, ← Real.sqrt_eq_rpow, one_div]
  rw [e1, e2, e3]
  set u := Real.sqrt j
  set v := Real.sqrt ((j : ℝ) + 1)
  have hu : 0 < u := Real.sqrt_pos.2 hj0
  have hv : 0 < v := Real.sqrt_pos.2 hj1
  have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have hu2 : u ^ 2 = j := Real.sq_sqrt hj0.le
  have hv2 : v ^ 2 = j + 1 := Real.sq_sqrt hj1.le
  -- `2 (1/u − 1/v) − 1/v³ = (2 v² (v − u) − u) / (u v³)` and `v − u = 1/(v + u)`
  have hvu : (v - u) * (v + u) = 1 := by nlinarith
  have key : u ≤ 2 * v ^ 2 * (v - u) := by
    have h1 : 2 * v ^ 2 * (v - u) * (v + u) = 2 * v ^ 2 := by rw [mul_assoc, hvu, mul_one]
    have h2 : u * (v + u) ≤ 2 * v ^ 2 := by nlinarith
    have hvu0 : 0 < v + u := by linarith
    nlinarith
  rw [div_sub_div _ _ hu.ne' hv.ne', one_mul, mul_one, one_div,
    mul_div_assoc', le_div_iff₀ (by positivity)]
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hu hv, pow_pos hv 3]

lemma sum_rpow_neg_three_halves_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hsplit : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
      1 + ∑ j ∈ Finset.Ico 1 n, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h]
    simp
  rw [hsplit]
  have htel : ∑ j ∈ Finset.Ico 1 n, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      ∑ j ∈ Finset.Ico 1 n, 2 * ((j : ℝ) ^ (-(1 / 2 : ℝ)) - ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
    Finset.sum_le_sum fun j hj => rpow_three_halves_telescope (Finset.mem_Ico.1 hj).1
  have hsum : ∑ j ∈ Finset.Ico 1 n, ((j : ℝ) ^ (-(1 / 2 : ℝ)) - ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) =
      (1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := Finset.sum_Ico_sub (f := fun j : ℕ => (j : ℝ) ^ (-(1 / 2 : ℝ))) h
    simp only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one, zero_add] at this
    rw [show (∑ j ∈ Finset.Ico 1 n, ((j : ℝ) ^ (-(1 / 2 : ℝ)) - ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) =
      -(∑ j ∈ Finset.Ico 1 n, (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) - (j : ℝ) ^ (-(1 / 2 : ℝ)))) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring), this]
    simp
  rw [← Finset.mul_sum, hsum, Real.one_rpow] at htel
  have hn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  linarith

/-- **Growth of digamma**: `|ψ(s)| ≤ 2 + 9 √|s|` for `Re s ≥ 1/2`, `|s| ≥ 1`. -/
theorem norm_digamma_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : 1 ≤ ‖s‖) :
    ‖digamma s‖ ≤ 2 + 9 * Real.sqrt ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  refine le_of_tendsto (tendsto_digamma hs0).norm ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  set S := ‖s‖ with hS
  have hS0 : 0 < S := by linarith
  -- split off the harmonic number
  have e : Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j) =
      ((Real.log n - (harmonic (n + 1) : ℝ) : ℝ) : ℂ) +
        ∑ j ∈ Finset.range (n + 1), (s - 1) / (((j : ℂ) + 1) * (s + j)) := by
    have hh : ((harmonic (n + 1) : ℝ) : ℂ) = ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℂ) + 1) := by
      rw [harmonic]; push_cast; simp only [one_div]
    rw [ofReal_sub, hh, Complex.ofReal_log (Nat.cast_nonneg n), ofReal_natCast]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        1 / ((j : ℂ) + 1) - 1 / (s + j) = (s - 1) / (((j : ℂ) + 1) * (s + j)) := by
      intro j _
      have h1 : (j : ℂ) + 1 ≠ 0 := by norm_cast
      have h2 : s + j ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      field_simp
      ring
    rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    ring
  rw [e]
  have hH1 : |Real.log n - (harmonic (n + 1) : ℝ)| ≤ 2 := by
    have h1 := log_add_one_le_harmonic (n + 1)
    have h2 := harmonic_le_one_add_log (n + 1)
    have h4 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log n + 1 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have := Real.log_le_log (by positivity) this
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have := Real.log_two_lt_d9; linarith
    have h5 : Real.log n ≤ Real.log ((n + 1 + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    push_cast at h1 h2 h4 h5
    rw [abs_le]; constructor <;> linarith
  have hterm : ∀ j ∈ Finset.range (n + 1), ‖(s - 1) / (((j : ℂ) + 1) * (s + j))‖ ≤
      Real.sqrt 2 * ((S + 1) / Real.sqrt S) * ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1' : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hsj1 : S ≤ ‖s + j‖ := by
      rw [hS, ← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_sq (norm_nonneg (s + j))]
      apply Real.sqrt_le_sqrt
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
      nlinarith
    have hsj2 : ((j : ℝ) + 1) / 2 ≤ ‖s + j‖ := by
      have := re_le_norm (s + j); simp at this; linarith
    have hsj3 : Real.sqrt (S * (((j : ℝ) + 1) / 2)) ≤ ‖s + j‖ := by
      rw [Real.sqrt_le_left (norm_nonneg _)]
      nlinarith [norm_nonneg (s + j)]
    have hnum : ‖s - 1‖ ≤ S + 1 := by
      refine (norm_sub_le _ _).trans ?_; simp [hS]
    rw [norm_div, norm_mul]
    have hj1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [hj1]
    have hpos : 0 < Real.sqrt (S * (((j : ℝ) + 1) / 2)) := Real.sqrt_pos.2 (by positivity)
    have e2 : Real.sqrt 2 * ((S + 1) / Real.sqrt S) * ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
        (S + 1) / (((j : ℝ) + 1) * Real.sqrt (S * (((j : ℝ) + 1) / 2))) := by
      rw [Real.sqrt_mul hS0.le, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.rpow_neg hj1'.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hj1', Real.rpow_one, ← Real.sqrt_eq_rpow]
      have h1 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.2 hj1'
      have h2 : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
      have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      field_simp
    rw [e2]
    calc ‖s - 1‖ / (((j : ℝ) + 1) * ‖s + j‖) ≤ (S + 1) / (((j : ℝ) + 1) * ‖s + j‖) := by
          gcongr
      _ ≤ (S + 1) / (((j : ℝ) + 1) * Real.sqrt (S * (((j : ℝ) + 1) / 2))) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have h3 := sum_rpow_neg_three_halves_le (n + 1)
  have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  have hSS : (S + 1) / Real.sqrt S ≤ 2 * Real.sqrt S := by
    rw [div_le_iff₀ hsqS, mul_assoc, Real.mul_self_sqrt hS0.le]
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc : 0 ≤ Real.sqrt 2 * ((S + 1) / Real.sqrt S) := by positivity
  have hnorm := norm_add_le ((((Real.log n - (harmonic (n + 1) : ℝ)) : ℝ) : ℂ))
    (∑ j ∈ Finset.range (n + 1), (s - 1) / (((j : ℂ) + 1) * (s + j)))
  have hsn := norm_sum_le (Finset.range (n + 1)) (fun j => (s - 1) / (((j : ℂ) + 1) * (s + j)))
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hmul : Real.sqrt 2 * ((S + 1) / Real.sqrt S) *
      ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      Real.sqrt 2 * ((S + 1) / Real.sqrt S) * 3 := mul_le_mul_of_nonneg_left h3 hc
  have hfin : Real.sqrt 2 * ((S + 1) / Real.sqrt S) * 3 ≤ 3 / 2 * (2 * Real.sqrt S) * 3 := by
    gcongr
  linarith

end EF

namespace EF

/-! ## Zeros in the left half-plane: the trivial zeros, all simple -/

/-- The functional equation in the form used here: for `Re s ≤ 0`, `s ≠ 0`,
`ζ(s) = 2 (2π)^{s−1} Γ(1−s) cos(π(1−s)/2) ζ(1−s)`. -/
lemma zeta_eq_fe {s : ℂ} (hs : ∀ n : ℕ, 1 - s ≠ -n) (hs0 : s ≠ 0) :
    riemannZeta s = 2 * (2 * π) ^ (-(1 - s)) * Gamma (1 - s) * cos (π * (1 - s) / 2) *
      riemannZeta (1 - s) := by
  have h := riemannZeta_one_sub (s := 1 - s) hs (by intro h; apply hs0; linear_combination -h)
  rwa [sub_sub_cancel] at h

/-- **Zeros with `Re s ≤ 0` are the trivial zeros `−2, −4, …`.** -/
theorem zeta_zero_of_re_nonpos {s : ℂ} (hz : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ k : ℕ, s = -2 * ((k : ℂ) + 1) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, riemannZeta_zero] at hz; norm_num at hz
  have hw : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hre1 : 1 ≤ (1 - s).re := by simp; linarith
  have hfe := zeta_eq_fe hw hs0
  rw [hz] at hfe
  have h2π : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push_neg; intro h
    exfalso; exact two_ne_zero (mul_eq_zero.1 h |>.resolve_right (by exact_mod_cast Real.pi_ne_zero))
  have hG : Gamma (1 - s) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hζ : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1
  have hcos : cos (π * (1 - s) / 2) = 0 := by
    rcases mul_eq_zero.1 hfe.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · norm_num at h
          · exact absurd h h2π
        · exact absurd h hG
      · exact h
    · exact absurd h hζ
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have : π * (1 - s) = (2 * k + 1) * π := by linear_combination 2 * hk
    have : (1 - s) = 2 * k + 1 := mul_left_cancel₀ hpi (by linear_combination this)
    linear_combination -this
  have hk0 : 0 < k := by
    rcases lt_trichotomy k 0 with h | h | h
    · exfalso
      have := congrArg Complex.re hsk
      simp at this
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · exfalso; apply hs0; rw [hsk, h]; simp
    · exact h
  refine ⟨(k - 1).toNat, ?_⟩
  rw [hsk]
  have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have h' : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast this
  rw [h']; ring

/-- **The trivial zeros are simple**: `zeroMultiplicity (−2(k+1)) = 1`. -/
theorem zeroMultiplicity_trivial (k : ℕ) : zeroMultiplicity (-2 * ((k : ℂ) + 1)) = 1 := by
  set s0 : ℂ := -2 * ((k : ℂ) + 1) with hs0def
  have hs0re : s0.re = -2 * ((k : ℝ) + 1) := by simp [s0]
  have hs0ne1 : s0 ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s0] at this; linarith
  have hA : AnalyticAt ℂ riemannZeta s0 := analyticAt_riemannZeta hs0ne1
  have hz : riemannZeta s0 = 0 := by
    have := riemannZeta_neg_two_mul_nat_add_one k
    simpa [s0] using this
  -- the two factors near `s0`
  set g : ℂ → ℂ := fun s => 2 * (2 * π) ^ (-(1 - s)) * Gamma (1 - s) * riemannZeta (1 - s)
  set c : ℂ → ℂ := fun s => cos (π * (1 - s) / 2)
  have hev : riemannZeta =ᶠ[𝓝 s0] fun s => g s * c s := by
    have hopen : ∀ᶠ s in 𝓝 s0, s.re < 0 :=
      (continuous_re.tendsto s0).eventually (gt_mem_nhds (by rw [hs0re]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
    filter_upwards [hopen] with s hs
    have hw : ∀ n : ℕ, 1 - s ≠ -n := by
      intro n h; have := congrArg Complex.re h; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hsne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
    rw [zeta_eq_fe hw hsne]; simp only [g, c]; ring
  have hwne : ∀ m : ℕ, 1 - s0 ≠ -m := by
    intro n h; have := congrArg Complex.re h; simp [s0] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h1s0 : 1 - s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s0] at this; linarith
  have hgA : DifferentiableAt ℂ g s0 := by
    have h2 : (2 * (π : ℂ)) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    have hsub : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s0 := (differentiableAt_const _).sub differentiableAt_id
    refine (((differentiableAt_const _).mul ((hsub.neg).const_cpow (Or.inl h2))).mul ?_).mul ?_
    · exact (differentiableAt_Gamma _ hwne).comp s0 hsub
    · exact (differentiableAt_riemannZeta h1s0).comp s0 hsub
  have hcA : HasDerivAt c (π / 2 * Complex.sin (π * (1 - s0) / 2)) s0 := by
    have := ((hasDerivAt_id s0).const_sub 1).const_mul (π : ℂ) |>.div_const 2 |>.ccos
    convert this using 1
    · rfl
    · simp only [id]; ring
  have hc0 : c s0 = 0 := by
    simp only [c, s0]
    rw [Complex.cos_eq_zero_iff]
    refine ⟨(k : ℤ) + 1, ?_⟩
    push_cast; ring
  have hsin : Complex.sin (π * (1 - s0) / 2) ≠ 0 := by
    intro h
    have h1 := Complex.sin_sq_add_cos_sq (π * (1 - s0) / 2)
    have h2 : Complex.cos (π * (1 - s0) / 2) = 0 := hc0
    rw [h, h2] at h1; norm_num at h1
  have hg0 : g s0 ≠ 0 := by
    have h2π : (2 * (π : ℂ)) ^ (-(1 - s0)) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push_neg; intro h
      exfalso; exact two_ne_zero (mul_eq_zero.1 h |>.resolve_right (by exact_mod_cast Real.pi_ne_zero))
    have hG : Gamma (1 - s0) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [s0]; positivity)
    have hζ : riemannZeta (1 - s0) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s0]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    simp only [g]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2π) hG) hζ
  have hderiv : deriv riemannZeta s0 ≠ 0 := by
    rw [hev.deriv_eq]
    have := hgA.hasDerivAt.mul hcA
    rw [show (fun s => g s * c s) = g * c from rfl, this.deriv, hc0, mul_zero, zero_add]
    exact mul_ne_zero hg0 (mul_ne_zero (by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero this two_ne_zero) hsin)
  have := hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hderiv
  unfold zeroMultiplicity
  rw [this]; rfl

end EF

namespace EF

/-! ## `ζ'/ζ` in the left half-plane -/

lemma two_cot_two_mul_add_tan {z : ℂ} (hs : Complex.sin z ≠ 0) (hc : Complex.cos z ≠ 0) :
    2 * Complex.cot (2 * z) + Complex.tan z = Complex.cot z := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos,
    Complex.cos_two_mul, Complex.sin_two_mul]
  have h1 := Complex.sin_sq_add_cos_sq z
  field_simp
  linear_combination h1

/-- Port of Mathlib's `logDeriv_riemannZeta_one_sub` (Terence Tao, Mathlib
`NumberTheory/LSeries/RiemannZetaLogDeriv.lean`, Apache-2.0), which is not in the pinned Mathlib. -/
theorem logDeriv_riemannZeta_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      -logDeriv riemannZeta (1 - s) + log (2 * π) - digamma s + π / 2 * tan (π * s / 2) := by
  have h2π : 2 * (π : ℂ) ≠ 0 := mod_cast by positivity
  have (m : ℕ) : s ≠ -m := mod_cast hs (-m)
  have : s ≠ 1 := mod_cast hs 1
  have : cos (π * s / 2) ≠ 0 :=
    mt cos_eq_zero_iff.mp fun ⟨k, _⟩ ↦ hs (2 * k + 1) (mod_cast by grind)
  have : HasDerivAt (fun z : ℂ ↦ π * z / 2) (π / 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (π : ℂ)).div_const 2
  have := (hasDerivAt_neg' s).differentiableAt.const_cpow (Or.inl h2π)
  have : riemannZeta ∘ (1 - ·) =ᶠ[𝓝 s]
      fun z ↦ 2 * (2 * π) ^ (-z) * Gamma z * cos (π * z / 2) * riemannZeta z := by
    filter_upwards [isClosed_range_intCast.isOpen_compl.mem_nhds (by grind)] with z hz
    rw [Set.mem_compl_iff, Set.mem_range, not_exists] at hz
    exact riemannZeta_one_sub (fun n h ↦ hz (-n) (by simp [h])) (by grind [hz 1])
  have hc : logDeriv (fun z : ℂ => (2 * (π : ℂ)) ^ (-z)) s = -log (2 * π) := by
    rw [logDeriv_apply, ((hasDerivAt_neg' s).const_cpow (Or.inl h2π)).deriv]
    have hne : (2 * (π : ℂ)) ^ (-s) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
    field_simp
  have := (logDeriv_congr_nhds this).eq_of_nhds
  rw [logDeriv_comp, logDeriv_fun_mul, logDeriv_fun_mul, logDeriv_fun_mul, logDeriv_fun_mul,
    logDeriv_fun_comp (f := cos), ← digamma_def] at this
  <;> first | fun_prop | simp_all; try grind [differentiableAt_riemannZeta, Gamma_ne_zero, hs 0]

/-- **Functional equation for `ζ'/ζ` in cotangent form**: for non-integer `s` with `ζ(s) ≠ 0`,
`ζ'/ζ(s) = −ζ'/ζ(1−s) + log 2π − ψ(1−s) + (π/2) cot(πs/2)`. -/
theorem logDeriv_zeta_reflect {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (hz : riemannZeta s ≠ 0) :
    deriv riemannZeta s / riemannZeta s =
      -(deriv riemannZeta (1 - s) / riemannZeta (1 - s)) + Complex.log (2 * π) -
        digamma (1 - s) + π / 2 * Complex.cot (π * s / 2) := by
  have h := logDeriv_riemannZeta_one_sub hs hz
  rw [logDeriv_apply, logDeriv_apply] at h
  rw [h, digamma_one_sub hs]
  have hsin : Complex.sin (π * s / 2) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs (2 * k)
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : π * s = π * (2 * k) := by linear_combination 2 * hk
    have := mul_left_cancel₀ hpi this
    exact_mod_cast this
  have hcos : Complex.cos (π * s / 2) ≠ 0 := by
    rw [Ne, Complex.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs (2 * k + 1)
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : π * s = π * (2 * k + 1) := by linear_combination 2 * hk
    have := mul_left_cancel₀ hpi this
    exact_mod_cast this
  have key := two_cot_two_mul_add_tan hsin hcos
  rw [show 2 * (π * s / 2) = π * s by ring] at key
  linear_combination (π / 2 : ℂ) * key

/-- `|cot z| ≤ 2` for `|Im z| ≥ 1`. -/
lemma norm_cot_le_two {z : ℂ} (hz : 1 ≤ |z.im|) : ‖Complex.cot z‖ ≤ 2 := by
  rw [Complex.cot_eq_exp_ratio, norm_div, norm_mul, norm_I, one_mul]
  set e := Complex.exp (2 * I * z)
  have he : ‖e‖ = Real.exp (-2 * z.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hexp2 : 3 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2; linarith
  rcases le_or_gt 0 z.im with hpos | hneg
  · rw [abs_of_nonneg hpos] at hz
    have hsmall : ‖e‖ ≤ 1 / 3 := by
      rw [he]
      have : Real.exp (-2 * z.im) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-2) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
      rw [h2] at this
      have : 1 / Real.exp 2 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hexp2
      linarith
    have hnum : ‖e + 1‖ ≤ 4 / 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hden : 2 / 3 ≤ ‖1 - e‖ := by
      have := norm_sub_norm_le (1 : ℂ) e; rw [norm_one] at this; linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  · rw [abs_of_neg hneg] at hz
    have hbig : 3 ≤ ‖e‖ := by
      rw [he]
      have : Real.exp 2 ≤ Real.exp (-2 * z.im) := Real.exp_le_exp.2 (by linarith)
      linarith
    have hnum : ‖e + 1‖ ≤ ‖e‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
    have hden : ‖e‖ - 1 ≤ ‖1 - e‖ := by
      have := norm_sub_norm_le e (1 : ℂ); rw [norm_one, norm_sub_rev] at this; linarith
    rw [div_le_iff₀ (by linarith)]; linarith

/-- `|cot z| ≤ 1` on the lines `Re z = −(K + 1/2)π`. -/
lemma norm_cot_le_one_of_re {z : ℂ} (K : ℕ) (hz : z.re = -((K : ℝ) + 1 / 2) * π) :
    ‖Complex.cot z‖ ≤ 1 := by
  rw [Complex.cot_eq_exp_ratio, norm_div, norm_mul, norm_I, one_mul]
  have he : Complex.exp (2 * I * z) = -((Real.exp (-2 * z.im) : ℝ) : ℂ) := by
    have h1 : 2 * I * z = (-2 * z.im : ℝ) + ((2 * z.re : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [h1, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
    have hc : Complex.cos ((2 * z.re : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_cos, hz]
      have : 2 * (-((K : ℝ) + 1 / 2) * π) = -(2 * K + 1) * π := by ring
      rw [this, neg_mul, Real.cos_neg]
      have := Real.cos_nat_mul_pi (2 * K + 1)
      push_cast at this
      rw [this]; push_cast; simp [pow_succ, pow_mul]
    have hs : Complex.sin ((2 * z.re : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, hz]
      have : 2 * (-((K : ℝ) + 1 / 2) * π) = -(((2 * K + 1 : ℕ) : ℝ) * π) := by push_cast; ring
      rw [this, Real.sin_neg, Real.sin_nat_mul_pi]; simp
    rw [hc, hs]; ring
  rw [he]
  set r : ℝ := Real.exp (-2 * z.im)
  have hr : 0 < r := Real.exp_pos _
  have h1 : ‖-(r : ℂ) + 1‖ = |1 - r| := by
    rw [show -(r : ℂ) + 1 = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  have h2 : ‖1 - -(r : ℂ)‖ = 1 + r := by
    rw [show 1 - -(r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [h1, h2, div_le_one (by linarith), abs_le]
  constructor <;> linarith

/-- For `Re w ≥ 2`: `‖ζ'/ζ(w)‖ ≤ ∑ Λ(n)/n²`. -/
lemma norm_logDeriv_le_S2 {w : ℂ} (hw : 2 ≤ w.re) :
    ‖deriv riemannZeta w / riemannZeta w‖ ≤ S2 := by
  have h := LogDerivativeDirichlet w (by linarith)
  rw [← norm_neg, ← neg_div, h]
  have hs : Summable fun n : ℕ => ‖(Λ n : ℂ) / (n : ℂ) ^ w‖ :=
    (vonMangoldtLSeriesSummable (s := w) (by linarith)).norm
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine hs.tsum_le_tsum (fun n => ?_) (summable_vonMangoldt_norm one_lt_two)
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  rw [norm_div, norm_div, norm_natCast_cpow_of_pos hn, norm_natCast_cpow_of_pos hn]
  simp only [ofReal_re]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ w.re := Real.rpow_le_rpow_of_exponent_le hn1 hw
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) this

/-- **Bound for `ζ'/ζ` in the left half-plane**: for non-integer `s` with `Re s ≤ −1` and
`|cot(πs/2)| ≤ 2`, `‖ζ'/ζ(s)‖ ≤ S₂ + ‖log 2π‖ + 2 + 9√|1−s| + π`. -/
theorem logDeriv_zeta_left {s : ℂ} (hre : s.re ≤ -1) (hs : ∀ n : ℤ, s ≠ n)
    (hcot : ‖Complex.cot (π * s / 2)‖ ≤ 2) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤
      S2 + ‖Complex.log (2 * π)‖ + (2 + 9 * Real.sqrt ‖1 - s‖) + π := by
  have hz : riemannZeta s ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := zeta_zero_of_re_nonpos h (by linarith)
    exact hs (-2 * ((k : ℤ) + 1)) (by rw [hk]; push_cast; ring)
  rw [logDeriv_zeta_reflect hs hz]
  have h1 : 2 ≤ (1 - s).re := by simp; linarith
  have h2 : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ S2 := norm_logDeriv_le_S2 h1
  have h3 : ‖digamma (1 - s)‖ ≤ 2 + 9 * Real.sqrt ‖1 - s‖ :=
    norm_digamma_le (by linarith) (by linarith [re_le_norm (1 - s)])
  have h4 : ‖(π : ℂ) / 2 * Complex.cot (π * s / 2)‖ ≤ π := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_ofNat]
    nlinarith [Real.pi_pos]
  calc ‖-(deriv riemannZeta (1 - s) / riemannZeta (1 - s)) + Complex.log (2 * π) -
        digamma (1 - s) + π / 2 * Complex.cot (π * s / 2)‖
      ≤ ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ + ‖Complex.log (2 * π)‖ +
          ‖digamma (1 - s)‖ + ‖(π : ℂ) / 2 * Complex.cot (π * s / 2)‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
        refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
        rw [norm_neg]
    _ ≤ _ := by linarith

end EF

namespace EF

/-! ## Symmetry of multiplicities and unconditional local zero counts -/

/-- Uniqueness of the coefficient of a simple pole. -/
lemma pole_coeff_unique {f : ℂ → ℂ} {p a b : ℂ} {h1 h2 : ℂ → ℂ} (hc1 : ContinuousAt h1 p)
    (hc2 : ContinuousAt h2 p) (e1 : ∀ᶠ s in 𝓝[≠] p, f s = a / (s - p) + h1 s)
    (e2 : ∀ᶠ s in 𝓝[≠] p, f s = b / (s - p) + h2 s) : a = b := by
  have hlim : Tendsto (fun s => (s - p) * (h2 s - h1 s)) (𝓝[≠] p) (𝓝 0) := by
    have h1' : Tendsto (fun s : ℂ => s - p) (𝓝[≠] p) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h2' : Tendsto (fun s => h2 s - h1 s) (𝓝[≠] p) (𝓝 (h2 p - h1 p)) :=
      ((hc2.sub hc1).tendsto).mono_left nhdsWithin_le_nhds
    simpa using h1'.mul h2'
  have hev : (fun s => (s - p) * (h2 s - h1 s)) =ᶠ[𝓝[≠] p] fun _ => a - b := by
    filter_upwards [e1, e2, self_mem_nhdsWithin] with s hs1 hs2 hsp
    have hsub : s - p ≠ 0 := sub_ne_zero.2 hsp
    have : a / (s - p) + h1 s = b / (s - p) + h2 s := hs1.symm.trans hs2
    field_simp at this ⊢
    linear_combination -this
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  exact sub_eq_zero.1 this.symm

lemma tendsto_conj_nhdsNE (p : ℂ) : Tendsto (fun s : ℂ => conj s) (𝓝[≠] (conj p)) (𝓝[≠] p) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have := (Complex.continuous_conj.tendsto (conj p)).mono_left (nhdsWithin_le_nhds (s := {conj p}ᶜ))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h; apply hs; simp only [mem_singleton_iff] at h ⊢; rw [← h]; simp

/-- `m(ρ̄) = m(ρ)` at a zero `ρ ≠ 1`. -/
theorem zeroMultiplicity_conj {ρ : ℂ} (hρ1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    zeroMultiplicity (conj ρ) = zeroMultiplicity ρ := by
  have hρ1' : conj ρ ≠ 1 := by intro h; apply hρ1; rw [← conj_conj ρ, h]; simp
  have hz' : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, hz, map_zero]
  obtain ⟨h, hd, hev⟩ := logDeriv_zeta_local_zero hρ1 hz
  obtain ⟨h', hd', hev'⟩ := logDeriv_zeta_local_zero hρ1' hz'
  have hev2 : ∀ᶠ s in 𝓝[≠] (conj ρ), deriv riemannZeta s / riemannZeta s =
      (zeroMultiplicity ρ : ℂ) / (s - conj ρ) + conj (h (conj s)) := by
    filter_upwards [(tendsto_conj_nhdsNE ρ).eventually hev] with s hs
    have e := logDerivZeta_conj (conj s)
    simp only [Pi.div_apply, conj_conj] at e
    rw [e, hs, map_add, map_div₀, Complex.conj_natCast, map_sub, conj_conj]
  have hc : ContinuousAt (fun s => conj (h (conj s))) (conj ρ) := by
    have h1 : ContinuousAt h (conj (conj ρ)) := by rw [conj_conj]; exact hd.continuousAt
    exact (Complex.continuous_conj.continuousAt.comp
      (ContinuousAt.comp (g := h) h1 Complex.continuous_conj.continuousAt))
  have := pole_coeff_unique hd'.continuousAt hc hev' hev2
  exact_mod_cast this

/-- `m(1 − ρ) = m(ρ)` at a nontrivial zero `ρ`. -/
theorem zeroMultiplicity_one_sub {ρ : ℂ} (hρ : IsNonTrivialZero ρ) :
    zeroMultiplicity (1 - ρ) = zeroMultiplicity ρ := by
  have hρ' : IsNonTrivialZero (1 - ρ) := zero_symmetry' ρ hρ
  have hρ1 : ρ ≠ 1 := by intro h; have := hρ.2.2; rw [h] at this; simp at this
  have hρ1' : 1 - ρ ≠ 1 := by intro h; have := hρ'.2.2; rw [h] at this; simp at this
  set p := 1 - ρ
  obtain ⟨h, hd, hev⟩ := logDeriv_zeta_local_zero hρ1 hρ.1
  obtain ⟨h', hd', hev'⟩ := logDeriv_zeta_local_zero hρ1' hρ'.1
  -- the elementary part of the functional equation
  set E : ℂ → ℂ := fun w => Complex.log (2 * π) - digamma (1 - w) + π / 2 * Complex.cot (π * w / 2)
  have hnotint : ∀ w : ℂ, 0 < w.re → w.re < 1 → ∀ n : ℤ, w ≠ n := by
    intro w h0 h1 n hn
    have := congrArg Complex.re hn; simp at this
    rw [this] at h0 h1
    have h0' : (0 : ℤ) < n := by exact_mod_cast h0
    have h1' : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hHo : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hGd : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    refine (differentiableAt_Gamma _ fun m hm => ?_).differentiableWithinAt
    have hw' : 0 < w.re := hw
    rw [hm] at hw'; simp at hw'
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hψc : ContinuousAt digamma ρ := by
    have hρ0 : 0 < ρ.re := hρ.2.1
    have h1 : ContinuousAt (deriv Gamma) ρ :=
      ((hGd.deriv hHo).differentiableAt (hHo.mem_nhds hρ0)).continuousAt
    have h2 : ContinuousAt Gamma ρ := (hGd.differentiableAt (hHo.mem_nhds hρ0)).continuousAt
    have : digamma = fun w => deriv Gamma w / Gamma w := by
      funext w; rw [digamma_def, logDeriv_apply]
    rw [this]
    exact h1.div h2 (Gamma_ne_zero_of_re_pos hρ0)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsinp : Complex.sin (π * p / 2) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have : p = 2 * k := mul_left_cancel₀ hpi (by linear_combination 2 * hk)
    exact hnotint p hρ'.2.1 hρ'.2.2 (2 * k) (by rw [this]; push_cast; ring)
  have hEc : ContinuousAt E p := by
    have hc1 : ContinuousAt (fun w : ℂ => digamma (1 - w)) p := by
      have : ContinuousAt (fun w : ℂ => 1 - w) p := by fun_prop
      have h1p : 1 - p = ρ := by simp [p]
      exact ContinuousAt.comp (g := digamma) (by rw [h1p]; exact hψc) this
    have hc2 : ContinuousAt (fun w : ℂ => Complex.cot (π * w / 2)) p := by
      have : (fun w : ℂ => Complex.cot (π * w / 2)) =
          fun w => Complex.cos (π * w / 2) / Complex.sin (π * w / 2) := by
        funext w; rw [Complex.cot_eq_cos_div_sin]
      rw [this]
      exact (by fun_prop : ContinuousAt (fun w : ℂ => Complex.cos (π * w / 2)) p).div
        (by fun_prop) hsinp
    exact (continuousAt_const.sub hc1).add (continuousAt_const.mul hc2)
  have htend : Tendsto (fun w : ℂ => 1 - w) (𝓝[≠] p) (𝓝[≠] ρ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => 1 - w) (𝓝 p) (𝓝 (1 - p)) := by
        exact ((continuous_const.sub continuous_id).tendsto p)
      have h1p : 1 - p = ρ := by simp [p]
      rw [h1p] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h; apply hw; simp only [mem_singleton_iff] at h ⊢
      simp only [p]; linear_combination -h
  have hstrip : ∀ᶠ w in 𝓝 p, 0 < w.re ∧ w.re < 1 := by
    have h1 : ∀ᶠ w in 𝓝 p, 0 < w.re := (continuous_re.tendsto p).eventually (lt_mem_nhds hρ'.2.1)
    have h2 : ∀ᶠ w in 𝓝 p, w.re < 1 := (continuous_re.tendsto p).eventually (gt_mem_nhds hρ'.2.2)
    exact h1.and h2
  have hev2 : ∀ᶠ w in 𝓝[≠] p, deriv riemannZeta w / riemannZeta w =
      (zeroMultiplicity ρ : ℂ) / (w - p) + (-h (1 - w) + E w) := by
    filter_upwards [htend.eventually hev, hstrip.filter_mono nhdsWithin_le_nhds,
      eventually_ne_zero_nhdsNE p, self_mem_nhdsWithin] with w hw hws hwz hwp
    rw [logDeriv_zeta_reflect (hnotint w hws.1 hws.2) hwz, hw]
    have hsub : w - p ≠ 0 := sub_ne_zero.2 hwp
    have hsub' : 1 - w - ρ ≠ 0 := by
      intro h; apply hsub; simp only [p]; linear_combination -h
    simp only [E]
    field_simp
    simp only [p]
    ring
  have hc1 : ContinuousAt (fun w => -h (1 - w) + E w) p := by
    have h1p : 1 - p = ρ := by simp [p]
    have : ContinuousAt (fun w : ℂ => h (1 - w)) p :=
      ContinuousAt.comp (g := h) (by rw [h1p]; exact hd.continuousAt) (by fun_prop)
    exact this.neg.add hEc
  have := pole_coeff_unique hd'.continuousAt hc1 hev' hev2
  exact_mod_cast this

/-- `m(1 − ρ̄) = m(ρ)` at a nontrivial zero. -/
theorem zeroMultiplicity_reflect {ρ : ℂ} (hρ : IsNonTrivialZero ρ) :
    zeroMultiplicity (1 - conj ρ) = zeroMultiplicity ρ := by
  have hρc : IsNonTrivialZero (conj ρ) := isNonTrivialZero_conj hρ
  rw [zeroMultiplicity_one_sub hρc]
  have hρ1 : ρ ≠ 1 := by intro h; have := hρ.2.2; rw [h] at this; simp at this
  exact zeroMultiplicity_conj hρ1 hρ.1

lemma near_of_half {ρ : ℂ} (h1 : 1 / 2 ≤ ρ.re) (h2 : ρ.re ≤ 1) {t : ℝ}
    (ht : |ρ.im - t| ≤ 1 / 2) : ‖ρ - cT t‖ ≤ 7 / 5 * (93 / 100) := by
  apply norm_le_of_sq (by norm_num)
  rw [sub_re, sub_im, cT_re, cT_im]
  have : (ρ.im - t) ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  nlinarith

/-- **Unconditional local zero count** (`N(T+1) − N(T) = O(log T)`): the nontrivial zeros with
`T < Im ρ ≤ T + 1`, counted with multiplicity, number at most `C log T` (`T ≥ 3`). Zeros with
`Re ρ ≥ 1/2` are counted by Jensen (`count_window`), the others through `ρ ↦ 1 − ρ̄`, which
preserves multiplicities (`zeroMultiplicity_reflect`). -/
theorem zero_window_count :
    ∃ C > 0, ∀ T : ℝ, 3 ≤ T →
      ((∑ ρ ∈ (zerosUpTo_finite (T + 1)).toFinset.filter (fun ρ => T < ρ.im ∧ ρ.im ≤ T + 1),
        zeroMultiplicity ρ : ℕ) : ℝ) ≤ C * Real.log T := by
  obtain ⟨C1, hC1, hlog⟩ := log_Bt_le
  have hL := LRr_pos
  refine ⟨4 * C1 / LRr, by positivity, fun T hT => ?_⟩
  classical
  set W := (zerosUpTo_finite (T + 1)).toFinset.filter (fun ρ => T < ρ.im ∧ ρ.im ≤ T + 1)
  have hWmem : ∀ ρ ∈ W, IsNonTrivialZero ρ ∧ T < ρ.im ∧ ρ.im ≤ T + 1 := by
    intro ρ hρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.2⟩
  have ht3 : 3 ≤ |T + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hwin : ∀ ρ ∈ W, |ρ.im - (T + 1 / 2)| ≤ 1 / 2 := by
    intro ρ hρ
    obtain ⟨-, h1, h2⟩ := hWmem ρ hρ
    rw [abs_le]; constructor <;> linarith
  have hB : Real.log (Bt (T + 1 / 2)) / LRr ≤ 2 * C1 * Real.log T / LRr := by
    apply div_le_div_of_nonneg_right _ hL.le
    have h1 := hlog _ ht3
    rw [abs_of_pos (by linarith)] at h1
    have h2 : Real.log (T + 1 / 2) ≤ 2 * Real.log T := by
      have : T + 1 / 2 ≤ T ^ 2 := by nlinarith
      calc Real.log (T + 1 / 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
        _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
    nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not W (fun ρ => 1 / 2 ≤ ρ.re), Nat.cast_add]
  have hA : ((∑ ρ ∈ W with 1 / 2 ≤ ρ.re, zeroMultiplicity ρ : ℕ) : ℝ) ≤
      Real.log (Bt (T + 1 / 2)) / LRr := by
    refine count_window ht3 _ fun ρ hρ => ?_
    rw [Finset.mem_filter] at hρ
    obtain ⟨hnt, -, -⟩ := hWmem ρ hρ.1
    exact ⟨hnt.1, near_of_half hρ.2 hnt.2.2.le (hwin ρ hρ.1)⟩
  have hBpart : ((∑ ρ ∈ W with ¬ 1 / 2 ≤ ρ.re, zeroMultiplicity ρ : ℕ) : ℝ) ≤
      Real.log (Bt (T + 1 / 2)) / LRr := by
    set W2 := W.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re)
    set g : ℂ → ℂ := fun ρ => 1 - conj ρ
    have hginj : Set.InjOn g W2 := by
      intro a _ b _ hab
      simp only [g] at hab
      have : conj a = conj b := by linear_combination -hab
      simpa using congrArg conj this
    have hsum : ∑ ρ ∈ W2, zeroMultiplicity ρ = ∑ ρ ∈ W2.image g, zeroMultiplicity ρ := by
      rw [Finset.sum_image hginj]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [Finset.mem_filter] at hρ
      exact (zeroMultiplicity_reflect (hWmem ρ hρ.1).1).symm
    rw [hsum]
    refine count_window ht3 _ fun w hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_filter] at hρ
    obtain ⟨hnt, -, -⟩ := hWmem ρ hρ.1
    have hnt' : IsNonTrivialZero (1 - conj ρ) := zero_symmetry ρ hnt
    refine ⟨hnt'.1, near_of_half ?_ hnt'.2.2.le ?_⟩
    · simp only [sub_re, one_re, conj_re]; linarith [not_le.1 hρ.2]
    · simp only [sub_im, one_im, conj_im, zero_sub, neg_neg]; exact hwin ρ hρ.1
  have h2 : 4 * C1 / LRr * Real.log T = 2 * C1 * Real.log T / LRr + 2 * C1 * Real.log T / LRr := by
    ring
  linarith

/-- **`N(T+1) − N(T) = O(log T)`** for `ZeroCount`. -/
theorem ZeroCount_window :
    ∃ C > 0, ∀ T : ℝ, 3 ≤ T → ZeroCount (T + 1) - ZeroCount T ≤ C * Real.log T := by
  obtain ⟨C, hC, hb⟩ := zero_window_count
  refine ⟨C, hC, fun T hT => ?_⟩
  classical
  have hfin1 := zeroCountSet_finite (T + 1)
  have hfin0 := zeroCountSet_finite T
  have hsub : hfin0.toFinset ⊆ hfin1.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, hρ.2.1, by linarith [hρ.2.2]⟩
  unfold ZeroCount
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin1, finsum_mem_eq_finite_toFinset_sum _ hfin0,
    ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine le_trans ?_ (hb T hT)
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    obtain ⟨⟨hnt, h0, h1⟩, hnot⟩ := hρ
    have hT' : T < ρ.im := by
      by_contra h; push_neg at h; exact hnot ⟨hnt, h0, h⟩
    refine ⟨⟨hnt, by rw [abs_of_pos h0]; exact h1⟩, hT', h1⟩
  · intro _ _ _; positivity

end EF

namespace EF

/-! ## Unconditional good heights -/

lemma near_of_half' {ρ : ℂ} (h1 : 1 / 2 ≤ ρ.re) (h2 : ρ.re ≤ 1) {t : ℝ}
    (ht : |ρ.im - t| ≤ 4 / 5) : ‖ρ - cT t‖ ≤ 7 / 5 * (93 / 100) := by
  apply norm_le_of_sq (by norm_num)
  rw [sub_re, sub_im, cT_re, cT_im]
  have : (ρ.im - t) ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  nlinarith

/-- Zeros within `4/5` in height of `t`, with multiplicity, number `≤ 2 log B(t)/log(R/r)`. -/
theorem window_mult {t : ℝ} (ht : 3 ≤ |t|) (W : Finset ℂ)
    (hW : ∀ ρ ∈ W, IsNonTrivialZero ρ ∧ |ρ.im - t| ≤ 4 / 5) :
    ((∑ ρ ∈ W, zeroMultiplicity ρ : ℕ) : ℝ) ≤ 2 * (Real.log (Bt t) / LRr) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not W (fun ρ => 1 / 2 ≤ ρ.re), Nat.cast_add, two_mul]
  refine add_le_add ?_ ?_
  · refine count_window ht _ fun ρ hρ => ?_
    rw [Finset.mem_filter] at hρ
    obtain ⟨hnt, hw⟩ := hW ρ hρ.1
    exact ⟨hnt.1, near_of_half' hρ.2 hnt.2.2.le hw⟩
  · set W2 := W.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re)
    set g : ℂ → ℂ := fun ρ => 1 - conj ρ
    have hginj : Set.InjOn g W2 := by
      intro a _ b _ hab
      simp only [g] at hab
      have : conj a = conj b := by linear_combination -hab
      simpa using congrArg conj this
    have hsum : ∑ ρ ∈ W2, zeroMultiplicity ρ = ∑ ρ ∈ W2.image g, zeroMultiplicity ρ := by
      rw [Finset.sum_image hginj]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [Finset.mem_filter] at hρ
      exact (zeroMultiplicity_reflect (hW ρ hρ.1).1).symm
    rw [hsum]
    refine count_window ht _ fun w hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_filter] at hρ
    obtain ⟨hnt, hwin⟩ := hW ρ hρ.1
    have hnt' : IsNonTrivialZero (1 - conj ρ) := zero_symmetry ρ hnt
    refine ⟨hnt'.1, near_of_half' ?_ hnt'.2.2.le ?_⟩
    · simp only [sub_re, one_re, conj_re]; linarith [not_le.1 hρ.2]
    · simp only [sub_im, one_im, conj_im, zero_sub, neg_neg]; exact hwin

/-- **Good heights** (unconditional). -/
theorem good_height :
    ∃ C > 0, ∀ a : ℝ, 3 ≤ a → ∃ T ∈ Icc a (a + 1),
      (∀ ρ : ℂ, IsNonTrivialZero ρ → ρ.im ≠ T) ∧
      ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
        ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ 2 := by
  obtain ⟨C1, hC1, hlog⟩ := log_Bt_le
  have hL := LRr_pos
  have hA := AL_pos
  refine ⟨C1 / LRr * (16 / 3 + 8 * C1 / LRr) + AL * C1, by positivity, fun a ha => ?_⟩
  classical
  set W : Finset ℂ := (zerosUpTo_finite (a + 2)).toFinset.filter
    (fun ρ => a - 3 / 10 ≤ ρ.im ∧ ρ.im ≤ a + 13 / 10) with hW
  set Γ : Finset ℝ := W.image Complex.im
  have hWmem : ∀ ρ ∈ W, IsNonTrivialZero ρ ∧ a - 3 / 10 ≤ ρ.im ∧ ρ.im ≤ a + 13 / 10 := by
    intro ρ hρ
    rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.2⟩
  have ht0 : 3 ≤ |a + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hcountW := window_mult ht0 W (fun ρ hρ => by
    obtain ⟨hnt, h1, h2⟩ := hWmem ρ hρ
    refine ⟨hnt, ?_⟩
    rw [abs_le]; constructor <;> linarith)
  have hcardΓ : ((Γ.card : ℕ) : ℝ) ≤ 2 * (Real.log (Bt (a + 1 / 2)) / LRr) := by
    refine le_trans ?_ hcountW
    have h1 : Γ.card ≤ W.card := Finset.card_image_le
    have h2 : W.card ≤ ∑ ρ ∈ W, zeroMultiplicity ρ := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨hnt, -⟩ := hWmem ρ hρ
      refine zeroMultiplicity_pos ?_ hnt.1
      intro h; have := hnt.2.2; rw [h] at this; simp at this
    exact_mod_cast h1.trans h2
  obtain ⟨T, hT, hfar⟩ := exists_far_point a Γ
  set δ : ℝ := 1 / (10 / 3 + 2 * ((Γ.card : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / (2 * ((Γ.card : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hδ1 : δ ≤ 3 / 10 := by
    rw [hδdef, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg Γ.card : (0 : ℝ) ≤ _)]
  have hT3 : 3 ≤ T := by linarith [hT.1]
  have hfarall : ∀ ρ : ℂ, IsNonTrivialZero ρ → δ ≤ |T - ρ.im| := by
    intro ρ hρ
    by_cases hin : a - 3 / 10 ≤ ρ.im ∧ ρ.im ≤ a + 13 / 10
    · have hρW : ρ ∈ W := by
        rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨⟨hρ, ?_⟩, hin⟩
        rw [abs_le]; constructor <;> linarith [hin.1, hin.2]
      exact hδ2.trans (hfar _ (Finset.mem_image_of_mem _ hρW))
    · rw [not_and_or, not_le, not_le] at hin
      rcases hin with h | h
      · rw [abs_of_pos (by linarith [hT.1])]; linarith [hT.1]
      · rw [abs_of_neg (by linarith [hT.2])]; linarith [hT.2]
  refine ⟨T, hT, fun ρ hρ h => ?_, fun σ hσ1 hσ2 => ?_⟩
  · have := hfarall ρ hρ; rw [h, sub_self, abs_zero] at this; linarith
  set s : ℂ := (σ : ℂ) + T * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = T := by simp [s]
  have hTabs : 3 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT3
  have hs : ‖s - cT T‖ ≤ 7 / 5 * (9 / 10) := by
    have : s - cT T = ((σ - 3 / 2 : ℝ) : ℂ) := by simp only [s, cT]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzs : riemannZeta s ≠ 0 := by
    intro h
    have hnt := zero_re_pos_isNonTrivial h (by rw [hsre]; linarith)
    have := hfarall s hnt; rw [hsim, sub_self, abs_zero] at this; linarith
  have hb := logDeriv_le_of_dist hTabs hs hzs hδ (fun ρ hρ hnear => by
    have hnt := zero_re_pos_isNonTrivial hρ (near_zero_re hnear)
    have h1 := hfarall ρ hnt
    have h2 := abs_im_le_norm (s - ρ)
    rw [sub_im, hsim] at h2
    linarith)
  refine hb.trans ?_
  set L : ℝ := Real.log T
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (by norm_num) hT3; linarith [one_lt_log_three]
  have hBT : Real.log (Bt T) ≤ C1 * L := by
    have := hlog T hTabs; rwa [abs_of_pos (by linarith)] at this
  have hBa : Real.log (Bt (a + 1 / 2)) ≤ 2 * C1 * L := by
    have h1 := hlog (a + 1 / 2) ht0
    rw [abs_of_pos (by linarith)] at h1
    have h2 : Real.log (a + 1 / 2) ≤ 2 * L := by
      have : a + 1 / 2 ≤ T ^ 2 := by nlinarith [hT.1]
      calc Real.log (a + 1 / 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    nlinarith
  have hinvδ : 1 / δ ≤ (16 / 3 + 8 * C1 / LRr) * L := by
    rw [hδdef, one_div_one_div]
    have : (Γ.card : ℝ) ≤ 2 * (2 * C1 * L / LRr) :=
      hcardΓ.trans (by gcongr)
    have h4 : 2 * (2 * C1 * L / LRr) = 4 * C1 / LRr * L := by ring
    rw [h4] at this
    have h6 : (16 / 3 + 8 * C1 / LRr) * L = 16 / 3 * L + 2 * (4 * C1 / LRr * L) := by ring
    rw [h6]
    linarith
  have hB0 : 0 ≤ Real.log (Bt T) := (Real.log_pos (one_lt_Bt T)).le
  calc Real.log (Bt T) / LRr / δ + AL * Real.log (Bt T)
      = Real.log (Bt T) / LRr * (1 / δ) + AL * Real.log (Bt T) := by ring
    _ ≤ C1 * L / LRr * ((16 / 3 + 8 * C1 / LRr) * L) + AL * (C1 * L) := by
        exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right hBT hL.le) hinvδ
          (one_div_nonneg.2 hδ.le) (div_nonneg (mul_nonneg hC1.le (by linarith)) hL.le))
          (mul_le_mul_of_nonneg_left hBT hA.le)
    _ ≤ C1 * L / LRr * ((16 / 3 + 8 * C1 / LRr) * L) + AL * (C1 * L ^ 2) := by
        have hLL : L ≤ L ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL hC1.le) hA.le
        linarith
    _ = (C1 / LRr * (16 / 3 + 8 * C1 / LRr) + AL * C1) * L ^ 2 := by ring

/-! ## `ζ'/ζ` on a whole horizontal line at a good height -/

/-- `A₀ = S₂ + ‖log 2π‖ + 2 + π`. -/
def A0 : ℝ := S2 + ‖Complex.log (2 * π)‖ + 2 + π

lemma A0_nonneg : 0 ≤ A0 := by unfold A0; have := S2_nonneg; positivity

theorem logDeriv_horiz {T Ch : ℝ} (hT : 3 ≤ T) (hgood : ∀ ρ : ℂ, IsNonTrivialZero ρ → ρ.im ≠ T)
    (hCh : 0 ≤ Ch)
    (hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤ Ch * Real.log T ^ 2)
    {σ : ℝ} (hσ : σ ≤ 2) :
    ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤
      (Ch * Real.log T ^ 2 + A0 + 9 * Real.sqrt (T + 3)) * (1 + |σ|) := by
  set M := Ch * Real.log T ^ 2 + A0 + 9 * Real.sqrt (T + 3)
  have hA0 := A0_nonneg
  have hS2 := S2_nonneg
  have hM : 0 ≤ M := by positivity
  have h1σ : 1 ≤ 1 + |σ| := by linarith [abs_nonneg σ]
  have hM1 : M ≤ M * (1 + |σ|) := le_mul_of_one_le_right hM h1σ
  set s : ℂ := (σ : ℂ) + T * I
  have hsim : s.im = T := by simp [s]
  have hsre : s.re = σ := by simp [s]
  have hsZ : ∀ n : ℤ, s ≠ n := by
    intro n h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hnorm1s : ‖1 - s‖ ≤ 1 + |σ| + T := by
    have : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I := by simp only [s]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < T)]
    have : |1 - σ| ≤ 1 + |σ| := by rw [abs_le]; constructor <;> cases abs_cases σ <;> linarith
    linarith
  have hcot : ‖Complex.cot (π * s / 2)‖ ≤ 2 := by
    apply norm_cot_le_two
    have : (π * s / 2 : ℂ).im = π * T / 2 := by simp [s]
    rw [this, abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hsqrt : Real.sqrt (1 + |σ| + T) ≤ Real.sqrt (T + 3) * (1 + |σ|) := by
    have h0 : (0 : ℝ) ≤ 1 + |σ| := by linarith
    calc Real.sqrt (1 + |σ| + T) ≤ Real.sqrt ((T + 3) * (1 + |σ|) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have hu : 1 ≤ 1 + |σ| := by linarith [abs_nonneg σ]
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T + 3)
              (by nlinarith : (0 : ℝ) ≤ (1 + |σ|) ^ 2 - (1 + |σ|)),
              mul_nonneg (by linarith : (0 : ℝ) ≤ T) (by linarith : (0 : ℝ) ≤ |σ|)])
      _ = Real.sqrt (T + 3) * (1 + |σ|) := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_sq h0]
  rcases le_or_gt (1 / 4) σ with h14 | h14
  · exact (hb σ h14 hσ).trans (by
      have : Ch * Real.log T ^ 2 ≤ M := by
        have := Real.sqrt_nonneg (T + 3); simp only [M]; linarith
      linarith)
  rcases le_or_gt σ (-1) with hm1 | hm1
  · refine (logDeriv_zeta_left (by rw [hsre]; exact hm1) hsZ hcot).trans ?_
    have h9 : 9 * Real.sqrt ‖1 - s‖ ≤ 9 * (Real.sqrt (T + 3) * (1 + |σ|)) := by
      gcongr; exact (Real.sqrt_le_sqrt hnorm1s).trans hsqrt
    have : A0 ≤ A0 * (1 + |σ|) := le_mul_of_one_le_right hA0 h1σ
    have hCh0 : 0 ≤ Ch * Real.log T ^ 2 * (1 + |σ|) := by positivity
    unfold A0 at this
    calc _ ≤ S2 + ‖Complex.log (2 * π)‖ + (2 + 9 * (Real.sqrt (T + 3) * (1 + |σ|))) + π := by
          linarith
      _ ≤ M * (1 + |σ|) := by simp only [M]; unfold A0; nlinarith
  · -- the strip part `−1 < σ < 1/4`: reflect to `1 − s`
    have hz : riemannZeta s ≠ 0 := by
      intro h
      by_cases h0 : 0 < s.re
      · exact hgood s (zero_re_pos_isNonTrivial h h0) hsim
      · obtain ⟨k, hk⟩ := zeta_zero_of_re_nonpos h (not_lt.1 h0)
        have := congrArg Complex.im hk; simp [s] at this; linarith
    rw [logDeriv_zeta_reflect hsZ hz]
    have e1 : 1 - s = conj (((1 - σ : ℝ) : ℂ) + T * I) := by
      apply Complex.ext <;> simp [s]
    have h1 : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ Ch * Real.log T ^ 2 := by
      rw [e1, norm_logDeriv_conj]; exact hb (1 - σ) (by linarith) (by linarith)
    have h2 : ‖digamma (1 - s)‖ ≤ 2 + 9 * Real.sqrt ‖1 - s‖ := by
      apply norm_digamma_le
      · simp [s]; linarith
      · have := abs_im_le_norm (1 - s); simp [s] at this
        rw [abs_of_pos (by linarith : (0 : ℝ) < T)] at this; linarith
    have h3 : ‖(π : ℂ) / 2 * Complex.cot (π * s / 2)‖ ≤ π := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_ofNat]
      nlinarith [Real.pi_pos]
    have h4 : Real.sqrt ‖1 - s‖ ≤ Real.sqrt (T + 3) :=
      Real.sqrt_le_sqrt (hnorm1s.trans (by
        have : |σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith))
    calc ‖-(deriv riemannZeta (1 - s) / riemannZeta (1 - s)) + Complex.log (2 * π) -
          digamma (1 - s) + π / 2 * Complex.cot (π * s / 2)‖
        ≤ ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ + ‖Complex.log (2 * π)‖ +
            ‖digamma (1 - s)‖ + ‖(π : ℂ) / 2 * Complex.cot (π * s / 2)‖ := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
          refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
          rw [norm_neg]
      _ ≤ M := by simp only [M]; unfold A0; nlinarith
      _ ≤ _ := hM1


/-! ## The full rectangle -/

lemma norm_F_eq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖F x s‖ = ‖deriv riemannZeta s / riemannZeta s‖ * (x ^ s.re / ‖s‖) := by
  rw [F, neg_div, neg_mul, norm_neg, norm_mul, norm_div ((x : ℂ) ^ _),
    norm_cpow_eq_rpow_re_of_pos hx]

lemma F_local_zero' {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ1 : ρ ≠ 1) (hρ0 : ρ ≠ 0)
    (hz : riemannZeta ρ = 0) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
      F x s = -(zeroMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) / (s - ρ) + h s := by
  obtain ⟨h, hd, hev⟩ := logDeriv_zeta_local_zero hρ1 hz
  set φ : ℂ → ℂ := fun s => (x : ℂ) ^ s / s with hφ
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hHo : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hφd : DifferentiableOn ℂ φ ({0}ᶜ : Set ℂ) := by
    intro s hs
    exact ((differentiableAt_id.const_cpow (Or.inl hxne)).div differentiableAt_id hs)
      |>.differentiableWithinAt
  have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 ρ := hHo.mem_nhds hρ0
  have hdsl := (differentiableOn_dslope hmem).2 hφd
  refine ⟨fun s => -(zeroMultiplicity ρ : ℂ) * dslope φ ρ s - h s * φ s, ?_, ?_⟩
  · exact ((differentiableAt_const _).mul (hdsl.differentiableAt hmem)).sub
      (hd.mul (hφd.differentiableAt hmem))
  · filter_upwards [hev, self_mem_nhdsWithin] with s hs hsρ
    have hsub : s - ρ ≠ 0 := sub_ne_zero.2 hsρ
    simp only [F]
    rw [neg_div, hs, dslope_of_ne _ hsρ, slope_def_field]
    simp only [hφ]
    field_simp
    ring

/-- Local principal part of `F` at `s = 0`: residue `−ζ'(0)/ζ(0) = −log 2π`. -/
lemma F_local_origin {x : ℝ} (hx : 0 < x) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      F x s = -Complex.log (2 * π) / (s - 0) + h s := by
  set G : ℂ → ℂ := fun s => (-(deriv riemannZeta s)) / riemannZeta s * (x : ℂ) ^ s with hG
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hz0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ G s := by
    filter_upwards [eventually_ne_nhds h01,
      (differentiableAt_riemannZeta h01).continuousAt.eventually_ne hz0] with s hs1 hsz
    exact ((differentiableAt_deriv_riemannZeta hs1).neg.div (differentiableAt_riemannZeta hs1)
      hsz).mul (differentiableAt_id.const_cpow (Or.inl hxne))
  have hmem : {s : ℂ | DifferentiableAt ℂ G s} ∈ 𝓝 (0 : ℂ) := hev
  have hGd : DifferentiableOn ℂ G {s : ℂ | DifferentiableAt ℂ G s} :=
    fun s hs => (hs : DifferentiableAt ℂ G s).differentiableWithinAt
  have hdsl := (differentiableOn_dslope hmem).2 hGd
  have hG0 : G 0 = -Complex.log (2 * π) := by
    simp only [hG, cpow_zero, mul_one, riemannZeta_zero, deriv_riemannZeta_zero]
    ring
  refine ⟨dslope G 0, hdsl.differentiableAt hmem, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  rw [dslope_of_ne _ hs0, slope_def_field, ← hG0]
  simp only [F, hG, sub_zero]
  field_simp
  ring

/-- The trivial zeros `−2, …, −2K`. -/
def triv (K : ℕ) : Finset ℂ := (Finset.range K).image (fun k : ℕ => -2 * ((k : ℂ) + 1))

lemma triv_inj : Function.Injective (fun k : ℕ => -2 * ((k : ℂ) + 1)) := by
  intro a b h
  simp only at h
  have : (a : ℂ) = b := by linear_combination -h / 2
  exact_mod_cast this

/-- **The full rectangle `[−(2K+1), 2] × [−T, T]`** at a height `T ≥ 3` carrying no zero. -/
theorem rect_full {x T : ℝ} (hx : 0 < x) (hT : 3 ≤ T)
    (hgood : ∀ ρ : ℂ, IsNonTrivialZero ρ → ρ.im ≠ T) (K : ℕ) :
    (∫ t in (-T)..T, F x ((2 : ℝ) + t * I)) =
      2 * π * (x - PartialExplicitSum x T - Complex.log (2 * π) +
        ∑ k ∈ Finset.range K, (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1))) +
      (∫ t in (-T)..T, F x (((-(2 * K + 1) : ℝ) : ℂ) + t * I)) +
      ((∫ σ in (-(2 * K + 1) : ℝ)..2, F x (σ + T * I)) -
        ∫ σ in (-(2 * K + 1) : ℝ)..2, F x (σ + (-T : ℝ) * I)) * (-I) := by
  classical
  set Z := (zerosUpTo_finite T).toFinset with hZ
  have hZmem : ∀ ρ ∈ Z, IsNonTrivialZero ρ ∧ |ρ.im| ≤ T := by
    intro ρ hρ; rw [hZ, Set.Finite.mem_toFinset] at hρ; exact hρ
  have htrivmem : ∀ p ∈ triv K, ∃ k < K, p = -2 * ((k : ℂ) + 1) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨k, Finset.mem_range.1 hk, rfl⟩
  have hdisj : Disjoint Z (triv K) := by
    rw [Finset.disjoint_left]
    intro p hpZ hpT
    obtain ⟨k, -, rfl⟩ := htrivmem p hpT
    have := (hZmem _ hpZ).1.2.1
    simp at this; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have h0 : (0 : ℂ) ∉ Z ∪ triv K := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (hZmem 0 h).1.2.1; simp at this
    · obtain ⟨k, -, hk⟩ := htrivmem 0 h
      have := congrArg Complex.re hk; simp at this
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have h1 : (1 : ℂ) ∉ insert 0 (Z ∪ triv K) := by
    rw [Finset.mem_insert, Finset.mem_union, not_or, not_or]
    refine ⟨one_ne_zero, fun h => ?_, fun h => ?_⟩
    · have := (hZmem 1 h).1.2.2; simp at this
    · obtain ⟨k, -, hk⟩ := htrivmem 1 h
      have := congrArg Complex.re hk; simp at this
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  set S : Finset ℂ := insert 1 (insert 0 (Z ∪ triv K))
  set z : ℂ := ⟨-(2 * K + 1), -T⟩
  set w : ℂ := ⟨2, T⟩
  have hzre : z.re = -(2 * K + 1) := rfl
  have hzim : z.im = -T := rfl
  have hwre : w.re = 2 := rfl
  have hwim : w.im = T := rfl
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hzw : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have hzw' : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  set c : ℂ → ℂ := fun p => if p = 1 then (x : ℂ) else if p = 0 then -Complex.log (2 * π) else
    -(zeroMultiplicity p : ℂ) * ((x : ℂ) ^ p / p) with hc
  have himZ : ∀ ρ ∈ Z, ρ.im ≠ T ∧ ρ.im ≠ -T := by
    intro ρ hρ
    refine ⟨hgood ρ (hZmem ρ hρ).1, fun h => hgood _ (isNonTrivialZero_conj (hZmem ρ hρ).1) ?_⟩
    simp [h]
  have hS : (S : Set ℂ) ⊆ Rectangle z w := by
    intro p hp
    rw [mem_Rect hzw hzw', hzre, hzim, hwre, hwim]
    simp only [S, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe] at hp
    rcases hp with rfl | rfl | hp | hp
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · obtain ⟨hnt, him⟩ := hZmem p hp
      have h2 := abs_le.1 him
      exact ⟨by linarith [hnt.2.1], by linarith [hnt.2.2], h2.1, h2.2⟩
    · obtain ⟨k, hk, rfl⟩ := htrivmem p hp
      have hkK : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
      simp; refine ⟨by linarith, by linarith, by linarith⟩
  have hSb : Disjoint (RectangleBorder z w) S := by
    rw [Set.disjoint_right]
    intro p hp
    simp only [S, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe] at hp
    rcases hp with rfl | rfl | hp | hp
    · apply not_mem_border <;> simp [hzre, hzim, hwre, hwim] <;> linarith
    · apply not_mem_border <;> simp [hzre, hzim, hwre, hwim] <;> linarith
    · obtain ⟨hnt, -⟩ := hZmem p hp
      obtain ⟨h3, h4⟩ := himZ p hp
      apply not_mem_border
      · rw [hzre]; linarith [hnt.2.1]
      · rw [hwre]; linarith [hnt.2.2]
      · rw [hzim]; exact h4
      · rw [hwim]; exact h3
    · obtain ⟨k, -, rfl⟩ := htrivmem p hp
      apply not_mem_border
      · rw [hzre]; simp
        intro h
        have h' : ((2 * k + 2 : ℕ) : ℝ) = ((2 * K + 1 : ℕ) : ℝ) := by push_cast; linarith
        have : (2 * k + 2 : ℕ) = 2 * K + 1 := by exact_mod_cast h'
        omega
      · rw [hwre]; simp; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      · rw [hzim]; simp; linarith
      · rw [hwim]; simp; linarith
  have hres : RectangleIntegral' (F x) z w = ∑ p ∈ S, c p := by
    apply rect_principal_parts hzw hzw' S hS hSb c
    · intro s hs hsS
      have hmem := (mem_Rect hzw hzw' s).1 hs
      rw [hzre, hzim, hwim] at hmem
      have hs1 : s ≠ 1 := fun h => hsS (h ▸ Finset.mem_insert_self _ _)
      have hs0 : s ≠ 0 := fun h => hsS (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      refine differentiableAt_F hx hs1 hs0 fun hzero => hsS ?_
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union.2 ?_))
      by_cases hre : 0 < s.re
      · left
        rw [hZ, Set.Finite.mem_toFinset]
        exact ⟨zero_re_pos_isNonTrivial hzero hre, abs_le.2 ⟨hmem.2.2.1, hmem.2.2.2⟩⟩
      · right
        obtain ⟨k, hk⟩ := zeta_zero_of_re_nonpos hzero (not_lt.1 hre)
        have hkre := congrArg Complex.re hk
        simp at hkre
        have hkK : k < K := by
          have h5 : -(2 * (K : ℝ) + 1) ≤ -2 * ((k : ℝ) + 1) := by linarith [hmem.1]
          have h6 : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by push_cast; linarith
          have : (2 * k + 2 : ℕ) ≤ 2 * K + 1 := by exact_mod_cast h6
          omega
        exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkK, hk.symm⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · obtain ⟨h, hd, hev⟩ := F_local_one hx
        exact ⟨h, hd, by simpa [hc] using hev⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · obtain ⟨h, hd, hev⟩ := F_local_origin hx
        exact ⟨h, hd, by simpa [hc] using hev⟩
      have hp1 : p ≠ 1 := fun h => h1 (h ▸ Finset.mem_insert_of_mem hp)
      have hp0 : p ≠ 0 := fun h => h0 (h ▸ hp)
      have hzp : riemannZeta p = 0 := by
        rcases Finset.mem_union.1 hp with hp | hp
        · exact (hZmem p hp).1.1
        · obtain ⟨k, -, rfl⟩ := htrivmem p hp
          simpa using riemannZeta_neg_two_mul_nat_add_one k
      obtain ⟨h, hd, hev⟩ := F_local_zero' hx hp1 hp0 hzp
      exact ⟨h, hd, by simpa [hc, hp1, hp0] using hev⟩
  have hsum : ∑ p ∈ S, c p = x - PartialExplicitSum x T - Complex.log (2 * π) +
      ∑ k ∈ Finset.range K, (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1)) := by
    rw [Finset.sum_insert h1, Finset.sum_insert h0, Finset.sum_union hdisj]
    have hc1 : c 1 = x := by simp [hc]
    have hc0 : c 0 = -Complex.log (2 * π) := by simp [hc]
    have hZs : ∑ p ∈ Z, c p = -PartialExplicitSum x T := by
      rw [PartialExplicitSum, finsum_mem_eq_finite_toFinset_sum _ (zerosUpTo_finite T), ← hZ,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ≠ 1 := fun h => h1 (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
      have hp0 : p ≠ 0 := fun h => h0 (h ▸ Finset.mem_union_left _ hp)
      simp only [hc, if_neg hp1, if_neg hp0]; ring
    have hTs : ∑ p ∈ triv K, c p =
        ∑ k ∈ Finset.range K, (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1)) := by
      rw [triv, Finset.sum_image (fun a _ b _ h => triv_inj h)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hp1 : -2 * ((k : ℂ) + 1) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      have hp0 : -2 * ((k : ℂ) + 1) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
      simp only [hc, if_neg hp1, if_neg hp0, zeroMultiplicity_trivial k]
      field_simp
      ring
    rw [hc1, hc0, hZs, hTs]; ring
  rw [hsum] at hres
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul] at hres
  rw [hzre, hzim, hwre, hwim] at hres
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff h2pi] at hres
  linear_combination (-I) * hres + ((∫ t in (-T)..T, F x ((2 : ℝ) + t * I)) -
    2 * π * (x - PartialExplicitSum x T - Complex.log (2 * π) +
      ∑ k ∈ Finset.range K, (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1))) -
    ∫ t in (-T)..T, F x (((-(2 * K + 1) : ℝ) : ℂ) + t * I)) * I_sq


/-! ## Horizontal and left-vertical bounds over the full rectangle -/

/-- `(1 + |σ|) x^σ ≤ (3x + 1 + 2/log x) (√x)^σ` for `σ ≤ 2`, `x > 1`. -/
lemma weight_le {x σ : ℝ} (hx : 1 < x) (hσ : σ ≤ 2) :
    (1 + |σ|) * x ^ σ ≤ (3 * x + 1 + 2 / Real.log x) * Real.sqrt x ^ σ := by
  set y := Real.sqrt x with hy
  have hy1 : 1 < y := by rw [hy, Real.lt_sqrt (by norm_num)]; linarith
  have hy0 : 0 < y := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hly : Real.log y = Real.log x / 2 := by rw [hy, Real.log_sqrt (by linarith)]
  have hly0 : 0 < Real.log y := Real.log_pos hy1
  have hxy : x ^ σ = y ^ σ * y ^ σ := by
    rw [← Real.mul_rpow hy0.le hy0.le, hy, Real.mul_self_sqrt (by linarith)]
  have hyσ : 0 < y ^ σ := Real.rpow_pos_of_pos hy0 σ
  rw [hxy, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hyσ.le
  have hK1 : 1 + 2 / Real.log x ≤ 3 * x + 1 + 2 / Real.log x := by linarith
  rcases le_or_gt 0 σ with h0 | h0
  · rw [abs_of_nonneg h0]
    have h1 : y ^ σ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hσ
    have h2 : y ^ (2 : ℝ) = x := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hy,
        Real.sq_sqrt (by linarith)]
    rw [h2] at h1
    have : 0 ≤ 2 / Real.log x := by positivity
    nlinarith
  · rw [abs_of_neg h0]
    set u := -σ
    have hu : 0 < u := by simp only [u]; linarith
    have hyu : y ^ σ = 1 / y ^ u := by
      rw [show σ = -u by simp only [u]; ring, Real.rpow_neg hy0.le, one_div]
    have hyu0 : 0 < y ^ u := Real.rpow_pos_of_pos hy0 u
    have hexp : 1 + u * Real.log y ≤ y ^ u := by
      rw [Real.rpow_def_of_pos hy0, mul_comm]
      linarith [Real.add_one_le_exp (Real.log y * u)]
    have hyu1 : 1 ≤ y ^ u := Real.one_le_rpow hy1.le hu.le
    rw [hyu, mul_one_div, div_le_iff₀ hyu0]
    have : 1 + u ≤ (1 + 2 / Real.log x) * y ^ u := by
      have e : 2 / Real.log x = 1 / Real.log y := by rw [hly]; field_simp
      rw [e, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      have : u ≤ y ^ u / Real.log y := by
        rw [le_div_iff₀ hly0]; nlinarith
      linarith
    nlinarith

lemma norm_logDeriv_pm {T T' M σ : ℝ} (hT' : |T'| = T)
    (hb : ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤ M) :
    ‖deriv riemannZeta (σ + T' * I) / riemannZeta (σ + T' * I)‖ ≤ M := by
  have hT0 : 0 ≤ T := hT' ▸ abs_nonneg T'
  rcases abs_eq hT0 |>.1 hT' with h | h
  · rw [h]; exact hb
  · rw [h, conj_vline, norm_logDeriv_conj]; exact hb

/-- Horizontal sides of the full rectangle. -/
theorem hint_full {x T M U : ℝ} (hx : 1 < x) (hT : 0 < T) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hb : ∀ σ : ℝ, σ ≤ 2 →
      ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤ M * (1 + |σ|))
    {T' : ℝ} (hT' : |T'| = T) :
    ‖∫ σ in (-U)..2, F x (σ + T' * I)‖ ≤
      M * (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T := by
  have hx0 : 0 < x := by linarith
  set y := Real.sqrt x with hy
  have hy1 : 1 < y := by rw [hy, Real.lt_sqrt (by norm_num)]; linarith
  have hy0 : 0 < y := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hly : Real.log y = Real.log x / 2 := by rw [hy, Real.log_sqrt (by linarith)]
  set Kx := 3 * x + 1 + 2 / Real.log x
  have hKx : 0 ≤ Kx := by positivity
  have hpt : ∀ σ ∈ Ι (-U) 2, ‖F x (σ + T' * I)‖ ≤ M * Kx / T * y ^ σ := by
    intro σ hσ
    rw [uIoc_of_le (by linarith)] at hσ
    rw [norm_F_eq hx0]
    have hre : ((σ : ℂ) + T' * I).re = σ := by simp
    have hnorm : T ≤ ‖(σ : ℂ) + T' * I‖ := by
      have := abs_im_le_norm ((σ : ℂ) + T' * I); simp at this; rw [hT'] at this; exact this
    rw [hre]
    have hz := norm_logDeriv_pm hT' (hb σ hσ.2)
    have hw := weight_le hx hσ.2
    have hxσ : 0 ≤ x ^ σ := Real.rpow_nonneg hx0.le σ
    calc ‖deriv riemannZeta (σ + T' * I) / riemannZeta (σ + T' * I)‖ * (x ^ σ / ‖(σ : ℂ) + T' * I‖)
        ≤ M * (1 + |σ|) * (x ^ σ / T) := by gcongr
      _ = M / T * ((1 + |σ|) * x ^ σ) := by ring
      _ ≤ M / T * (Kx * y ^ σ) := by gcongr
      _ = M * Kx / T * y ^ σ := by ring
  have hcont : Continuous fun σ : ℝ => M * Kx / T * y ^ σ :=
    continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hy0.ne')
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -U ≤ 2)
    (Eventually.of_forall fun σ hσ => hpt σ (by rw [uIoc_of_le (by linarith)]; exact hσ))
    (hcont.intervalIntegrable _ _)
  refine hint.trans ?_
  have hly0 : 0 < Real.log y := Real.log_pos hy1
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => M * Kx / T * (y ^ σ / Real.log y))
      (M * Kx / T * y ^ σ) σ := by
    intro σ
    have := ((Real.hasStrictDerivAt_const_rpow hy0 σ).hasDerivAt.div_const (Real.log y)).const_mul
      (M * Kx / T)
    convert this using 1
    all_goals first | rfl | field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
    (hcont.intervalIntegrable _ _)]
  have hy2 : y ^ (2 : ℝ) = x := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hy, Real.sq_sqrt hx0.le]
  rw [hy2, hly]
  have hyU : 0 ≤ y ^ (-U) := Real.rpow_nonneg hy0.le _
  have hc : 0 ≤ M * Kx / T := by positivity
  have e : M * Kx / T * (x / (Real.log x / 2)) = M * Kx * (2 * x / Real.log x) / T := by
    field_simp
  rw [← e]
  have : M * Kx / T * (y ^ (-U) / (Real.log x / 2)) ≥ 0 := by positivity
  linarith

/-- The left vertical side `Re s = −(2K+1)` of the full rectangle. -/
theorem vleft {x T : ℝ} (hx : 1 < x) (hT : 0 < T) (K : ℕ) :
    ‖∫ t in (-T)..T, F x (((-(2 * K + 1) : ℝ) : ℂ) + t * I)‖ ≤
      (A0 + 9 * (2 * K + 2 + T)) * x ^ (-(2 * (K : ℝ) + 1)) * (2 * T) := by
  have hx0 : 0 < x := by linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]; simp
  have hbound : ∀ t : ℝ, t ≠ 0 → |t| ≤ T →
      ‖F x (((-(2 * K + 1) : ℝ) : ℂ) + t * I)‖ ≤ (A0 + 9 * (2 * K + 2 + T)) * x ^ (-(2 * (K : ℝ) + 1)) := by
    intro t ht htT
    set s : ℂ := ((-(2 * K + 1) : ℝ) : ℂ) + t * I
    have hsre : s.re = -(2 * K + 1) := by simp [s]
    have hsim : s.im = t := by simp [s]
    have hsZ : ∀ n : ℤ, s ≠ n := by
      intro n h; have := congrArg Complex.im h; simp [s] at this; exact ht this
    have hcot : ‖Complex.cot (π * s / 2)‖ ≤ 2 := by
      refine (norm_cot_le_one_of_re K ?_).trans (by norm_num)
      simp [s]; ring
    have hl := logDeriv_zeta_left (by rw [hsre]; linarith) hsZ hcot
    have h1s : ‖1 - s‖ ≤ 2 * K + 2 + T := by
      have : 1 - s = ((2 * K + 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
        simp only [s]; push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    have h1s1 : 1 ≤ ‖1 - s‖ := by
      have h := re_le_norm (1 - s)
      have hre : (1 - s).re = 2 * K + 2 := by simp [s]; ring
      rw [hre] at h; linarith
    have hsq : Real.sqrt ‖1 - s‖ ≤ 2 * K + 2 + T := by
      refine (Real.sqrt_le_sqrt h1s).trans ?_
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hL : ‖deriv riemannZeta s / riemannZeta s‖ ≤ A0 + 9 * (2 * K + 2 + T) := by
      refine hl.trans ?_; unfold A0; linarith
    rw [norm_F_eq hx0, hsre]
    have hsn : 1 ≤ ‖s‖ := by
      have := abs_re_le_norm s; rw [hsre, abs_of_neg (by linarith)] at this; linarith
    have hxp : 0 ≤ x ^ (-(2 * (K : ℝ) + 1)) := Real.rpow_nonneg hx0.le _
    have hA : 0 ≤ A0 + 9 * (2 * K + 2 + T) := by have := A0_nonneg; positivity
    calc ‖deriv riemannZeta s / riemannZeta s‖ * (x ^ (-(2 * (K : ℝ) + 1)) / ‖s‖)
        ≤ (A0 + 9 * (2 * K + 2 + T)) * (x ^ (-(2 * (K : ℝ) + 1)) / 1) := by
          gcongr
      _ = _ := by rw [div_one]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T ≤ T)
    (g := fun _ => (A0 + 9 * (2 * K + 2 + T)) * x ^ (-(2 * (K : ℝ) + 1)))
    (by filter_upwards [hae] with t ht htI
        exact hbound t ht (abs_le.2 ⟨htI.1.le, htI.2⟩))
    intervalIntegrable_const
  refine hint.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ## Transfer between heights -/

/-- `‖PES(T') − PES(T)‖ ≤ 4x log B(T+1/2)/(log(R/r) T)` for `3 ≤ T ≤ T' ≤ T + 1`. -/
theorem PES_diff {x T T' : ℝ} (hx : 1 < x) (hT : 3 ≤ T) (hTT : T ≤ T') (hT' : T' ≤ T + 1) :
    ‖PartialExplicitSum x T' - PartialExplicitSum x T‖ ≤
      x * (4 * (Real.log (Bt (T + 1 / 2)) / LRr)) / T := by
  classical
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set Z1 := (zerosUpTo_finite T').toFinset
  set Z0 := (zerosUpTo_finite T).toFinset
  have hsub : Z0 ⊆ Z1 := by
    intro ρ hρ
    simp only [Z0, Z1, Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans hTT⟩
  have e : PartialExplicitSum x T' - PartialExplicitSum x T =
      ∑ ρ ∈ Z1 \ Z0, (zeroMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [PartialExplicitSum, PartialExplicitSum,
      finsum_mem_eq_finite_toFinset_sum _ (zerosUpTo_finite T'),
      finsum_mem_eq_finite_toFinset_sum _ (zerosUpTo_finite T), ← Finset.sum_sdiff hsub]
    ring
  rw [e]
  have hmem : ∀ ρ ∈ Z1 \ Z0, IsNonTrivialZero ρ ∧ T < |ρ.im| ∧ |ρ.im| ≤ T + 1 := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    simp only [Z0, Z1, Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨hnt, h1⟩, h2⟩ := hρ
    refine ⟨hnt, ?_, h1.trans hT'⟩
    by_contra h; exact h2 ⟨hnt, not_lt.1 h⟩
  have hterm : ∀ ρ ∈ Z1 \ Z0, ‖(zeroMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      (zeroMultiplicity ρ : ℝ) * (x / T) := by
    intro ρ hρ
    obtain ⟨hnt, h1, -⟩ := hmem ρ hρ
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_cpow_eq_rpow_re_of_pos hx0]
    have hxr : x ^ ρ.re ≤ x := by
      calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hnt.2.2.le
        _ = x := Real.rpow_one x
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hx0.le hxr hT0 (h1.le.trans (abs_im_le_norm ρ)))
      (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  have hcount : ((∑ ρ ∈ Z1 \ Z0, zeroMultiplicity ρ : ℕ) : ℝ) ≤
      4 * (Real.log (Bt (T + 1 / 2)) / LRr) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Z1 \ Z0) (fun ρ => 0 < ρ.im), Nat.cast_add]
    have ht1 : 3 ≤ |T + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
    have ht2 : 3 ≤ |-(T + 1 / 2)| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have hA := window_mult ht1 ((Z1 \ Z0).filter fun ρ => 0 < ρ.im) (fun ρ hρ => by
      rw [Finset.mem_filter] at hρ
      obtain ⟨hnt, h1, h2⟩ := hmem ρ hρ.1
      rw [abs_of_pos hρ.2] at h1 h2
      exact ⟨hnt, by rw [abs_le]; constructor <;> linarith⟩)
    have hB := window_mult ht2 ((Z1 \ Z0).filter fun ρ => ¬ 0 < ρ.im) (fun ρ hρ => by
      rw [Finset.mem_filter] at hρ
      obtain ⟨hnt, h1, h2⟩ := hmem ρ hρ.1
      rw [abs_of_nonpos (not_lt.1 hρ.2)] at h1 h2
      exact ⟨hnt, by rw [abs_le]; constructor <;> linarith⟩)
    rw [abs_neg] at ht2
    have hBt : Bt (-(T + 1 / 2)) = Bt (T + 1 / 2) := by unfold Bt; rw [abs_neg]
    rw [hBt] at hB
    linarith
  have hxT : 0 ≤ x / T := by positivity
  have hcount' : (∑ ρ ∈ Z1 \ Z0, (zeroMultiplicity ρ : ℝ)) ≤
      4 * (Real.log (Bt (T + 1 / 2)) / LRr) := by push_cast at hcount; exact hcount
  calc (∑ ρ ∈ Z1 \ Z0, (zeroMultiplicity ρ : ℝ)) * (x / T) ≤
        4 * (Real.log (Bt (T + 1 / 2)) / LRr) * (x / T) :=
        mul_le_mul_of_nonneg_right hcount' hxT
    _ = _ := by ring


/-! ## Assembly -/

/-- The trivial-zero series `∑_{k ≥ 1} x^{−2k}/(2k) = −½ log(1 − x⁻²)`. -/
lemma tendsto_triv_sum {x : ℝ} (hx : 1 < x) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K,
      (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1)))
      atTop (𝓝 (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ)) := by
  have hx0 : 0 < x := by linarith
  set y : ℝ := x ^ (-2 : ℤ) with hy
  have hy0 : 0 < y := zpow_pos hx0 _
  have hy1 : y < 1 := zpow_lt_one_of_neg₀ hx (by norm_num)
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  have hs2 := (hs.div_const 2)
  have hs3 := Complex.ofRealCLM.hasSum hs2
  have hterm : ∀ k : ℕ, (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1)) =
      Complex.ofRealCLM (y ^ (k + 1) / (k + 1) / 2) := by
    intro k
    have e1 : (-2 * ((k : ℂ) + 1)) = (((-2 * ((k : ℤ) + 1)) : ℤ) : ℂ) := by push_cast; ring
    have e2 : x ^ ((-2 * ((k : ℤ) + 1)) : ℤ) = y ^ (k + 1) := by
      rw [hy, ← zpow_natCast, ← zpow_mul]; congr 1
    rw [e1, Complex.cpow_intCast, ← Complex.ofReal_zpow, e2]
    simp only [Complex.ofRealCLM_apply]
    push_cast
    field_simp
  simp_rw [hterm]
  convert hs3.tendsto_sum_nat using 2
  simp only [Complex.ofRealCLM_apply]
  push_cast
  ring

lemma vbound_tendsto {x T : ℝ} (hx : 1 < x) :
    Tendsto (fun K : ℕ => (A0 + 9 * (2 * K + 2 + T)) * x ^ (-(2 * (K : ℝ) + 1)) * (2 * T))
      atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  set r : ℝ := x⁻¹ ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    simp only [r]
    have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have : 0 < x⁻¹ := by positivity
    nlinarith
  have e : ∀ K : ℕ, (A0 + 9 * (2 * K + 2 + T)) * x ^ (-(2 * (K : ℝ) + 1)) * (2 * T) =
      ((A0 + 18 + 9 * T) * x⁻¹ * (2 * T)) * r ^ K + (18 * x⁻¹ * (2 * T)) * (K * r ^ K) := by
    intro K
    have hp : x ^ (-(2 * (K : ℝ) + 1)) = x⁻¹ * r ^ K := by
      rw [Real.rpow_neg hx0.le, show (2 * (K : ℝ) + 1) = ((2 * K + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      simp only [r]
      rw [← pow_mul, ← inv_pow, pow_succ']
    rw [hp]; ring
  simp_rw [e]
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    ((A0 + 18 + 9 * T) * x⁻¹ * (2 * T))
  have h2 := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul (18 * x⁻¹ * (2 * T))
  simpa using h1.add h2

/-- At good heights: `‖PerronTruncated − (x − ∑ x^ρ/ρ − log 2π − ½ log(1 − x⁻²))‖ ≤ H(T)`. -/
theorem good_identity {x : ℝ} (hx : 1 < x) :
    ∃ Ch ≥ 0, ∀ a : ℝ, 3 ≤ a → ∃ T ∈ Icc a (a + 1),
      ‖PerronTruncated x 2 T - (x - PartialExplicitSum x T - Complex.log (2 * π) +
        (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ))‖ ≤
        2 * ((Ch * Real.log T ^ 2 + A0 + 9 * Real.sqrt (T + 3)) *
          (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T) := by
  obtain ⟨Ch, hCh, hgh⟩ := good_height
  refine ⟨Ch, hCh.le, fun a ha => ?_⟩
  obtain ⟨T, hT, hgood, hb⟩ := hgh a ha
  refine ⟨T, hT, ?_⟩
  have hT3 : 3 ≤ T := le_trans ha hT.1
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  set M := Ch * Real.log T ^ 2 + A0 + 9 * Real.sqrt (T + 3)
  have hM : 0 ≤ M := by have := A0_nonneg; positivity
  have hbh : ∀ σ : ℝ, σ ≤ 2 →
      ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤ M * (1 + |σ|) :=
    fun σ hσ => logDeriv_horiz hT3 hgood hCh.le hb hσ
  set Hb := M * (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T
  set Ltr : ℂ := (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ)
  set SK : ℕ → ℂ := fun K => ∑ k ∈ Finset.range K,
    (x : ℂ) ^ (-2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1))
  set D : ℂ := PerronTruncated x 2 T - (x - PartialExplicitSum x T - Complex.log (2 * π) + Ltr)
  set g : ℕ → ℂ := fun K =>
    PerronTruncated x 2 T - (x - PartialExplicitSum x T - Complex.log (2 * π) + SK K)
  have hg : Tendsto g atTop (𝓝 D) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.add (tendsto_triv_sum hx))
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h2pi : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hgb : ∀ K : ℕ, ‖g K‖ ≤
      (A0 + 9 * (2 * K + 2 + T)) * x ^ (-(2 * (K : ℝ) + 1)) * (2 * T) + 2 * Hb := by
    intro K
    have hrect := rect_full hx0 hT3 hgood K
    set V2 := ∫ t in (-T)..T, F x ((2 : ℝ) + t * I)
    set VL := ∫ t in (-T)..T, F x (((-(2 * K + 1) : ℝ) : ℂ) + t * I)
    set Ht := ∫ σ in (-(2 * K + 1) : ℝ)..2, F x (σ + T * I)
    set Hbo := ∫ σ in (-(2 * K + 1) : ℝ)..2, F x (σ + (-T : ℝ) * I)
    have hPerron : PerronTruncated x 2 T = ((2 * π : ℝ) : ℂ)⁻¹ * V2 := rfl
    have hgK : g K = ((2 * π : ℝ) : ℂ)⁻¹ * (VL + (Ht - Hbo) * (-I)) := by
      simp only [g, SK]
      rw [hPerron, hrect]; field_simp; push_cast; ring
    have hU : (0 : ℝ) ≤ 2 * K + 1 := by positivity
    have hHt : ‖Ht‖ ≤ Hb := hint_full hx hT0 hU hM hbh (abs_of_pos hT0)
    have hHb : ‖Hbo‖ ≤ Hb := hint_full hx hT0 hU hM hbh (by rw [abs_neg, abs_of_pos hT0])
    have hVL := vleft hx hT0 K
    rw [hgK, norm_mul, norm_two_pi_inv]
    have : ‖VL + (Ht - Hbo) * (-I)‖ ≤ ‖VL‖ + ‖Ht‖ + ‖Hbo‖ := by
      calc ‖VL + (Ht - Hbo) * (-I)‖ ≤ ‖VL‖ + ‖Ht - Hbo‖ * ‖-I‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖VL‖ + (‖Ht‖ + ‖Hbo‖) * 1 := by
            rw [norm_neg, norm_I]; gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    calc (2 * π)⁻¹ * ‖VL + (Ht - Hbo) * (-I)‖ ≤ 1 * (‖VL‖ + ‖Ht‖ + ‖Hbo‖) := by gcongr
      _ ≤ _ := by linarith
  have hlim := (vbound_tendsto (T := T) hx).add_const (2 * Hb)
  rw [zero_add] at hlim
  exact le_of_tendsto_of_tendsto' hg.norm hlim hgb

lemma tendsto_H {x Ch : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ => 2 * ((Ch * Real.log T ^ 2 + A0 + 9 * Real.sqrt (T + 3)) *
      (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T)) atTop (𝓝 0) := by
  set c := 2 * ((3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x))
  have e : ∀ T : ℝ, 2 * ((Ch * Real.log T ^ 2 + A0 + 9 * Real.sqrt (T + 3)) *
      (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T) =
      c * (Ch * (Real.log T ^ 2 / T) + A0 / T + 9 * (Real.sqrt (T + 3) / T)) := by
    intro T; simp only [c]; ring
  simp_rw [e]
  have h1 : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simpa using this
  have h2 : Tendsto (fun T : ℝ => A0 / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun T : ℝ => Real.sqrt (T + 3) / T) atTop (𝓝 0) := by
    have hs : Tendsto (fun T : ℝ => 2 / Real.sqrt T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' (eventually_atTop.2 ⟨1, fun T hT => by positivity⟩)
      (eventually_atTop.2 ⟨3, fun T hT => ?_⟩) hs
    have hT0 : 0 < T := by linarith
    have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
    rw [div_le_div_iff₀ hT0 hsT]
    have h4 : Real.sqrt (T + 3) ≤ 2 * Real.sqrt T := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hT0.le]; linarith
    calc Real.sqrt (T + 3) * Real.sqrt T ≤ 2 * Real.sqrt T * Real.sqrt T := by gcongr
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt hT0.le]
  have := ((h1.const_mul Ch).add h2).add (h3.const_mul 9)
  simpa using this.const_mul c

lemma tendsto_TrB {x : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ => x * (4 * (Real.log (Bt (T + 1 / 2)) / LRr)) / T) atTop (𝓝 0) := by
  obtain ⟨C1, hC1, hlog⟩ := log_Bt_le
  have hL := LRr_pos
  have h1 : Tendsto (fun T : ℝ => x * 8 * C1 / LRr * (Real.log T / T)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this.const_mul (x * 8 * C1 / LRr)
  refine squeeze_zero' (eventually_atTop.2 ⟨3, fun T hT => ?_⟩)
    (eventually_atTop.2 ⟨3, fun T hT => ?_⟩) h1
  · have := (Real.log_pos (one_lt_Bt (T + 1 / 2))).le
    have : 0 < T := by linarith
    have : 0 < x := by linarith
    positivity
  · have hT0 : 0 < T := by linarith
    have ht : 3 ≤ |T + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
    have hb := hlog _ ht
    rw [abs_of_pos (by linarith)] at hb
    have h2 : Real.log (T + 1 / 2) ≤ 2 * Real.log T := by
      have : T + 1 / 2 ≤ T ^ 2 := by nlinarith
      calc Real.log (T + 1 / 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
        _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
    have hx0 : 0 < x := by linarith
    rw [div_le_iff₀ hT0]
    have e : x * 8 * C1 / LRr * (Real.log T / T) * T = x * 4 * (2 * C1 * Real.log T) / LRr := by
      field_simp; ring
    rw [e]
    have : Real.log (Bt (T + 1 / 2)) ≤ 2 * C1 * Real.log T := by nlinarith
    have h3 : x * (4 * (Real.log (Bt (T + 1 / 2)) / LRr)) =
        x * 4 * Real.log (Bt (T + 1 / 2)) / LRr := by ring
    rw [h3]
    gcongr

end EF

/-- **Von Mangoldt's explicit formula** (the target `ExplicitFormula_statement`): for `x > 1`,
`∑_{|Im ρ| ≤ T} m(ρ) x^ρ/ρ → x − ψ₀(x) − log 2π − ½ log(1 − x⁻²)` as `T → ∞`. -/
theorem explicitFormula_holds : ExplicitFormula_statement := by
  intro x hx
  open EF in
  obtain ⟨Ch, hCh, hgid⟩ := good_identity hx
  have hP := perron_holds x hx 2 one_lt_two
  have hH := tendsto_H (Ch := Ch) hx
  have hTr := tendsto_TrB hx
  set L : ℂ := (explicitRHS x : ℂ)
  have hL : L = (x : ℂ) - (ChebyshevPsi0 x : ℂ) - Complex.log (2 * π) +
      (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ) := by
    simp only [L, explicitRHS]
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub,
      Complex.ofReal_log (by positivity)]
    push_cast; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hP
  obtain ⟨N1, hN1⟩ := hP (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hH) (ε / 3) (by positivity)
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.1 hTr) (ε / 3) (by positivity)
  refine ⟨max 3 (max N1 (max N2 N3)), fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hTN1 : N1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTN2 : N2 ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hT
  have hTN3 : N3 ≤ T := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hT
  obtain ⟨T', hT', hbound⟩ := hgid T hT3
  have hP' := hN1 T' (le_trans hTN1 hT'.1)
  have hH' := hN2 T' (le_trans hTN2 hT'.1)
  have hTr' := hN3 T hTN3
  rw [Real.dist_eq, sub_zero] at hH' hTr'
  rw [dist_eq_norm] at hP' ⊢
  have hdiff := EF.PES_diff hx hT3 hT'.1 hT'.2
  have habs1 : |2 * ((Ch * Real.log T' ^ 2 + EF.A0 + 9 * Real.sqrt (T' + 3)) *
      (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T')| < ε / 3 := hH'
  have habs2 := hTr'
  have e : PartialExplicitSum x T - L =
      -(PartialExplicitSum x T' - PartialExplicitSum x T) +
      ((ChebyshevPsi0 x : ℂ) - PerronTruncated x 2 T') +
      (PerronTruncated x 2 T' - (x - PartialExplicitSum x T' - Complex.log (2 * π) +
        (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ))) := by
    rw [hL]; ring
  rw [e]
  calc ‖-(PartialExplicitSum x T' - PartialExplicitSum x T) +
        ((ChebyshevPsi0 x : ℂ) - PerronTruncated x 2 T') +
        (PerronTruncated x 2 T' - (x - PartialExplicitSum x T' - Complex.log (2 * π) +
          (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ)))‖
      ≤ ‖PartialExplicitSum x T' - PartialExplicitSum x T‖ +
        ‖PerronTruncated x 2 T' - (ChebyshevPsi0 x : ℂ)‖ +
        ‖PerronTruncated x 2 T' - (x - PartialExplicitSum x T' - Complex.log (2 * π) +
          (((-(1 / 2) * Real.log (1 - x ^ (-2 : ℤ))) : ℝ) : ℂ))‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
        rw [norm_neg, norm_sub_rev (ChebyshevPsi0 x : ℂ)]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 := le_abs_self (x * (4 * (Real.log (EF.Bt (T + 1 / 2)) / EF.LRr)) / T)
        have h2 := le_abs_self (2 * ((Ch * Real.log T' ^ 2 + EF.A0 + 9 * Real.sqrt (T' + 3)) *
          (3 * x + 1 + 2 / Real.log x) * (2 * x / Real.log x) / T'))
        linarith
    _ = ε := by ring


end Kerr.ZetaClassical
