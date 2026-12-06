import Kerr.Zeta.ClassicalResults
import Mathlib

/-!
# Tao's optimization constant `C₈`: the classical zero-free region

Source of the definition (data, quoted): Terence Tao et al., *Optimization constants in
mathematics*, page `constants/8a.md` (https://teorth.github.io/optimizationproblems/constants/8a.html,
repository `teorth/optimizationproblems` at commit `87b4ebb`):

> `C₈ = R` is the least constant such that there are no zeroes `σ + it` of the Riemann zeta
> function with `|t| ≥ 2` and `σ > 1 − 1/(R log |t|)`.

`ZeroFreeC8 R` below is that condition for a given `R`; `C₈` is the least `R > 0` with
`ZeroFreeC8 R` (for `R ≤ 0` the threshold is `≥ 1` and the condition holds vacuously, so the
table's "least" is over `R > 0`). The table records the upper bound `4.896` [BTY2026] and the
lower bound `2 / log γ₁ ≈ 0.755106`, `γ₁ = 14.1347…` the ordinate of the lowest zero.

## Inputs

* `QuasiRH` — `ζ s ≠ 0` for `Re s > 7/8`. This is OpenAI's quasi-Riemann hypothesis
  (*The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane `Re(s) > 7/8`*, preprint dated
  30 September 2026, github.com/openai/math, Lean declaration
  `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`; not peer reviewed). It is stated here as a
  hypothesis, with the same statement as `QuasiRHWiring.QuasiRH` in hp-proof; it is **not**
  imported or assumed as an axiom.
* `RHVerifiedTo H` — every nontrivial zero `β + iγ` with `0 < γ ≤ H` has `β = 1/2`.
  Platt–Trudgian (*The Riemann hypothesis is true up to `3·10¹²`*, Bull. London Math. Soc. 53
  (2021) 792–797) give `H = 3·10¹²`. Stated as a hypothesis, not proved in Lean.
* Proved here / in kerr-lean, no hypotheses: `ζ` has no zeros with `0 < Re s < 1`, `|Im s| < 14`
  (`Kerr.ZetaClassical.zeta_ne_zero_strip_lt_fourteen`), none with `Re s ≥ 1` (Mathlib), and none
  with `Re s ≤ 0`, `Im s ≠ 0` (`zeta_ne_zero_of_re_nonpos_of_im_ne_zero`, from the functional
  equation).

## Results

* `zeroFreeC8_of_quasiRHAt` — a zero-free half-plane `Re s > θ` (`θ < 1`) gives
  `ZeroFreeC8 (1 / ((1 − θ) log 14))`.
* `c8_le_of_quasiRH` — `QuasiRH → ZeroFreeC8 (8 / log 14)`, i.e. `C₈ ≤ 8 / log 14 ≈ 3.0314`.
* `c8_le_of_quasiRHAt_eleven_twelfths` — `Re s > 11/12` zero-free gives `C₈ ≤ 12 / log 14`.
* `c8_lower_bound` — unconditional given a zero at `1/2 + iγ₁`: every admissible `R > 0` has
  `R ≥ 2 / log γ₁`.
* `c8_le_two_div_log_fourteen_of_verified` — `QuasiRH → RHVerifiedTo (3·10¹²) →
  ZeroFreeC8 (2 / log 14)` (`≈ 0.75784`), no hypothesis on `γ₁`.
* `c8_eq_lower_of_verified` — with `QuasiRH`, `RHVerifiedTo (3·10¹²)` and the facts that `γ₁` is
  the lowest ordinate, `ζ(1/2 + iγ₁) = 0`, and `γ₁ < 15`:
  `IsLeast {R | 0 < R ∧ ZeroFreeC8 R} (2 / log γ₁)`, i.e. `C₈ = 2 / log γ₁`.
* `c8_le_two_div_log_fourteen_of_verified_of_eleven_twelfths`,
  `c8_eq_lower_of_verified_of_eleven_twelfths` — the same two conclusions from the weaker
  `Re s > 11/12` half-plane (OpenAI, *The Quasi-Riemann Hypothesis*, 5 October 2026).
-/

open Complex
open scoped Real

namespace Kerr.TaoC8

/-- The table's condition for `C₈ = R`: no zero `σ + it` of `ζ` with `|t| ≥ 2` and
`σ > 1 − 1/(R log |t|)`. -/
def ZeroFreeC8 (R : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → 1 - 1 / (R * Real.log |s.im|) < s.re → riemannZeta s ≠ 0

/-- A zero-free half-plane `Re s > θ`. -/
def QuasiRHAt (θ : ℝ) : Prop := ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

/-- OpenAI's quasi-Riemann hypothesis for `ζ` (preprint 30 September 2026, Lean declaration
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`). Same statement as hp-proof's
`QuasiRHWiring.QuasiRH`. A hypothesis here, not an axiom. -/
def QuasiRH : Prop := ∀ s : ℂ, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0

theorem quasiRH_iff : QuasiRH ↔ QuasiRHAt (7 / 8) := Iff.rfl

/-- RH verified to height `H`: every nontrivial zero `s` with `0 < Im s ≤ H` has `Re s = 1/2`.
Platt–Trudgian (2021): true for `H = 3·10¹²`. -/
def RHVerifiedTo (H : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → 0 < s.im → s.im ≤ H → s.re = 1 / 2

/-- No zeros of `ζ` in `Re s ≤ 0` off the real axis (functional equation). -/
theorem zeta_ne_zero_of_re_nonpos_of_im_ne_zero {s : ℂ} (hs : s.re ≤ 0) (him : s.im ≠ 0) :
    riemannZeta s ≠ 0 := by
  set w : ℂ := 1 - s with hw
  have hsw : s = 1 - w := by rw [hw]; ring
  have hwre : 1 ≤ w.re := by rw [hw]; simp; linarith
  have hwim : w.im ≠ 0 := by rw [hw]; simpa using him
  have hn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have : w.re = -(n : ℝ) := by rw [h]; simp
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw1 : w ≠ 1 := by
    intro h; apply hwim; rw [h]; simp
  rw [hsw, riemannZeta_one_sub hn hw1]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) ?_
  · exact cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))
  · exact Gamma_ne_zero_of_re_pos (by linarith)
  · intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have him' := congrArg Complex.im hk
    have h1 : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp [mul_comm]
    have h2 : ((2 * (k : ℂ) + 1) * π / 2).im = 0 := by simp
    rw [h1, h2] at him'
    have : π * w.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Real.pi_ne_zero h
    · exact hwim h
  · exact riemannZeta_ne_zero_of_one_le_re hwre

/-- A zero of `ζ` off the real axis lies in the critical strip at height `|Im s| ≥ 14`. -/
theorem zero_mem_strip {s : ℂ} (hz : riemannZeta s = 0) (him : s.im ≠ 0) :
    0 < s.re ∧ s.re < 1 ∧ 14 ≤ |s.im| := by
  have h0 : 0 < s.re := by
    by_contra h
    exact zeta_ne_zero_of_re_nonpos_of_im_ne_zero (not_lt.mp h) him hz
  have h1 : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  refine ⟨h0, h1, ?_⟩
  by_contra h
  exact Kerr.ZetaClassical.zeta_ne_zero_strip_lt_fourteen h0 h1 (not_le.mp h) hz

/-- Every nontrivial zero has `|Im s| ≥ 14` (kernel-checked certificate in kerr-lean). -/
theorem fourteen_le_of_strip_zero {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re)
    (h1 : s.re < 1) : (14 : ℝ) ≤ |s.im| := by
  by_contra h
  exact Kerr.ZetaClassical.zeta_ne_zero_strip_lt_fourteen h0 h1 (not_le.mp h) hz

/-- Admissibility is monotone in `R > 0`. -/
theorem ZeroFreeC8.mono {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') (h : ZeroFreeC8 R) :
    ZeroFreeC8 R' := by
  intro s ht hσ
  apply h s ht
  have hL : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have : 1 / (R' * Real.log |s.im|) ≤ 1 / (R * Real.log |s.im|) :=
    one_div_le_one_div_of_le (mul_pos hR hL) (mul_le_mul_of_nonneg_right hRR' hL.le)
  linarith

/-- **General form.** If `ζ s ≠ 0` for `Re s > θ` (`θ < 1`) and every nontrivial zero has
`|Im s| ≥ γ` (`γ > 1`), then `R = 1 / ((1 − θ) log γ)` is admissible. -/
theorem zeroFreeC8_of_quasiRHAt_of_first {θ γ : ℝ} (hθ : θ < 1) (hγ : 1 < γ)
    (hfirst : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ ≤ |s.im|)
    (h : QuasiRHAt θ) : ZeroFreeC8 (1 / ((1 - θ) * Real.log γ)) := by
  intro s ht hσ hz
  have him : s.im ≠ 0 := by intro h0; rw [h0] at ht; norm_num at ht
  obtain ⟨h0, h1, -⟩ := zero_mem_strip hz him
  have hγt : γ ≤ |s.im| := hfirst s hz h0 h1
  have hLg : 0 < Real.log γ := Real.log_pos hγ
  have hLt : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have hle : Real.log γ ≤ Real.log |s.im| := Real.log_le_log (by linarith) hγt
  have h1θ : 0 < 1 - θ := by linarith
  have heq : 1 / (1 / ((1 - θ) * Real.log γ) * Real.log |s.im|)
      = (1 - θ) * Real.log γ / Real.log |s.im| := by
    field_simp
  rw [heq] at hσ
  have hfrac : (1 - θ) * Real.log γ / Real.log |s.im| ≤ 1 - θ := by
    rw [div_le_iff₀ hLt]
    exact mul_le_mul_of_nonneg_left hle h1θ.le
  exact h s (by linarith) hz

/-- **General form with the `14` certificate.** A zero-free half-plane `Re s > θ`, `θ < 1`, gives
`C₈ ≤ 1 / ((1 − θ) log 14)`. -/
theorem zeroFreeC8_of_quasiRHAt {θ : ℝ} (hθ : θ < 1) (h : QuasiRHAt θ) :
    ZeroFreeC8 (1 / ((1 - θ) * Real.log 14)) :=
  zeroFreeC8_of_quasiRHAt_of_first hθ (by norm_num)
    (fun _ hz h0 h1 => fourteen_le_of_strip_zero hz h0 h1) h

/-- **`C₈ ≤ 8 / log 14 ≈ 3.0314`** from OpenAI's quasi-RH (`Re s > 7/8` zero-free). -/
theorem c8_le_of_quasiRH (h : QuasiRH) : ZeroFreeC8 (8 / Real.log 14) := by
  have := zeroFreeC8_of_quasiRHAt (θ := 7 / 8) (by norm_num) h
  have he : (1 : ℝ) / ((1 - 7 / 8) * Real.log 14) = 8 / Real.log 14 := by
    field_simp; norm_num
  rwa [he] at this

/-- With `γ₁` the lowest ordinate (hypothesis), quasi-RH gives `C₈ ≤ 8 / log γ₁ ≈ 3.0203`. -/
theorem c8_le_of_quasiRH_of_first {γ₁ : ℝ} (hγ : 1 < γ₁)
    (hfirst : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im|)
    (h : QuasiRH) : ZeroFreeC8 (8 / Real.log γ₁) := by
  have := zeroFreeC8_of_quasiRHAt_of_first (θ := 7 / 8) (by norm_num) hγ hfirst h
  have he : (1 : ℝ) / ((1 - 7 / 8) * Real.log γ₁) = 8 / Real.log γ₁ := by
    field_simp; norm_num
  rwa [he] at this

/-- The `11/12` instance: `Re s > 11/12` zero-free gives `C₈ ≤ 12 / log 14 ≈ 4.5471`. -/
theorem c8_le_of_quasiRHAt_eleven_twelfths (h : QuasiRHAt (11 / 12)) :
    ZeroFreeC8 (12 / Real.log 14) := by
  have := zeroFreeC8_of_quasiRHAt (θ := 11 / 12) (by norm_num) h
  have he : (1 : ℝ) / ((1 - 11 / 12) * Real.log 14) = 12 / Real.log 14 := by
    field_simp; norm_num
  rwa [he] at this

/-- **Lower bound** (the table's `2 / log γ₁`): if `ζ(1/2 + iγ₁) = 0` with `γ₁ ≥ 2`, every
admissible `R > 0` satisfies `R ≥ 2 / log γ₁`. -/
theorem c8_lower_bound {R γ₁ : ℝ} (hR : 0 < R) (hγ : 2 ≤ γ₁)
    (hzero : riemannZeta (1 / 2 + γ₁ * I) = 0) (h : ZeroFreeC8 R) :
    2 / Real.log γ₁ ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hL : 0 < Real.log γ₁ := Real.log_pos (by linarith)
  have him : (1 / 2 + γ₁ * I : ℂ).im = γ₁ := by simp
  have hre : (1 / 2 + γ₁ * I : ℂ).re = 1 / 2 := by simp
  have habs : |(1 / 2 + γ₁ * I : ℂ).im| = γ₁ := by rw [him]; exact abs_of_pos (by linarith)
  apply h (1 / 2 + γ₁ * I) (by rw [habs]; exact hγ) _ hzero
  rw [habs, hre]
  have hRL : R * Real.log γ₁ < 2 := by rwa [lt_div_iff₀ hL] at hlt
  have : 1 / 2 < 1 / (R * Real.log γ₁) := by
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos hR hL)]; linarith
  linarith

/-- **General verified-height form.** Zero-free `Re s > θ` (`θ ≤ 1`), RH verified to height `H > 0`, every
nontrivial zero at height `≥ γ` (`γ > 1`), and `log γ ≤ 2(1 − θ) log H`: then
`R = 2 / log γ` is admissible. -/
theorem zeroFreeC8_of_verified_of_first {θ H γ : ℝ} (hθ1 : θ ≤ 1) (hH0 : 0 < H) (hγ : 1 < γ)
    (hγH : Real.log γ ≤ 2 * (1 - θ) * Real.log H)
    (hfirst : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ ≤ |s.im|)
    (hq : QuasiRHAt θ) (hv : RHVerifiedTo H) : ZeroFreeC8 (2 / Real.log γ) := by
  intro s ht hσ hz
  have him : s.im ≠ 0 := by intro h0; rw [h0] at ht; norm_num at ht
  obtain ⟨h0, h1, -⟩ := zero_mem_strip hz him
  have hγt : γ ≤ |s.im| := hfirst s hz h0 h1
  have hLg : 0 < Real.log γ := Real.log_pos hγ
  have hLt : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have heq : 1 / (2 / Real.log γ * Real.log |s.im|) = Real.log γ / (2 * Real.log |s.im|) := by
    field_simp
  rw [heq] at hσ
  -- the zero, reflected to the upper half-plane if necessary
  have hz' : riemannZeta (if 0 < s.im then s else (starRingEnd ℂ) s) = 0 := by
    split_ifs
    · exact hz
    · rw [riemannZeta_conj, hz, map_zero]
  have hre' : (if 0 < s.im then s else (starRingEnd ℂ) s).re = s.re := by split_ifs <;> simp
  have him' : (if 0 < s.im then s else (starRingEnd ℂ) s).im = |s.im| := by
    split_ifs with hpos
    · exact (abs_of_pos hpos).symm
    · simp only [conj_im]
      exact (abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) him)).symm
  by_cases hH : |s.im| ≤ H
  · -- verified range: `Re s = 1/2`, but the threshold is `≥ 1/2`
    have hhalf := hv _ hz' (by rw [hre']; exact h0) (by rw [hre']; exact h1)
      (by rw [him']; exact abs_pos.mpr him) (by rw [him']; exact hH)
    rw [hre'] at hhalf
    have hle : Real.log γ ≤ Real.log |s.im| := Real.log_le_log (by linarith) hγt
    have : Real.log γ / (2 * Real.log |s.im|) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · -- above the verified range: `Re s ≤ θ`, but the threshold is `≥ θ`
    replace hH := not_le.mp hH
    have hLH : Real.log H ≤ Real.log |s.im| := Real.log_le_log hH0 hH.le
    have hθ : Real.log γ / (2 * Real.log |s.im|) ≤ 1 - θ := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 * (1 - θ) * Real.log H ≤ 2 * (1 - θ) * Real.log |s.im| :=
        mul_le_mul_of_nonneg_left hLH (by linarith)
      linarith
    exact hq s (by linarith) hz

/-- **`C₈ ≤ 2 / log 14 ≈ 0.75784`** from quasi-RH and Platt–Trudgian (RH to `3·10¹²`). No
hypothesis on the lowest zero is needed: the kerr-lean `14` certificate supplies the height. -/
theorem c8_le_two_div_log_fourteen_of_verified (hq : QuasiRH)
    (hv : RHVerifiedTo (3 * 10 ^ 12)) : ZeroFreeC8 (2 / Real.log 14) := by
  refine zeroFreeC8_of_verified_of_first (θ := 7 / 8) (by norm_num) (by norm_num) (by norm_num) ?_
    (fun _ hz h0 h1 => fourteen_le_of_strip_zero hz h0 h1) hq hv
  have : Real.log ((14 : ℝ) ^ 4) ≤ Real.log (3 * 10 ^ 12) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at this
  norm_num at this ⊢
  linarith

/-- **`C₈ = 2 / log γ₁`** given quasi-RH, Platt–Trudgian, and three facts about the lowest
ordinate `γ₁ = 14.1347…` that are not in Lean: `ζ(1/2 + iγ₁) = 0`, every nontrivial zero has
`|Im s| ≥ γ₁`, and `γ₁ < 15`. Stated as `IsLeast` over the admissible `R > 0`. -/
theorem c8_eq_lower_of_verified {γ₁ : ℝ} (hq : QuasiRH) (hv : RHVerifiedTo (3 * 10 ^ 12))
    (hpos : 0 < γ₁) (hlt : γ₁ < 15) (hzero : riemannZeta (1 / 2 + γ₁ * I) = 0)
    (hfirst : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im|) :
    IsLeast {R : ℝ | 0 < R ∧ ZeroFreeC8 R} (2 / Real.log γ₁) := by
  have h14 : (14 : ℝ) ≤ γ₁ := by
    have := fourteen_le_of_strip_zero hzero (by norm_num) (by norm_num)
    simpa [abs_of_pos hpos] using this
  have hL : 0 < Real.log γ₁ := Real.log_pos (by linarith)
  refine ⟨⟨div_pos two_pos hL, ?_⟩, fun R hR => c8_lower_bound hR.1 (by linarith) hzero hR.2⟩
  refine zeroFreeC8_of_verified_of_first (θ := 7 / 8) (by norm_num) (by norm_num) (by linarith) ?_ hfirst hq hv
  have : Real.log (γ₁ ^ 4) ≤ Real.log (3 * 10 ^ 12) := by
    refine Real.log_le_log (by positivity) ?_
    have : γ₁ ^ 4 ≤ 15 ^ 4 := pow_le_pow_left₀ hpos.le hlt.le 4
    linarith [show (15 : ℝ) ^ 4 ≤ 3 * 10 ^ 12 by norm_num]
  rw [Real.log_pow] at this
  norm_num at this ⊢
  linarith

/-- The `11/12` half-plane (OpenAI, *The Quasi-Riemann Hypothesis*, 5 October 2026, Theorem 1.1)
with Platt–Trudgian already gives `C₈ ≤ 2 / log 14`. -/
theorem c8_le_two_div_log_fourteen_of_verified_of_eleven_twelfths (hq : QuasiRHAt (11 / 12))
    (hv : RHVerifiedTo (3 * 10 ^ 12)) : ZeroFreeC8 (2 / Real.log 14) := by
  refine zeroFreeC8_of_verified_of_first (θ := 11 / 12) (by norm_num) (by norm_num) (by norm_num) ?_
    (fun _ hz h0 h1 => fourteen_le_of_strip_zero hz h0 h1) hq hv
  have : Real.log ((14 : ℝ) ^ 6) ≤ Real.log (3 * 10 ^ 12) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at this
  norm_num at this ⊢
  linarith

/-- `C₈ = 2 / log γ₁` from the `11/12` half-plane and Platt–Trudgian (same `γ₁` hypotheses as
`c8_eq_lower_of_verified`). -/
theorem c8_eq_lower_of_verified_of_eleven_twelfths {γ₁ : ℝ} (hq : QuasiRHAt (11 / 12))
    (hv : RHVerifiedTo (3 * 10 ^ 12))
    (hpos : 0 < γ₁) (hlt : γ₁ < 15) (hzero : riemannZeta (1 / 2 + γ₁ * I) = 0)
    (hfirst : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im|) :
    IsLeast {R : ℝ | 0 < R ∧ ZeroFreeC8 R} (2 / Real.log γ₁) := by
  have h14 : (14 : ℝ) ≤ γ₁ := by
    have := fourteen_le_of_strip_zero hzero (by norm_num) (by norm_num)
    simpa [abs_of_pos hpos] using this
  have hL : 0 < Real.log γ₁ := Real.log_pos (by linarith)
  refine ⟨⟨div_pos two_pos hL, ?_⟩, fun R hR => c8_lower_bound hR.1 (by linarith) hzero hR.2⟩
  refine zeroFreeC8_of_verified_of_first (θ := 11 / 12) (by norm_num) (by norm_num) (by linarith)
    ?_ hfirst hq hv
  have : Real.log (γ₁ ^ 6) ≤ Real.log (3 * 10 ^ 12) := by
    refine Real.log_le_log (by positivity) ?_
    have : γ₁ ^ 6 ≤ 15 ^ 6 := pow_le_pow_left₀ hpos.le hlt.le 6
    linarith [show (15 : ℝ) ^ 6 ≤ 3 * 10 ^ 12 by norm_num]
  rw [Real.log_pow] at this
  norm_num at this ⊢
  linarith

end Kerr.TaoC8
