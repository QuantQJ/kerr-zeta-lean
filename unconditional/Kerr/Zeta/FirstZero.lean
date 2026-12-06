import Kerr.Zeta.ClassicalResults
import Kerr.Zeta.GammaArg
import Kerr.Zeta.Conjugation

/-! # The lowest zero of `ζ`

`ζ` has a zero `1/2 + iγ` with `14 ≤ γ < 15` (`exists_zero`): the completed zeta function is
real on the critical line, negative at height 13 and positive at height 15. The two signs come
from a disc evaluation of `ζ` and the polar form of `Γℝ(1/2 + it)`.

Under the Riemann hypothesis the lowest such `γ` is the lowest zero ordinate
(`exists_first_zero`). -/

noncomputable section
open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Kerr.FirstZero
open Kerr.ZetaBasic Kerr.ZetaClassical Kerr.ZetaClassical.Disc
open Kerr.AlphaStarDerivation.ArgSeries Kerr.RvM

/-! ### `ζ(1/2 + it)` in a disc -/

def ptOK (t : ℚ) : Bool :=
  ((List.range 20).all fun i => decide (|-(1 / 2 : ℚ) * lc i| + |-t * lc i| ≤ 64)) &&
    decide ((|(1 / 2 : ℚ)| + |t|) * etaL ≤ 1 / 2)

/-- Radius of the disc around `F20disc (1/2) t` that contains `ζ(1/2 + it)`. -/
def rad (t : ℚ) : ℚ := (F20disc (1 / 2) t).r + E20q t

theorem zeta_near {t : ℚ} (ht : 0 < t) (hc : ptOK t = true) :
    ‖riemannZeta (((1 / 2 : ℚ) : ℂ) + (t : ℂ) * I) - (F20disc (1 / 2) t).c‖ ≤ (rad t : ℝ) := by
  simp only [ptOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨h64, hη⟩ := hc
  set s0 : ℂ := ((1 / 2 : ℚ) : ℂ) + (t : ℂ) * I with hs0
  have hre : s0.re = 1 / 2 := by simp [hs0]
  have him : s0.im = t := by simp [hs0]
  have hpw : ∀ i < 20, (pwD (1 / 2) t i).Contains (npow i s0) :=
    fun i hi => pwD_contains hi (h64 i hi) hη
  have hF : (F20disc (1 / 2) t).Contains (F20 s0) := by
    unfold F20disc F20
    refine add_contains (add_contains (sumD_contains 19 fun i hi => hpw i (by omega)) ?_) ?_
    · exact smul_contains 20 (round_contains (mul_contains (hpw 19 (by norm_num))
        (cinv_contains (1 / 2) t ht)))
    · exact smul_contains (1 / 2) (hpw 19 (by norm_num))
  have hs1 : s0 ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    norm_num at this
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hE := zeta_sub_F20_le (s := s0) (by rw [hre]) (by rw [hre]; norm_num) (thi := (t : ℝ))
    (by rw [him, abs_of_pos htR]) hs1
  have hF' : ‖F20 s0 - (F20disc (1 / 2) t).c‖ ≤ ((F20disc (1 / 2) t).r : ℝ) := hF
  have htri := norm_add_le (riemannZeta s0 - F20 s0) (F20 s0 - (F20disc (1 / 2) t).c)
  rw [sub_add_sub_cancel] at htri
  have e : ((E20q t : ℚ) : ℝ) = (1 + (t : ℝ)) * (2237 / 10000) / 240 +
      (1 + (t : ℝ)) * (2 + t) * (3 + t) * (2237 / 10000) / (720 * 8000) +
      (1 + (t : ℝ)) * (2 + t) * (3 + t) * (4 + t) * (2 * (2295 / 10000)) / (720 * 8000) := by
    unfold E20q; push_cast; ring
  have er : ((rad t : ℚ) : ℝ) = ((F20disc (1 / 2) t).r : ℝ) + ((E20q t : ℚ) : ℝ) := by
    unfold rad; push_cast; ring
  rw [er, e]
  linarith

theorem zeta_re_im {t : ℚ} (ht : 0 < t) (hc : ptOK t = true) :
    |(riemannZeta (((1 / 2 : ℚ) : ℂ) + (t : ℂ) * I)).re - ((F20disc (1 / 2) t).re : ℝ)| ≤ (rad t : ℝ) ∧
    |(riemannZeta (((1 / 2 : ℚ) : ℂ) + (t : ℂ) * I)).im - ((F20disc (1 / 2) t).im : ℝ)| ≤ (rad t : ℝ) := by
  have h := zeta_near ht hc
  have cre : ((F20disc (1 / 2) t).c).re = ((F20disc (1 / 2) t).re : ℝ) := by simp [Disc.c]
  have cim : ((F20disc (1 / 2) t).c).im = ((F20disc (1 / 2) t).im : ℝ) := by simp [Disc.c]
  constructor
  · have := (Complex.abs_re_le_norm _).trans h
    rwa [Complex.sub_re, cre] at this
  · have := (Complex.abs_im_le_norm _).trans h
    rwa [Complex.sub_im, cim] at this

def chkNeg (t : ℚ) : Bool :=
  ptOK t && decide (rad t < (F20disc (1 / 2) t).re) && decide ((F20disc (1 / 2) t).im + rad t < 0)

def chkPos (t : ℚ) : Bool :=
  ptOK t && decide (rad t < (F20disc (1 / 2) t).im)

theorem chk13 : chkNeg 13 = true := by decide +kernel

theorem chk15 : chkPos 15 = true := by decide +kernel

/-! ### The completed zeta function on the critical line -/

lemma re_half (t : ℝ) : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp

lemma im_half (t : ℝ) : ((1 / 2 : ℂ) + (t : ℂ) * I).im = t := by simp

lemma half_ne_zero (t : ℝ) : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [re_half] at this
  norm_num at this

lemma half_ne_one (t : ℝ) : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [re_half] at this
  norm_num at this

/-- `Λ(1/2 + it)` as a real number. -/
def Lam (t : ℝ) : ℝ := (completedRiemannZeta (1 / 2 + t * I)).re

lemma completed_im (t : ℝ) : (completedRiemannZeta (1 / 2 + t * I)).im = 0 := by
  have h1 := Kerr.ZetaConj.completedRiemannZeta_conj (1 / 2 + t * I)
  have h2 : conj ((1 / 2 : ℂ) + (t : ℂ) * I) = 1 - (1 / 2 + t * I) := by
    apply Complex.ext
    · rw [Complex.conj_re, Complex.sub_re, re_half]; norm_num
    · rw [Complex.conj_im, Complex.sub_im, im_half]; simp
  rw [h2, completedRiemannZeta_one_sub] at h1
  exact Complex.conj_eq_iff_im.mp h1.symm

lemma completed_eq_ofReal (t : ℝ) : completedRiemannZeta (1 / 2 + t * I) = ((Lam t : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]; rfl
  · rw [Complex.ofReal_im]; exact completed_im t

lemma Gammaℝ_half_ne_zero (t : ℝ) : Gammaℝ (1 / 2 + t * I) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by rw [re_half]; norm_num)

lemma completed_eq_mul (t : ℝ) :
    completedRiemannZeta (1 / 2 + t * I) = Gammaℝ (1 / 2 + t * I) * riemannZeta (1 / 2 + t * I) := by
  rw [riemannZeta_def_of_ne_zero (half_ne_zero t)]
  exact ((div_eq_iff (Gammaℝ_half_ne_zero t)).mp rfl).trans (mul_comm _ _)

/-- With `θ = Sarg(t/2) − (t/2) log π` and some `q > 0`:
`q · ζ(1/2 + it) = Λ(1/2 + it) · e^{−iθ}`. -/
theorem polar_rel {t : ℝ} (ht : 0 ≤ t) : ∃ q : ℝ, 0 < q ∧
    q * (riemannZeta (1 / 2 + t * I)).re =
      Lam t * Real.cos (Sarg (t / 2) - t / 2 * Real.log π) ∧
    q * (riemannZeta (1 / 2 + t * I)).im =
      -(Lam t * Real.sin (Sarg (t / 2) - t / 2 * Real.log π)) := by
  obtain ⟨q, hq, hG⟩ := Gammaℝ_polar ht
  refine ⟨q, hq, ?_⟩
  have hL : ((Lam t : ℝ) : ℂ) = (q : ℂ) *
      exp (((Sarg (t / 2) - t / 2 * Real.log π : ℝ) : ℂ) * I) * riemannZeta (1 / 2 + t * I) := by
    rw [← completed_eq_ofReal, completed_eq_mul, hG]
  generalize Sarg (t / 2) - t / 2 * Real.log π = θ at hL ⊢
  generalize riemannZeta (1 / 2 + t * I) = z at hL ⊢
  have hEE : exp ((θ : ℂ) * I) * exp (((-θ : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]
    have : (θ : ℂ) * I + ((-θ : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have hz : (q : ℂ) * z = ((Lam t : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) := by
    linear_combination (-(exp (((-θ : ℝ) : ℂ) * I))) * hL - ((q : ℂ) * z) * hEE
  constructor
  · have := congrArg Complex.re hz
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg] at this
    exact this
  · have := congrArg Complex.im hz
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg] at this
    rw [this]; ring

theorem Lam_neg_of {t : ℝ} (ht : 0 ≤ t) (hre : 0 < (riemannZeta (1 / 2 + t * I)).re)
    (him : (riemannZeta (1 / 2 + t * I)).im < 0)
    (h1 : -(π + π / 2) < Sarg (t / 2) - t / 2 * Real.log π)
    (h2 : Sarg (t / 2) - t / 2 * Real.log π ≤ 0) : Lam t < 0 := by
  obtain ⟨q, hq, e1, e2⟩ := polar_rel ht
  generalize Sarg (t / 2) - t / 2 * Real.log π = θ at h1 h2 e1 e2
  by_contra hL
  push Not at hL
  have hc : 0 < Lam t * Real.cos θ := by rw [← e1]; exact mul_pos hq hre
  have hs : 0 < Lam t * Real.sin θ := by
    have : q * (riemannZeta (1 / 2 + t * I)).im < 0 := mul_neg_of_pos_of_neg hq him
    rw [e2] at this
    linarith
  have hLpos : 0 < Lam t := by
    rcases hL.lt_or_eq with h | h
    · exact h
    · rw [← h] at hc; simp at hc
  have hcos : 0 < Real.cos θ := (pos_iff_pos_of_mul_pos hc).mp hLpos
  have hsin : 0 < Real.sin θ := (pos_iff_pos_of_mul_pos hs).mp hLpos
  by_cases hπ : -π ≤ θ
  · exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 hπ) (not_le.mpr hsin)
  · push Not at hπ
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith [Real.pi_pos])
      (by linarith)
    rw [Real.cos_neg] at this
    linarith

theorem Lam_pos_of {t : ℝ} (ht : 0 ≤ t) (him : 0 < (riemannZeta (1 / 2 + t * I)).im)
    (h1 : -π ≤ Sarg (t / 2) - t / 2 * Real.log π)
    (h2 : Sarg (t / 2) - t / 2 * Real.log π ≤ 0) : 0 < Lam t := by
  obtain ⟨q, hq, -, e2⟩ := polar_rel ht
  generalize Sarg (t / 2) - t / 2 * Real.log π = θ at h1 h2 e2
  by_contra hL
  push Not at hL
  have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 h1
  have hpos : 0 < q * (riemannZeta (1 / 2 + t * I)).im := mul_pos hq him
  rw [e2] at hpos
  have := mul_nonneg_of_nonpos_of_nonpos hL hsin
  linarith

/-! ### The argument at heights 13 and 15 -/

lemma log_lower {y c : ℝ} (hc : 0 < c) (h : 2 * π * c ≤ y) :
    Real.log 2 + Real.log π + Real.log c ≤ Real.log y := by
  have hpos : 0 < 2 * π * c := by positivity
  have := Real.log_le_log hpos h
  rwa [Real.log_mul (by positivity) hc.ne', Real.log_mul (by norm_num) Real.pi_ne_zero] at this

lemma log_upper {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (h : y ≤ 2 * π * c) :
    Real.log y ≤ Real.log 2 + Real.log π + Real.log c := by
  have := Real.log_le_log hy h
  rwa [Real.log_mul (by positivity) hc.ne', Real.log_mul (by norm_num) Real.pi_ne_zero] at this

theorem theta13 : -(π + π / 2) < Sarg ((13 : ℝ) / 2) - (13 : ℝ) / 2 * Real.log π ∧
    Sarg ((13 : ℝ) / 2) - (13 : ℝ) / 2 * Real.log π ≤ 0 := by
  have hy : (0 : ℝ) < 13 / 2 := by norm_num
  obtain ⟨b1, b2⟩ := Sarg_bounds hy
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have l1 := log_lower (y := 13 / 2) (c := 1) one_pos (by linarith)
  have l2 := log_upper (y := 13 / 2) (c := 26 / 25) hy (by norm_num) (by linarith)
  have l3 : Real.log (26 / 25) ≤ 1 / 25 := by
    have := Real.log_le_sub_one_of_pos (x := 26 / 25) (by norm_num)
    linarith
  rw [Real.log_one] at l1
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have e : (1 : ℝ) / (32 * (13 / 2)) = 1 / 208 := by norm_num
  rw [e] at b2
  constructor <;> linarith

theorem theta15 : -π ≤ Sarg ((15 : ℝ) / 2) - (15 : ℝ) / 2 * Real.log π ∧
    Sarg ((15 : ℝ) / 2) - (15 : ℝ) / 2 * Real.log π ≤ 0 := by
  have hy : (0 : ℝ) < 15 / 2 := by norm_num
  obtain ⟨b1, b2⟩ := Sarg_bounds hy
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have l1 := log_lower (y := 15 / 2) (c := 119 / 100) (by norm_num) (by linarith)
  have l2 := log_upper (y := 15 / 2) (c := 6 / 5) hy (by norm_num) (by linarith)
  have l3 : (19 : ℝ) / 119 ≤ Real.log (119 / 100) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 119 / 100) (by norm_num)
    norm_num at this ⊢
    linarith
  have l4 : Real.log (6 / 5) ≤ 1 / 5 := by
    have := Real.log_le_sub_one_of_pos (x := 6 / 5) (by norm_num)
    linarith
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have e : (1 : ℝ) / (32 * (15 / 2)) = 1 / 240 := by norm_num
  rw [e] at b2
  constructor <;> linarith

theorem Lam_13_neg : Lam 13 < 0 := by
  have hc := chk13
  simp only [chkNeg, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp, hr⟩, hi⟩ := hc
  obtain ⟨h1, h2⟩ := zeta_re_im (t := 13) (by norm_num) hp
  have e : ((1 / 2 : ℚ) : ℂ) + ((13 : ℚ) : ℂ) * I = 1 / 2 + ((13 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e] at h1 h2
  have hr' : ((rad 13 : ℚ) : ℝ) < ((F20disc (1 / 2) 13).re : ℝ) := by exact_mod_cast hr
  have hi' : ((F20disc (1 / 2) 13).im : ℝ) + ((rad 13 : ℚ) : ℝ) < 0 := by exact_mod_cast hi
  obtain ⟨t1, t2⟩ := theta13
  refine Lam_neg_of (t := 13) (by norm_num) ?_ ?_ t1 t2
  · linarith [(abs_le.mp h1).1]
  · linarith [(abs_le.mp h2).2]

theorem Lam_15_pos : 0 < Lam 15 := by
  have hc := chk15
  simp only [chkPos, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hp, hi⟩ := hc
  obtain ⟨-, h2⟩ := zeta_re_im (t := 15) (by norm_num) hp
  have e : ((1 / 2 : ℚ) : ℂ) + ((15 : ℚ) : ℂ) * I = 1 / 2 + ((15 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e] at h2
  have hi' : ((rad 15 : ℚ) : ℝ) < ((F20disc (1 / 2) 15).im : ℝ) := by exact_mod_cast hi
  obtain ⟨t1, t2⟩ := theta15
  refine Lam_pos_of (t := 15) (by norm_num) ?_ t1 t2
  linarith [(abs_le.mp h2).1]

/-! ### A zero between heights 14 and 15 -/

theorem continuous_Lam : Continuous Lam := by
  have hg : Continuous (fun t : ℝ => completedRiemannZeta (1 / 2 + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I))
      (differentiableAt_completedZeta (half_ne_zero t) (half_ne_one t)).continuousAt
      (by fun_prop)
  exact Complex.continuous_re.comp hg

/-- `ζ` has a zero `1/2 + iγ` with `14 ≤ γ < 15`. -/
theorem exists_zero : ∃ γ : ℝ, 14 ≤ γ ∧ γ < 15 ∧ riemannZeta (1 / 2 + γ * I) = 0 := by
  have h := intermediate_value_Icc (a := (13 : ℝ)) (b := 15) (by norm_num)
    continuous_Lam.continuousOn
  obtain ⟨γ, ⟨h13, h15⟩, hγ⟩ := h ⟨Lam_13_neg.le, Lam_15_pos.le⟩
  have hz : riemannZeta (1 / 2 + γ * I) = 0 := by
    have hΛ : completedRiemannZeta (1 / 2 + γ * I) = 0 := by
      rw [completed_eq_ofReal, hγ, Complex.ofReal_zero]
    rw [completed_eq_mul] at hΛ
    exact (mul_eq_zero.mp hΛ).resolve_left (Gammaℝ_half_ne_zero γ)
  refine ⟨γ, ?_, ?_, hz⟩
  · by_contra h
    push Not at h
    exact zeta_ne_zero_strip_lt_fourteen (s := 1 / 2 + γ * I) (by rw [re_half]; norm_num)
      (by rw [re_half]; norm_num) (by rw [im_half, abs_of_nonneg (by linarith)]; exact h) hz
  · rcases h15.lt_or_eq with h | h
    · exact h
    · rw [h] at hγ
      linarith [Lam_15_pos]

/-- Under the Riemann hypothesis, the lowest zero ordinate `γ₁` exists, with `14 ≤ γ₁ < 15`. -/
theorem exists_first_zero (hRH : RiemannHypothesis') :
    ∃ γ₁ : ℝ, 14 ≤ γ₁ ∧ γ₁ < 15 ∧ riemannZeta (1 / 2 + γ₁ * I) = 0 ∧
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → γ₁ ≤ |s.im| := by
  obtain ⟨γ, h14, h15, hz⟩ := exists_zero
  have hgc : Continuous (fun t : ℝ => riemannZeta (1 / 2 + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I))
      (differentiableAt_riemannZeta (half_ne_one t)).continuousAt (by fun_prop)
  have hKc : IsCompact (Icc (14 : ℝ) 15 ∩ (fun t : ℝ => riemannZeta (1 / 2 + t * I)) ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hgc)
  obtain ⟨γ₁, ⟨⟨g1, g2⟩, g3⟩, hmin⟩ := hKc.exists_isLeast ⟨γ, ⟨h14, h15.le⟩, hz⟩
  have g3' : riemannZeta (1 / 2 + γ₁ * I) = 0 := g3
  have hγ₁γ : γ₁ ≤ γ := hmin ⟨⟨h14, h15.le⟩, hz⟩
  have key : ∀ t : ℝ, 0 < t → riemannZeta (1 / 2 + t * I) = 0 → γ₁ ≤ t := by
    intro t ht hzt
    by_contra hlt
    push Not at hlt
    have h14t : 14 ≤ t := by
      by_contra h
      push Not at h
      exact zeta_ne_zero_strip_lt_fourteen (s := 1 / 2 + t * I) (by rw [re_half]; norm_num)
        (by rw [re_half]; norm_num) (by rw [im_half, abs_of_pos ht]; exact h) hzt
    have := hmin ⟨⟨h14t, by linarith⟩, hzt⟩
    linarith
  refine ⟨γ₁, g1, lt_of_le_of_lt hγ₁γ h15, g3', ?_⟩
  intro s hs h0 h1
  have hre : s.re = 1 / 2 := hRH s ⟨hs, h0, h1⟩
  have him0 : s.im ≠ 0 := by
    intro h
    exact zeta_ne_zero_strip_lt_fourteen h0 h1 (by rw [h]; norm_num) hs
  rcases lt_or_gt_of_ne him0 with hneg | hpos
  · have e : ((1 / 2 : ℂ) + ((-s.im : ℝ) : ℂ) * I) = conj s := by
      apply Complex.ext
      · rw [re_half, Complex.conj_re, hre]
      · rw [im_half, Complex.conj_im]
    have hc : riemannZeta (1 / 2 + ((-s.im : ℝ) : ℂ) * I) = 0 := by
      rw [e, Kerr.ZetaConj.riemannZeta_conj, hs, map_zero]
    have := key (-s.im) (by linarith) hc
    rw [abs_of_neg hneg]
    exact this
  · have e : ((1 / 2 : ℂ) + ((s.im : ℝ) : ℂ) * I) = s := by
      apply Complex.ext
      · rw [re_half, hre]
      · rw [im_half]
    rw [abs_of_pos hpos]
    exact key s.im hpos (by rw [e]; exact hs)

end Kerr.FirstZero

#print axioms Kerr.FirstZero.exists_zero
#print axioms Kerr.FirstZero.exists_first_zero
