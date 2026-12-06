import Mathlib

/-!
# A series for the argument of `Γ(1/4 + iy)`

`ArgSeries.Sarg y = -arctan(4y) + Σ_{k≥0} [y·log(1 + 1/(k+1)) - arctan(y/(k + 5/4))]` is an
argument of `Γ(1/4 + iy)` for `y ≥ 0` (`ArgSeries.Gamma_polar`), from Euler's limit
`Γ(z) = lim GammaSeq z n` with each factor written in polar form. `Sarg` is convex on `[0, ∞)`.
Used in `Kerr/Zeta/RiemannVonMangoldt.lean` for the phase of the `Γ`-factor.
-/

/-! ### Argument series for `Γ(1/4 + i y)` (added 2026-11-11 to close the root target) -/

namespace Kerr.AlphaStarDerivation.ArgSeries
open Real Filter Topology

lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : arctan u ≤ u := by
  have hmono : Monotone (fun x : ℝ => x - arctan x) := by
    apply monotone_of_deriv_nonneg (differentiable_id.sub differentiable_arctan)
    intro x
    rw [((hasDerivAt_id x).sub (hasDerivAt_arctan x)).deriv]
    have : 1 / (1 + x^2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    linarith
  have := hmono hu
  simp at this; linarith

lemma cubic_le_arctan {u : ℝ} (hu : 0 ≤ u) : u - u^3/3 ≤ arctan u := by
  have hmono : Monotone (fun x : ℝ => arctan x - x + x^3/3) := by
    apply monotone_of_deriv_nonneg
    · exact (differentiable_arctan.sub differentiable_id).add
        ((differentiable_id.pow 3).div_const 3)
    intro x
    have h := ((hasDerivAt_arctan x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 3)
    have h' : HasDerivAt (fun x : ℝ => arctan x - x + x^3/3)
        (1 / (1 + x^2) - 1 + ((3:ℕ):ℝ) * x^(3-1) / 3) x := h
    rw [h'.deriv]
    have e : 1 / (1 + x^2) - 1 + ((3:ℕ):ℝ) * x^(3-1) / 3 = x^4 / (1 + x^2) := by
      norm_num; field_simp; ring
    rw [e]; positivity
  have := hmono hu
  simp at this; linarith

lemma arctan_ge_pi_div_two_sub_inv {u : ℝ} (hu : 0 < u) : π/2 - 1/u ≤ arctan u := by
  have h := arctan_inv_of_pos hu
  have h2 := arctan_le_self_of_nonneg (inv_nonneg.2 hu.le)
  rw [one_div]; linarith

lemma log_cubic_upper {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ u - u^2/2 + u^3/3 := by
  have hmono : MonotoneOn (fun x : ℝ => x - x^2/2 + x^3/3 - Real.log (1 + x)) (Set.Ici 0) := by
    have hd : ∀ x ∈ Set.Ici (0:ℝ), HasDerivAt (fun x : ℝ => x - x^2/2 + x^3/3 - Real.log (1 + x))
        (1 - (((2:ℕ):ℝ) * x^(2-1))/2 + (((3:ℕ):ℝ) * x^(3-1))/3 - 1/(1+x)) x := by
      intro x hx
      have hx' : (1 + x) ≠ 0 := by simp at hx; linarith
      have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)).sub
        (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log hx')
      exact this.congr_deriv (by simp)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ici] at hx
      exact (hd x (Set.mem_Ici.2 (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      rw [(hd x (Set.mem_Ici.2 (le_of_lt hx))).deriv]
      have hx0 : 0 < x := hx
      have e : (1:ℝ) - (((2:ℕ):ℝ) * x^(2-1))/2 + (((3:ℕ):ℝ) * x^(3-1))/3 - 1/(1+x)
          = x^3/(1+x) := by
        norm_num; field_simp; ring
      rw [e]; positivity
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  simp at this; linarith

lemma log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2*a+1) ≤ Real.log (1 + a⁻¹) := by
  have h := hasSum_log_one_add_inv ha
  have := le_hasSum h 0 (fun k _ => by positivity)
  simpa [div_eq_mul_inv] using this


/-- `α_j(y) = arctan (y / (1/4 + j))`, the argument of `1/4 + j + i y`. -/
noncomputable def αf (y : ℝ) (j : ℕ) : ℝ := Real.arctan (y / (1/4 + j))

/-- The terms of the argument series. -/
noncomputable def Fk (y : ℝ) (k : ℕ) : ℝ := y * Real.log (1 + ((k:ℝ)+1)⁻¹) - αf y (k+1)

lemma αf_succ (y : ℝ) (k : ℕ) : αf y (k+1) = Real.arctan (y / ((k:ℝ) + 5/4)) := by
  unfold αf; push_cast; ring_nf

lemma Fk_lower {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    -(y/4) * (1/((k:ℝ)+7/8) - 1/((k:ℝ)+15/8)) ≤ Fk y k := by
  unfold Fk; rw [αf_succ]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hl := log_one_add_inv_ge (show (0:ℝ) < (k:ℝ)+1 by positivity)
  have ha := arctan_le_self_of_nonneg (show 0 ≤ y / ((k:ℝ) + 5/4) by positivity)
  have key : 1/((k:ℝ)+5/4) - 2/(2*((k:ℝ)+1)+1) ≤ (1/4) * (1/((k:ℝ)+7/8) - 1/((k:ℝ)+15/8)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
      ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k:ℝ), mul_nonneg hk (sq_nonneg (k:ℝ))]
  have h1 : y * (2/(2*((k:ℝ)+1)+1)) ≤ y * Real.log (1 + ((k:ℝ)+1)⁻¹) :=
    mul_le_mul_of_nonneg_left hl hy
  have h2 : y * (1/((k:ℝ)+5/4) - 2/(2*((k:ℝ)+1)+1)) ≤
      y * ((1/4) * (1/((k:ℝ)+7/8) - 1/((k:ℝ)+15/8))) := mul_le_mul_of_nonneg_left key hy
  have h3 : y / ((k:ℝ) + 5/4) = y * (1/((k:ℝ)+5/4)) := by ring
  have ha' : Real.arctan (y / ((k:ℝ)+5/4)) ≤ y * (1/((k:ℝ)+5/4)) := by rw [← h3]; exact ha
  rw [mul_sub] at h2
  have e : -(y/4) * (1/((k:ℝ)+7/8) - 1/((k:ℝ)+15/8)) = -(y * ((1/4) * (1/((k:ℝ)+7/8) - 1/((k:ℝ)+15/8)))) := by ring
  rw [e]
  linarith

/-- For `k ≥ 1`, `log(1 + 1/(k+1)) ≤ 1/(k + 5/4)`. -/
lemma log_le_inv_c {k : ℕ} (hk : 1 ≤ k) : Real.log (1 + ((k:ℝ)+1)⁻¹) ≤ 1/((k:ℝ)+5/4) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := log_cubic_upper (show (0:ℝ) ≤ ((k:ℝ)+1)⁻¹ by positivity)
  refine h.trans ?_
  set j : ℝ := (k:ℝ)+1 with hj
  have hj2 : 2 ≤ j := by linarith
  have e : 1/((k:ℝ)+5/4) = 4/(4*j+1) := by rw [hj]; field_simp; ring
  rw [e]
  have hjpos : 0 < j := by linarith
  rw [show j⁻¹ - (j⁻¹)^2/2 + (j⁻¹)^3/3 = (6*j^2 - 3*j + 2)/(6*j^3) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ j - 2) (by positivity : (0:ℝ) ≤ j^2)]

/-- `G(u) = u - arctan u`. -/
lemma Fk_upper {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    Fk y k ≤ y / ((k:ℝ)+5/4) - Real.arctan (y / ((k:ℝ)+5/4)) := by
  unfold Fk; rw [αf_succ]
  have := mul_le_mul_of_nonneg_left (log_le_inv_c hk) hy
  have e : y * (1/((k:ℝ)+5/4)) = y / ((k:ℝ)+5/4) := by ring
  linarith

lemma G_le_cube {u : ℝ} (hu : 0 ≤ u) : u - Real.arctan u ≤ u^3/3 := by
  have := cubic_le_arctan hu; linarith

lemma Fk_abs_le {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    |Fk y k| ≤ (y + y^3/3) * (1 / ((k:ℝ)+1)^2) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hj : (1:ℝ) ≤ (k:ℝ)+1 := by linarith
  rw [abs_le]; constructor
  · have h := Fk_lower hy k
    have : (1/((k:ℝ)+7/8) - 1/((k:ℝ)+15/8)) ≤ 4 * (1/((k:ℝ)+1)^2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg (k:ℝ), mul_nonneg hk (sq_nonneg (k:ℝ)), mul_nonneg hk hk]
    have h2 : 0 ≤ y^3/3 * (1/((k:ℝ)+1)^2) := by positivity
    nlinarith
  · unfold Fk; rw [αf_succ]
    have hlog : Real.log (1 + ((k:ℝ)+1)⁻¹) ≤ ((k:ℝ)+1)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ((k:ℝ)+1)⁻¹ by positivity); linarith
    set u := y / ((k:ℝ)+5/4) with hu
    have hu0 : 0 ≤ u := by positivity
    have hG := G_le_cube hu0
    have h1 : y * Real.log (1 + ((k:ℝ)+1)⁻¹) ≤ y * ((k:ℝ)+1)⁻¹ := mul_le_mul_of_nonneg_left hlog hy
    have h2 : y * ((k:ℝ)+1)⁻¹ - u ≤ y * (1/((k:ℝ)+1)^2) := by
      rw [hu, show y * ((k:ℝ)+1)⁻¹ - y / ((k:ℝ)+5/4) = y * (1/(4*((k:ℝ)+1)*((k:ℝ)+5/4))) by
        field_simp; ring]
      apply mul_le_mul_of_nonneg_left _ hy
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    have h3 : u^3/3 ≤ y^3/3 * (1/((k:ℝ)+1)^2) := by
      have hu1 : u ≤ y := by rw [hu, div_le_iff₀ (by positivity)]; nlinarith
      have : u^3 ≤ y^3 := pow_le_pow_left₀ hu0 hu1 3
      have h4 : y^3 * (1/((k:ℝ)+1)^2) ≥ y^3 * (1/((k:ℝ)+1)^3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [pow_le_pow_right₀ hj (show 2 ≤ 3 by norm_num)]
      have h5 : u^3 ≤ y^3 * (1/((k:ℝ)+1)^3) := by
        rw [hu, div_pow, mul_one_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        apply pow_le_pow_left₀ (by positivity); linarith
      nlinarith
    nlinarith

lemma summable_Fk {y : ℝ} (hy : 0 ≤ y) : Summable (Fk y) := by
  have hs : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact Summable.of_norm_bounded (hs.mul_left (y + y^3/3))
    (fun k => by rw [Real.norm_eq_abs]; exact Fk_abs_le hy k)


/-- The continuous argument of `Γ(1/4 + i y)`, as an explicit series. -/
noncomputable def Sarg (y : ℝ) : ℝ := -αf y 0 + ∑' k, Fk y k

/-- The point `1/4 + i y` (same form as in `riemann_siegel_theta`). -/
noncomputable def zc (y : ℝ) : ℂ := ((1/4:ℝ):ℂ) + Complex.I * (y:ℂ)

lemma log_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.log (1 + ((k:ℝ)+1)⁻¹) = Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; push_cast; field_simp

lemma A_identity (y : ℝ) (n : ℕ) :
    y * Real.log ((n:ℝ)+1) - ∑ j ∈ Finset.range (n+2), αf y j
      = -αf y 0 + ∑ k ∈ Finset.range n, Fk y k - αf y (n+1) := by
  rw [← log_sum, Finset.mul_sum]
  unfold Fk
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
  ring

lemma polar (a b : ℝ) (ha : 0 < a) :
    ((a:ℂ) + Complex.I * b) = ((a * √(1 + (b/a)^2) : ℝ) : ℂ) *
      Complex.exp ((Real.arctan (b/a) : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
    Real.sin_arctan]
  have hs : 0 < √(1 + (b/a)^2) := Real.sqrt_pos.2 (by positivity)
  apply Complex.ext <;> simp <;> field_simp

lemma GammaSeq_polar (y : ℝ) (n : ℕ) : ∃ R : ℝ, 0 < R ∧
    Complex.GammaSeq (zc y) (n+1) = (R:ℂ) * Complex.exp
      (((y * Real.log ((n:ℝ)+1) - ∑ j ∈ Finset.range (n+2), αf y j : ℝ) : ℂ) * Complex.I) := by
  set N : ℝ := (n:ℝ)+1 with hNdef
  have hN : 0 < N := by positivity
  have hcpow : (((n+1 : ℕ) : ℂ)) ^ zc y =
      ((Real.exp (Real.log N / 4) : ℝ) : ℂ) * Complex.exp (((y * Real.log N : ℝ) : ℂ) * Complex.I) := by
    have e : (((n+1:ℕ):ℂ)) = ((N:ℝ):ℂ) := by rw [hNdef]; push_cast; ring
    rw [e, Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne'), ← Complex.ofReal_log hN.le,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; unfold zc; push_cast; ring
  have hfac : ∀ j ∈ Finset.range (n+1+1), zc y + (j:ℂ) =
      (((1/4 + j) * √(1 + (y/(1/4 + j))^2) : ℝ) : ℂ) * Complex.exp ((αf y j : ℂ) * Complex.I) := by
    intro j _
    have := polar (1/4 + (j:ℝ)) y (by positivity)
    unfold αf; rw [← this]; unfold zc; push_cast; ring
  have hprod : ∏ j ∈ Finset.range (n+1+1), (zc y + (j:ℂ)) =
      ((∏ j ∈ Finset.range (n+1+1), ((1/4 + j) * √(1 + (y/(1/4 + j))^2)) : ℝ) : ℂ) *
        Complex.exp (((∑ j ∈ Finset.range (n+1+1), αf y j : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
    push_cast; rw [Finset.sum_mul]
  set P : ℝ := ∏ j ∈ Finset.range (n+1+1), ((1/4 + j) * √(1 + (y/(1/4 + j))^2)) with hP
  have hPpos : 0 < P := Finset.prod_pos (fun j _ => mul_pos (by positivity)
    (Real.sqrt_pos.2 (by positivity)))
  refine ⟨Real.exp (Real.log N / 4) * ((n+1).factorial : ℝ) / P, by positivity, ?_⟩
  unfold Complex.GammaSeq
  rw [hcpow, hprod]
  have hE : Complex.exp (((∑ j ∈ Finset.range (n+1+1), αf y j : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    Complex.exp_ne_zero _
  have hP0 : (P:ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
  rw [show n+2 = n+1+1 from rfl, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  push_cast
  field_simp


lemma zc_ne_neg_nat (y : ℝ) : ∀ m : ℕ, zc y ≠ -(m:ℂ) := by
  intro m h
  have := congrArg Complex.re h
  unfold zc at this; simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem Gamma_polar {y : ℝ} (hy : 0 ≤ y) :
    ∃ q : ℝ, 0 < q ∧ Complex.Gamma (zc y) = (q:ℂ) * Complex.exp ((Sarg y : ℂ) * Complex.I) := by
  set A : ℕ → ℝ := fun n => y * Real.log ((n:ℝ)+1) - ∑ j ∈ Finset.range (n+2), αf y j with hAdef
  have hA : Tendsto A atTop (𝓝 (Sarg y)) := by
    have e : A = fun n => -αf y 0 + ∑ k ∈ Finset.range n, Fk y k - αf y (n+1) := by
      funext n; exact A_identity y n
    rw [e]
    have h1 := ((summable_Fk hy).hasSum.tendsto_sum_nat).const_add (-αf y 0)
    have h2 : Tendsto (fun n : ℕ => αf y (n+1)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => y / ((n:ℝ) + 5/4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 := (Real.continuous_arctan.tendsto 0).comp this
      rw [Real.arctan_zero] at h3
      exact h3.congr (fun n => (αf_succ y n).symm)
    have := h1.sub h2
    rw [sub_zero] at this
    exact this
  have hE : Tendsto (fun n => Complex.exp ((A n : ℂ) * Complex.I)) atTop
      (𝓝 (Complex.exp ((Sarg y : ℂ) * Complex.I))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hA
  have hG : Tendsto (fun n => Complex.GammaSeq (zc y) (n+1)) atTop (𝓝 (Complex.Gamma (zc y))) :=
    (Complex.GammaSeq_tendsto_Gamma (zc y)).comp (tendsto_add_atTop_nat 1)
  choose R hR hEq using GammaSeq_polar y
  have hRlim : Tendsto (fun n => ((R n : ℝ) : ℂ)) atTop
      (𝓝 (Complex.Gamma (zc y) / Complex.exp ((Sarg y : ℂ) * Complex.I))) := by
    refine (hG.div hE (Complex.exp_ne_zero _)).congr (fun n => ?_)
    show Complex.GammaSeq (zc y) (n+1) / Complex.exp ((A n : ℂ) * Complex.I) = _
    rw [hEq n, show (y * Real.log ((n:ℝ)+1) - ∑ j ∈ Finset.range (n+2), αf y j) = A n from rfl,
      mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
  set Q := Complex.Gamma (zc y) / Complex.exp ((Sarg y : ℂ) * Complex.I)
  have hQim : Q.im = 0 := by
    have := (Complex.continuous_im.tendsto _).comp hRlim
    simp only [Function.comp_def, Complex.ofReal_im] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  have hQre : 0 ≤ Q.re := by
    have := (Complex.continuous_re.tendsto _).comp hRlim
    simp only [Function.comp_def, Complex.ofReal_re] at this
    exact ge_of_tendsto' this (fun n => (hR n).le)
  have hQ0 : Q ≠ 0 := div_ne_zero (Complex.Gamma_ne_zero (zc_ne_neg_nat y)) (Complex.exp_ne_zero _)
  have hQeq : Q = (Q.re : ℂ) := Complex.ext (by simp) (by simp [hQim])
  have hqpos : 0 < Q.re := by
    rcases hQre.lt_or_eq with h | h
    · exact h
    · exfalso; apply hQ0; rw [hQeq, ← h]; simp
  refine ⟨Q.re, hqpos, ?_⟩
  rw [← hQeq]
  simp only [Q]
  field_simp [Complex.exp_ne_zero]

theorem arg_Gamma_zc {y : ℝ} (hy : 0 ≤ y) (h1 : -π < Sarg y) (h2 : Sarg y ≤ π) :
    Complex.arg (Complex.Gamma (zc y)) = Sarg y := by
  obtain ⟨q, hq, h⟩ := Gamma_polar hy
  rw [h, Complex.arg_real_mul _ hq, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩]


lemma arctan_concaveOn : ConcaveOn ℝ (Set.Ici 0) Real.arctan := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn
  rw [interior_Ici, Real.deriv_arctan]
  intro x hx w hw hxw
  have hx0 : 0 < x := hx
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma convex_term (L c : ℝ) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ici 0) (fun y => y * L - Real.arctan (y / c)) := by
  refine ⟨convex_Ici 0, fun x hx w hw a b ha hb hab => ?_⟩
  have hx' : x / c ∈ Set.Ici (0:ℝ) := div_nonneg hx hc.le
  have hw' : w / c ∈ Set.Ici (0:ℝ) := div_nonneg hw hc.le
  have h := arctan_concaveOn.2 hx' hw' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : (a * x + b * w) / c = a * (x / c) + b * (w / c) := by field_simp
  rw [e]
  have e2 : (a * x + b * w) * L = a * (x * L) + b * (w * L) := by ring
  rw [e2]
  nlinarith

theorem Sarg_convexOn : ConvexOn ℝ (Set.Ici 0) Sarg := by
  refine ⟨convex_Ici 0, fun x hx w hw a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := hx
  have hw0 : 0 ≤ w := hw
  have hm : 0 ≤ a • x + b • w := by simp only [smul_eq_mul]; positivity
  have h0 := (convex_term 0 (1/4 + ((0:ℕ):ℝ)) (by norm_num)).2 hx hw ha hb hab
  have hk : ∀ k, Fk (a • x + b • w) k ≤ a • Fk x k + b • Fk w k := fun k =>
    (convex_term (Real.log (1 + ((k:ℝ)+1)⁻¹)) (1/4 + ((k+1:ℕ):ℝ)) (by positivity)).2 hx hw ha hb hab
  have hsum : ∑' k, Fk (a • x + b • w) k ≤ a • ∑' k, Fk x k + b • ∑' k, Fk w k :=
    hasSum_le hk (summable_Fk hm).hasSum
      (((summable_Fk hx0).hasSum.const_smul a).add ((summable_Fk hw0).hasSum.const_smul b))
  have h0' : -αf (a • x + b • w) 0 ≤ a • (-αf x 0) + b • (-αf w 0) := by
    simp only [mul_zero, zero_sub, smul_eq_mul] at h0 ⊢
    exact h0
  unfold Sarg
  simp only [smul_eq_mul] at hsum h0' ⊢
  linarith

lemma Sarg_zero : Sarg 0 = 0 := by
  unfold Sarg Fk αf; simp

lemma Sarg_lower {y : ℝ} (hy : 0 ≤ y) : -αf y 0 - (2/7) * y ≤ Sarg y := by
  have hpart : ∀ n : ℕ, -(y/4) * (8/7 - 1/((n:ℝ)+7/8)) ≤ ∑ k ∈ Finset.range n, Fk y k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := Fk_lower hy n
      have e : -(y/4) * (8/7 - 1/(((n+1:ℕ):ℝ)+7/8)) =
          -(y/4) * (8/7 - 1/((n:ℝ)+7/8)) + -(y/4) * (1/((n:ℝ)+7/8) - 1/((n:ℝ)+15/8)) := by
        push_cast; ring_nf
      rw [e]; linarith
  have hT : -(2/7) * y ≤ ∑' k, Fk y k := by
    refine ge_of_tendsto' (summable_Fk hy).hasSum.tendsto_sum_nat (fun n => ?_)
    refine le_trans ?_ (hpart n)
    have : 0 ≤ 1/((n:ℝ)+7/8) := by positivity
    nlinarith
  unfold Sarg; linarith

lemma Fk_tail_term {y : ℝ} (hy : 0 ≤ y) {M : ℕ} (hM : 1 ≤ M) :
    Fk y M ≤ y^3 / (3 * ((M:ℝ) * ((M:ℝ)+1) * ((M:ℝ)+2))) := by
  have h1 := Fk_upper hy hM
  have hu : 0 ≤ y / ((M:ℝ)+5/4) := by positivity
  have h2 := G_le_cube hu
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h3 : (y / ((M:ℝ)+5/4))^3/3 ≤ y^3 / (3 * ((M:ℝ) * ((M:ℝ)+1) * ((M:ℝ)+2))) := by
    rw [div_pow, div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_pos (by linarith : (0:ℝ) < M) (by linarith : (0:ℝ) < M)]
  linarith

lemma tail_upper {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    ∑' k, Fk y (k + m) ≤ y^3 / (6 * ((m:ℝ) * ((m:ℝ)+1))) := by
  have hs : Summable (fun k => Fk y (k + m)) := (summable_nat_add_iff m).2 (summable_Fk hy)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, Fk y (k + m) ≤
      y^3/6 * (1/((m:ℝ)*((m:ℝ)+1)) - 1/(((n:ℝ)+m)*((n:ℝ)+m+1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := Fk_tail_term hy (show 1 ≤ n + m by omega)
      have e : y^3/6 * (1/((m:ℝ)*((m:ℝ)+1)) - 1/((((n+1:ℕ):ℝ)+m)*(((n+1:ℕ):ℝ)+m+1))) =
          y^3/6 * (1/((m:ℝ)*((m:ℝ)+1)) - 1/(((n:ℝ)+m)*((n:ℝ)+m+1))) +
          y^3 / (3 * ((((n+m:ℕ):ℝ)) * (((n+m:ℕ):ℝ)+1) * (((n+m:ℕ):ℝ)+2))) := by
        have : (0:ℝ) < (n:ℝ) + m := by positivity
        push_cast; field_simp; ring
      rw [e]; linarith
  refine le_of_tendsto' hs.hasSum.tendsto_sum_nat (fun n => (hpart n).trans ?_)
  have : 0 ≤ 1/(((n:ℝ)+m)*((n:ℝ)+m+1)) := by positivity
  have e : y^3 / (6 * ((m:ℝ) * ((m:ℝ)+1))) = y^3/6 * (1/((m:ℝ)*((m:ℝ)+1))) := by
    field_simp
  rw [e]
  have : 0 ≤ y^3/6 := by positivity
  nlinarith

lemma Sarg_split {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    Sarg y = -αf y 0 + (∑ k ∈ Finset.range m, Fk y k) + ∑' k, Fk y (k + m) := by
  unfold Sarg
  rw [← (summable_Fk hy).sum_add_tsum_nat_add m]
  ring


lemma log_pi_gt : 1.1 < Real.log π := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 : Real.exp (1.1) = Real.exp 1 * Real.exp 0.1 := by rw [← Real.exp_add]; norm_num
  have h2 : 0.9 ≤ Real.exp (-0.1) := by have := Real.add_one_le_exp (-0.1); linarith
  have h3 : Real.exp 0.1 * Real.exp (-0.1) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp 0.1 ≤ 1/0.9 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.exp_pos 0.1]
  have h5 := Real.exp_one_lt_d9
  have h6 := Real.pi_gt_d2
  rw [h1]
  have : Real.exp 1 * Real.exp 0.1 ≤ 2.7182818286 * (1/0.9) := by
    apply mul_le_mul h5.le h4 (Real.exp_pos _).le (by norm_num)
  linarith

lemma log_pi_lt : Real.log π < 1.25 := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have h1 : Real.exp (1.25) = Real.exp 1 * Real.exp 0.25 := by rw [← Real.exp_add]; norm_num
  have h2 : 1.25 ≤ Real.exp 0.25 := by have := Real.add_one_le_exp 0.25; linarith
  have h5 := Real.exp_one_gt_d9
  have h6 := Real.pi_lt_d2
  rw [h1]; nlinarith

lemma αf_zero (y : ℝ) : αf y 0 = Real.arctan (4 * y) := by
  unfold αf; congr 1; push_cast; ring

lemma Sarg_four_lt : Sarg 4 < 2.1 := by
  rw [Sarg_split (by norm_num) 4]
  have ht := tail_upper (y := 4) (by norm_num) (m := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hp1 := Real.pi_gt_d4
  have hpi := Real.pi_lt_d4
  -- αf 4 0 = arctan 16
  have a0 : π/2 - 1/16 ≤ αf 4 0 := by
    rw [αf_zero]; have := arctan_ge_pi_div_two_sub_inv (show (0:ℝ) < 4*4 by norm_num)
    norm_num at this ⊢; linarith
  -- F 0
  have f0 : Fk 4 0 ≤ 4 * 0.6931471808 - (π/2 - 1/3.2) := by
    unfold Fk; rw [αf_succ]
    have hl := Real.log_two_lt_d9
    have ha := arctan_ge_pi_div_two_sub_inv (show (0:ℝ) < 4 / (((0:ℕ):ℝ) + 5/4) by norm_num)
    have e : (1 + (((0:ℕ):ℝ)+1)⁻¹) = 2 := by norm_num
    rw [e]
    norm_num at ha ⊢; linarith
  have f1 : Fk 4 1 ≤ 16/9 - (π/2 - 9/16) := by
    have h := Fk_upper (y := 4) (by norm_num) (k := 1) (le_refl _)
    have ha := arctan_ge_pi_div_two_sub_inv (show (0:ℝ) < 4 / (((1:ℕ):ℝ) + 5/4) by norm_num)
    norm_num at h ha ⊢; linarith
  have f2 : Fk 4 2 ≤ 16/13 - (π/2 - 13/16) := by
    have h := Fk_upper (y := 4) (by norm_num) (k := 2) (by norm_num)
    have ha := arctan_ge_pi_div_two_sub_inv (show (0:ℝ) < 4 / (((2:ℕ):ℝ) + 5/4) by norm_num)
    norm_num at h ha ⊢; linarith
  have f3 : Fk 4 3 ≤ (16/17)^3/3 := by
    have h := Fk_upper (y := 4) (by norm_num) (k := 3) (by norm_num)
    have hg := G_le_cube (show (0:ℝ) ≤ 4 / (((3:ℕ):ℝ) + 5/4) by norm_num)
    norm_num at h hg ⊢; linarith
  norm_num at ht
  linarith

lemma Sarg_point3_le : Sarg 0.3 ≤ -0.89 := by
  rw [Sarg_split (by norm_num) 1]
  have ht := tail_upper (y := 0.3) (by norm_num) (m := 1) (le_refl _)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hp1 := Real.pi_gt_d4
  have a0 : π/4 + (1/11 - (1/11)^3/3) ≤ αf 0.3 0 := by
    rw [αf_zero]
    have hadd := Real.arctan_add (x := 1) (y := 1/11) (by norm_num)
    rw [Real.arctan_one] at hadd
    have hc := cubic_le_arctan (show (0:ℝ) ≤ 1/11 by norm_num)
    have e : (1 + 1/11 : ℝ) / (1 - 1 * (1/11)) = 4 * 0.3 := by norm_num
    rw [e] at hadd
    linarith
  have f0 : Fk 0.3 0 ≤ 0.3 * 0.6931471808 - (0.24 - 0.24^3/3) := by
    unfold Fk; rw [αf_succ]
    have hl := Real.log_two_lt_d9
    have hc := cubic_le_arctan (show (0:ℝ) ≤ 0.3 / (((0:ℕ):ℝ) + 5/4) by norm_num)
    have e : (1 + (((0:ℕ):ℝ)+1)⁻¹) = 2 := by norm_num
    rw [e]
    norm_num at hc ⊢; linarith
  norm_num at ht
  linarith

end Kerr.AlphaStarDerivation.ArgSeries
