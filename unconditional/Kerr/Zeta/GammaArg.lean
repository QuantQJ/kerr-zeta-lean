import Kerr.Zeta.ClassicalResults
import Kerr.Spectral.RiemannSiegelThetaRoot

/-! The continuous argument `Sarg` of `Γ(1/4 + i y)`: bounds, and the polar form of
`Γℝ(1/2 + i t)`. Extracted from `Kerr/Zeta/RiemannVonMangoldt.lean` (sections B and E). -/

noncomputable section
open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

namespace Kerr.RvM
open Kerr.ZetaBasic Kerr.ZetaClassical
open Kerr.AlphaStarDerivation.ArgSeries

/-! ### B. The continuous argument `Sarg` of `Γ(1/4 + i y)`: continuity and asymptotics -/

theorem continuousOn_Sarg_Icc (Y : ℝ) : ContinuousOn Sarg (Icc 0 Y) := by
  have hs : Summable (fun k : ℕ => (Y + Y ^ 3 / 3) * (1 / ((k : ℝ) + 1) ^ 2)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact (by simpa [Nat.cast_add, Nat.cast_one] using this : Summable
      (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)).mul_left _
  have hterm : ∀ k : ℕ, Continuous (fun y => Fk y k) := by
    intro k
    unfold Fk αf
    fun_prop
  have htsum : ContinuousOn (fun y => ∑' k, Fk y k) (Icc 0 Y) := by
    refine continuousOn_tsum (fun k => (hterm k).continuousOn) hs (fun k y hy => ?_)
    rw [Real.norm_eq_abs]
    refine (Fk_abs_le hy.1 k).trans ?_
    have := hy.1; have := hy.2
    gcongr
  have h0 : Continuous (fun y => -αf y 0) := by unfold αf; fun_prop
  exact h0.continuousOn.add htsum

theorem continuousAt_Sarg {y : ℝ} (hy : 0 < y) : ContinuousAt Sarg y :=
  (continuousOn_Sarg_Icc (y + 1)).continuousAt (Icc_mem_nhds hy (by linarith))

theorem continuousOn_Sarg : ContinuousOn Sarg (Ici 0) := by
  intro y hy
  refine ((continuousOn_Sarg_Icc (y + 1)) y ⟨hy, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio, by simp, fun x ⟨h1, h2⟩ => ⟨h2, h1.le⟩⟩

/-- Primitive of `u ↦ arctan (y/u)` on `u > 0`. -/
def arctanPrim (y u : ℝ) : ℝ := u * Real.arctan (y / u) + y / 2 * Real.log (u ^ 2 + y ^ 2)

theorem hasDerivAt_arctanPrim (y : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (arctanPrim y) (Real.arctan (y / u)) u := by
  have h1 : HasDerivAt (fun u => y / u) (-(y / u ^ 2)) u := by
    have := (hasDerivAt_inv hu.ne').const_mul y
    have e : (fun u : ℝ => y / u) = fun u => y * u⁻¹ := by funext v; rw [div_eq_mul_inv]
    have h : -(y / u ^ 2) = y * -(u ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
    rw [e, h]; exact this
  have h2 : HasDerivAt (fun v => Real.arctan (y / v)) (1 / (1 + (y / u) ^ 2) * -(y / u ^ 2)) u :=
    h1.arctan
  have h3 := (hasDerivAt_id' u).mul h2
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have h4 : HasDerivAt (fun u => u ^ 2 + y ^ 2) (2 * u) u := by
    have := (hasDerivAt_pow 2 u).add_const (y ^ 2)
    simpa using this
  have h5 := (h4.log hpos.ne').const_mul (y / 2)
  have h6 := h3.add h5
  have key : HasDerivAt (fun v => v * Real.arctan (y / v) + y / 2 * Real.log (v ^ 2 + y ^ 2))
      (Real.arctan (y / u)) u := by
    have hu2 : u ^ 2 + y ^ 2 ≠ 0 := hpos.ne'
    have hu0 : u ≠ 0 := hu.ne'
    have h : Real.arctan (y / u) = 1 * Real.arctan (y / u) +
        u * (1 / (1 + (y / u) ^ 2) * -(y / u ^ 2)) + y / 2 * (2 * u / (u ^ 2 + y ^ 2)) := by
      have e1 : 1 + (y / u) ^ 2 = (u ^ 2 + y ^ 2) / u ^ 2 := by field_simp
      rw [e1]
      field_simp
      ring
    rw [h]; exact h6
  exact key

theorem integral_arctan_div {y a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.arctan (y / u) = arctanPrim y b - arctanPrim y a := by
  apply integral_eq_sub_of_hasDerivAt_of_le hab
  · intro u hu
    exact (hasDerivAt_arctanPrim y (ha.trans_le hu.1)).continuousAt.continuousWithinAt
  · intro u hu
    exact hasDerivAt_arctanPrim y (ha.trans hu.1)
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hab] at hu
    have : 0 < u := ha.trans_le hu.1
    exact (Real.continuous_arctan.continuousAt.comp
      (continuousAt_const.div continuousAt_id this.ne')).continuousWithinAt

theorem arctan_div_antitoneOn {y : ℝ} (hy : 0 ≤ y) :
    AntitoneOn (fun u => Real.arctan (y / u)) (Ioi 0) := by
  intro u hu v hv huv
  apply Real.arctan_strictMono.monotone
  exact div_le_div_of_nonneg_left hy hu huv

/-- Partial sums of `Sarg`. -/
theorem Sarg_partial (y : ℝ) (n : ℕ) :
    -αf y 0 + ∑ k ∈ Finset.range n, Fk y k =
      y * Real.log ((n : ℝ) + 1) - ∑ j ∈ Finset.range (n + 1), αf y j := by
  have := A_identity y n
  rw [Finset.sum_range_succ (fun j => αf y j) (n + 1)] at this
  linarith

theorem sum_αf_bounds {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    arctanPrim y ((n : ℝ) + 5 / 4) - arctanPrim y (1 / 4) ≤ ∑ j ∈ Finset.range (n + 1), αf y j ∧
    ∑ j ∈ Finset.range (n + 1), αf y j ≤
      π / 2 + (arctanPrim y ((n : ℝ) + 5 / 4) - arctanPrim y (1 / 4)) := by
  have hanti : AntitoneOn (fun u => Real.arctan (y / u)) (Icc (1 / 4) (1 / 4 + ((n + 1 : ℕ) : ℝ))) :=
    (arctan_div_antitoneOn hy).mono (fun u hu => lt_of_lt_of_le (by norm_num) hu.1)
  have hI : ∫ u in (1 / 4 : ℝ)..(1 / 4 + ((n + 1 : ℕ) : ℝ)), Real.arctan (y / u) =
      arctanPrim y ((n : ℝ) + 5 / 4) - arctanPrim y (1 / 4) := by
    rw [integral_arctan_div (by norm_num)
      (by have : (0:ℝ) ≤ ((n+1 : ℕ):ℝ) := Nat.cast_nonneg _; linarith)]
    congr 2; push_cast; ring
  have hαf : ∀ j : ℕ, αf y j = Real.arctan (y / (1 / 4 + (j : ℝ))) := fun j => rfl
  constructor
  · have := hanti.integral_le_sum
    rw [hI] at this
    refine this.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun j _ => (hαf j).symm)
  · have h2 := hanti.sum_le_integral
    rw [hI] at h2
    rw [Finset.sum_range_succ']
    have hnn : 0 ≤ αf y n.succ := by
      rw [hαf]; exact Real.arctan_nonneg.mpr (by positivity)
    have h0 : αf y 0 ≤ π / 2 := (Real.arctan_lt_pi_div_two _).le
    have hsum : ∑ i ∈ Finset.range n, αf y (i + 1) ≤
        ∑ i ∈ Finset.range (n + 1), Real.arctan (y / (1 / 4 + ((i + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_range_succ]
      have : 0 ≤ Real.arctan (y / (1 / 4 + ((n + 1 : ℕ) : ℝ))) :=
        Real.arctan_nonneg.mpr (by positivity)
      have e : ∑ i ∈ Finset.range n, αf y (i + 1) =
          ∑ i ∈ Finset.range n, Real.arctan (y / (1 / 4 + ((i + 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl (fun i _ => hαf (i + 1))
      linarith
    linarith

/-- The error sequence `D_n → 0`. -/
theorem tendsto_Sarg_err {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => y * Real.log ((n : ℝ) + 1) - arctanPrim y ((n : ℝ) + 5 / 4) + y)
      atTop (𝓝 0) := by
  -- rewrite: `y log(n+1) - b arctan(y/b) - (y/2) log(b²+y²) + y`
  have hb : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 5 / 4 := fun n => by positivity
  -- first part: `y - b arctan (y/b) → 0`
  have h1 : Tendsto (fun n : ℕ => y - ((n : ℝ) + 5 / 4) * Real.arctan (y / ((n : ℝ) + 5 / 4)))
      atTop (𝓝 0) := by
    have hup : ∀ n : ℕ, y - ((n : ℝ) + 5 / 4) * Real.arctan (y / ((n : ℝ) + 5 / 4)) ≤
        y ^ 3 / 3 * (1 / ((n : ℝ) + 5 / 4) ^ 2) := by
      intro n
      have := cubic_le_arctan (show 0 ≤ y / ((n : ℝ) + 5 / 4) by have := hb n; positivity)
      have hbn := hb n
      have e : ((n : ℝ) + 5 / 4) * (y / ((n : ℝ) + 5 / 4) - (y / ((n : ℝ) + 5 / 4)) ^ 3 / 3) =
          y - y ^ 3 / 3 * (1 / ((n : ℝ) + 5 / 4) ^ 2) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this hbn.le]
    have hlo : ∀ n : ℕ, 0 ≤ y - ((n : ℝ) + 5 / 4) * Real.arctan (y / ((n : ℝ) + 5 / 4)) := by
      intro n
      have := arctan_le_self_of_nonneg (show 0 ≤ y / ((n : ℝ) + 5 / 4) by have := hb n; positivity)
      have hbn := hb n
      have e : ((n : ℝ) + 5 / 4) * (y / ((n : ℝ) + 5 / 4)) = y := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this hbn.le]
    have hlim : Tendsto (fun n : ℕ => y ^ 3 / 3 * (1 / ((n : ℝ) + 5 / 4) ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => ((n : ℝ) + 5 / 4) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (this.inv_tendsto_atTop.const_mul (y ^ 3 / 3))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlo hup
  -- second part: `y (log(n+1) - (1/2) log(b² + y²)) → 0`
  have h2 : Tendsto (fun n : ℕ => y * Real.log ((n : ℝ) + 1) -
      y / 2 * Real.log (((n : ℝ) + 5 / 4) ^ 2 + y ^ 2)) atTop (𝓝 0) := by
    have e : ∀ n : ℕ, y * Real.log ((n : ℝ) + 1) - y / 2 * Real.log (((n : ℝ) + 5 / 4) ^ 2 + y ^ 2)
        = -(y / 2) * Real.log ((1 + (1 / ((n : ℝ) + 1)) / 4) ^ 2 + y ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h3 : ((n : ℝ) + 5 / 4) ^ 2 + y ^ 2 = ((n : ℝ) + 1) ^ 2 *
          ((1 + (1 / ((n : ℝ) + 1)) / 4) ^ 2 + y ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) := by
        field_simp; ring
      rw [h3, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    simp_rw [e]
    have hx : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : ContinuousAt (fun x : ℝ => -(y / 2) * Real.log ((1 + x / 4) ^ 2 + y ^ 2 * x ^ 2)) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      norm_num
    have h0 : (-(y / 2) * Real.log ((1 + (0:ℝ) / 4) ^ 2 + y ^ 2 * (0:ℝ) ^ 2)) = 0 := by simp
    have := hc.tendsto.comp hx
    rw [h0] at this
    exact this
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr (fun n => ?_)
  unfold arctanPrim
  ring

/-- **Stirling-type bound for the argument of `Γ(1/4 + iy)`**:
`y log y − y − π/2 ≤ Sarg y ≤ y log y − y + π/8 + 1/(32 y)` for `y > 0`. -/
theorem Sarg_bounds {y : ℝ} (hy : 0 < y) :
    y * Real.log y - y - π / 2 ≤ Sarg y ∧ Sarg y ≤ y * Real.log y - y + π / 8 + 1 / (32 * y) := by
  set c := -y + arctanPrim y (1 / 4)
  have hP : Tendsto (fun n : ℕ => -αf y 0 + ∑ k ∈ Finset.range n, Fk y k) atTop (𝓝 (Sarg y)) :=
    ((summable_Fk hy.le).hasSum.tendsto_sum_nat).const_add (-αf y 0)
  have hD := tendsto_Sarg_err hy.le
  have hPD := hP.sub hD
  rw [sub_zero] at hPD
  have hb : ∀ n : ℕ, c - π / 2 ≤ (-αf y 0 + ∑ k ∈ Finset.range n, Fk y k) -
      (y * Real.log ((n : ℝ) + 1) - arctanPrim y ((n : ℝ) + 5 / 4) + y) ∧
      (-αf y 0 + ∑ k ∈ Finset.range n, Fk y k) -
      (y * Real.log ((n : ℝ) + 1) - arctanPrim y ((n : ℝ) + 5 / 4) + y) ≤ c := by
    intro n
    rw [Sarg_partial]
    obtain ⟨h1, h2⟩ := sum_αf_bounds hy.le n
    constructor <;> simp only [c] <;> linarith
  have hlo : c - π / 2 ≤ Sarg y := ge_of_tendsto' hPD (fun n => (hb n).1)
  have hhi : Sarg y ≤ c := le_of_tendsto' hPD (fun n => (hb n).2)
  -- evaluate `arctanPrim y (1/4)`
  have hG : arctanPrim y (1 / 4) = 1 / 4 * Real.arctan (4 * y) +
      (y * Real.log y + y / 2 * Real.log (1 + 1 / (16 * y ^ 2))) := by
    unfold arctanPrim
    have e1 : y / (1 / 4) = 4 * y := by ring
    have e2 : (1 / 4 : ℝ) ^ 2 + y ^ 2 = y ^ 2 * (1 + 1 / (16 * y ^ 2)) := by field_simp; ring
    rw [e1, e2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hat0 : 0 ≤ Real.arctan (4 * y) := Real.arctan_nonneg.mpr (by positivity)
  have hat1 : Real.arctan (4 * y) ≤ π / 2 := (Real.arctan_lt_pi_div_two _).le
  have hl0 : 0 ≤ Real.log (1 + 1 / (16 * y ^ 2)) := Real.log_nonneg (by
    have : 0 ≤ 1 / (16 * y ^ 2) := by positivity
    linarith)
  have hl1 : Real.log (1 + 1 / (16 * y ^ 2)) ≤ 1 / (16 * y ^ 2) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (16 * y ^ 2) by positivity)
    linarith
  have hl2 : y / 2 * Real.log (1 + 1 / (16 * y ^ 2)) ≤ 1 / (32 * y) := by
    have := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ y / 2 by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hl3 : 0 ≤ y / 2 * Real.log (1 + 1 / (16 * y ^ 2)) := by positivity
  simp only [c] at hlo hhi
  rw [hG] at hlo hhi
  constructor <;> nlinarith [Real.pi_pos]

/-- `|Sarg y − (y log y − y)| ≤ 2` for `y ≥ 1`. -/
theorem abs_Sarg_sub_le {y : ℝ} (hy : 1 ≤ y) : |Sarg y - (y * Real.log y - y)| ≤ 2 := by
  obtain ⟨h1, h2⟩ := Sarg_bounds (by linarith : (0 : ℝ) < y)
  have hpi := Real.pi_lt_d2
  have : 1 / (32 * y) ≤ 1 / 32 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]




/-- Polar form of `Γℝ(1/2 + i t)` with the continuous argument `Sarg(t/2) − (t/2) log π`. -/
theorem Gammaℝ_polar {t : ℝ} (ht : 0 ≤ t) : ∃ q : ℝ, 0 < q ∧
    Gammaℝ (1 / 2 + t * I) = q * exp (((Sarg (t / 2) - t / 2 * Real.log π : ℝ) : ℂ) * I) := by
  obtain ⟨q, hq, hG⟩ := Gamma_polar (y := t / 2) (by linarith)
  refine ⟨Real.exp (-(Real.log π) / 4) * q, by positivity, ?_⟩
  have hs : (1 / 2 + t * I) / 2 = zc (t / 2) := by
    unfold zc; apply Complex.ext <;> simp; ring
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Gammaℝ_def, cpow_def_of_ne_zero hpi, ← Complex.ofReal_log Real.pi_pos.le, neg_div, hs, hG]
  rw [show ((Real.exp (-(Real.log π) / 4) * q : ℝ) : ℂ) =
    Complex.exp ((-(Real.log π) / 4 : ℝ)) * q by push_cast [Complex.ofReal_exp]; ring]
  rw [show ∀ a b : ℂ, exp a * ((q : ℂ) * exp b) = (q : ℂ) * exp (a + b) from
    fun a b => by rw [Complex.exp_add]; ring]
  rw [show ∀ a b : ℂ, exp a * (q : ℂ) * exp b = (q : ℂ) * exp (a + b) from
    fun a b => by rw [Complex.exp_add]; ring]
  congr 2
  unfold zc
  push_cast
  ring

end Kerr.RvM
