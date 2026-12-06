import Kerr.Zeta.ClassicalResults
import Mathlib

/-!
# Hadamard factorization of `ξ` (target `Hadamard_statement`)

Main result: `Kerr.ZetaClassical.hadamard_xi : Hadamard_statement`, i.e. there are `A B : ℂ`
with, for every `s`, the product over `ZeroIndex` (nontrivial zeros of `ζ`, each repeated
`zeroMultiplicity` times) multipliable and
`xiEntire s = exp (A + B s) * ∏' ρ, (1 − s/ρ) exp (s/ρ)`.

The target is stated in `Kerr.Zeta.ClassicalResults` (unchanged here). It is true as written:
`xiEntire s = s(s−1)Λ₀(s) + 1 = s(s−1) Γℝ(s) ζ(s)` (`xiEntire_eq_mul`), i.e. twice Riemann's
`ξ(s) = ½ s(s−1) π^{−s/2} Γ(s/2) ζ(s)`; its zeros are exactly the nontrivial zeros of `ζ`
(`xiEntire_eq_zero_iff`), with the same orders (`analyticOrderAt_xiEntire`).

## Route (as carried out)

General part (namespace `Kerr.Hadamard`), for an entire `f` with `f 0 ≠ 0`,
`‖f z‖ ≤ exp (C (1 + ‖z‖)^α)` for some `α < 2`, and a family `ρ : ι → ℂ` listing the zeros of
`f` with multiplicity (`{i | ρ i = z}.encard = analyticOrderAt f z`):
1. **Zero count** (`card_le_of_growth`, `exists_card_le`): Jensen's inequality
   (Mathlib `AnalyticOnNhd.sum_divisor_le`) on the discs of radius `r`, `2r` gives
   `n(r) ≤ K (1 + r)^α`.
2. **Convergence** (`summable_inv_sq`): dyadic shells give `∑ ‖ρ‖⁻² < ∞` (uses `α < 2`).
3. **Canonical product** (`multipliable_E1`, `hasProdLocallyUniformlyOn_E1`,
   `differentiable_canonicalProduct`, `canonicalProduct_ne_zero`): `‖(1−z)eᶻ − 1‖ ≤ 3‖z‖²`
   (`norm_E1_sub_one_le`) and Mathlib's uniform-product criteria; its second logarithmic
   derivative is `−∑ (z − ρ)⁻²` (`deriv_logDeriv_canonicalProduct`).
4. **Second logarithmic derivative of `f`** (`deriv_logDeriv_eq_neg_tsum`), by Landau's
   argument: on a disc of radius `R` with no zeros on its boundary, divide `f` by the finite
   Blaschke product of its zeros (Mathlib's extended canonical decomposition
   `MeromorphicOn.exists_ecanonicalDecomp`); the quotient `g` has `|g| = |f|` on the circle,
   so by the maximum principle `Re log g ≤ C (1+R)^α`; Borel–Carathéodory (Mathlib
   `Complex.borelCaratheodory`) and two Cauchy estimates give `|(log g)''(z₀)| = O((1+R)^α/R²)`
   (`norm_deriv_deriv_le_of_re_le`, `deriv_logDeriv_sub_blaschke_le`). Letting `R → ∞` (the
   Blaschke correction terms are `≤ 2 n(R)/R²`) yields `(f'/f)' = −∑ (z − ρ)⁻²`.
5. **Conclusion** (`hadamard_of_growth`): on the zero-free set `U = {f ≠ 0}` (open, connected
   and dense: complement of a countable set) `f'/f − P'/P` has zero derivative, hence equals a
   constant `B`; so `f = c · e^{Bz} · P` on `U` (`logDeriv_eqOn_iff`), and on `ℂ` by density and
   continuity; `c = e^A`.

`ξ` part (namespace `Kerr.ZetaClassical`):
* growth (`norm_xiEntire_le`): `‖xiEntire s‖ ≤ exp (C (1 + ‖s‖)^{3/2})`, from the Mellin
  representation `Λ₀ = mellin f_modif` of Mathlib's `hurwitzEvenFEPair 0`: on `Re s ≥ 1/2`
  the Mellin integral is bounded by `J₀ + M ⌈σ⌉! (2/p)^{⌈σ⌉+1}` (`norm_mellin_le_of_decay`,
  with the exponential decay `f_modif_decay` of the theta kernel), and `Re s < 1/2` follows from
  `xiEntire (1 − s) = xiEntire s`;
* zeros and multiplicities (`xiEntire_eq_zero_iff`, `analyticOrderAt_xiEntire`,
  `encard_zeroIndex_fiber`).

-/

noncomputable section
open Complex Filter Topology Metric Set MeasureTheory
open scoped ComplexConjugate Real Nat
open HurwitzZeta

set_option autoImplicit false

namespace Kerr.Hadamard

section Product

/-- `‖(1 − z)eᶻ − 1‖ ≤ 3‖z‖²` for `‖z‖ ≤ 1`. -/
theorem norm_E1_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * exp z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have h := norm_exp_sub_one_sub_id_le hz
  have e : (1 - z) * exp z - 1 = (1 - z) * (exp z - 1 - z) - z ^ 2 := by ring
  have h1 : ‖1 - z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [e]
  have h2 : ‖(1 - z) * (exp z - 1 - z) - z ^ 2‖ ≤ ‖1 - z‖ * ‖exp z - 1 - z‖ + ‖z‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_pow]
  have h3 : ‖1 - z‖ * ‖exp z - 1 - z‖ ≤ 2 * ‖z‖ ^ 2 :=
    mul_le_mul h1 h (norm_nonneg _) (by norm_num)
  linarith

theorem hasDerivAt_E1 (a z : ℂ) :
    HasDerivAt (fun w => (1 - w / a) * exp (w / a))
      (-(z / a ^ 2) * exp (z / a)) z := by
  have h1 : HasDerivAt (fun w => w / a) (1 / a) z := (hasDerivAt_id z).div_const a
  have h2 : HasDerivAt (fun w => (1 - w / a) * exp (w / a))
      ((0 - 1 / a) * exp (z / a) + (1 - z / a) * (exp (z / a) * (1 / a))) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub h1).mul h1.cexp
  convert h2 using 1
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp; ring

theorem logDeriv_E1 {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w => (1 - w / a) * exp (w / a)) z = 1 / (z - a) + 1 / a := by
  rw [logDeriv_apply, (hasDerivAt_E1 a z).deriv]
  have h1 : z - a ≠ 0 := sub_ne_zero.mpr hz
  have h2 : a - z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp
  ring

variable {ι : Type*} {ρ : ι → ℂ}

/-- Cofinitely many `ρ i` lie outside any disc. -/
theorem eventually_lt_norm (hρ0 : ∀ i, ρ i ≠ 0) (hsum : Summable fun i => ‖ρ i‖⁻¹ ^ 2) (r : ℝ) :
    ∀ᶠ i in cofinite, r < ‖ρ i‖ := by
  have hr : (0 : ℝ) < (max r 1)⁻¹ ^ 2 := by positivity
  filter_upwards [hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hr)] with i hi
  have h1 : 0 < max r 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  by_contra hle
  push Not at hle
  have hpos : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ0 i)
  have : (max r 1)⁻¹ ≤ ‖ρ i‖⁻¹ := by
    rw [inv_le_inv₀ h1 hpos]; exact hle.trans (le_max_left _ _)
  have := pow_le_pow_left₀ (by positivity) this 2
  linarith

theorem finite_norm_le (hρ0 : ∀ i, ρ i ≠ 0) (hsum : Summable fun i => ‖ρ i‖⁻¹ ^ 2) (r : ℝ) :
    {i | ‖ρ i‖ ≤ r}.Finite := by
  have := eventually_lt_norm hρ0 hsum r
  rw [Filter.eventually_cofinite] at this
  simpa using this

/-- Separation of a point from the zero set. -/
theorem exists_sep (hρ0 : ∀ i, ρ i ≠ 0) (hsum : Summable fun i => ‖ρ i‖⁻¹ ^ 2) {z : ℂ} (hz : ∀ i, ρ i ≠ z) :
    ∃ δ > 0, ∀ i, δ ≤ ‖z - ρ i‖ := by
  have hT := finite_norm_le hρ0 hsum (‖z‖ + 1)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ {i | ‖ρ i‖ ≤ ‖z‖ + 1}, δ ≤ ‖z - ρ i‖ := by
    rw [Filter.eventually_all_finite hT]
    intro i _
    have hpos : 0 < ‖z - ρ i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz i).symm)
    exact nhdsWithin_le_nhds (eventually_le_nhds hpos)
  obtain ⟨δ, hδ, hδ1⟩ := ((hev.and self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (eventually_le_nhds one_pos))).exists
  refine ⟨δ, hδ.2, fun i => ?_⟩
  by_cases hi : ‖ρ i‖ ≤ ‖z‖ + 1
  · exact hδ.1 i hi
  · push Not at hi
    have : ‖ρ i‖ - ‖z‖ ≤ ‖z - ρ i‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith

variable (hρ0 : ∀ i, ρ i ≠ 0) (hsum : Summable fun i => ‖ρ i‖⁻¹ ^ 2)
include hρ0 hsum

/-- Uniform bound for the factors on a disc. -/
theorem eventually_norm_E1_sub_one_le (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ i in cofinite, ∀ z ∈ closedBall (0 : ℂ) r,
      ‖(1 - z / ρ i) * exp (z / ρ i) - 1‖ ≤ 3 * r ^ 2 * ‖ρ i‖⁻¹ ^ 2 := by
  filter_upwards [eventually_lt_norm hρ0 hsum r] with i hi z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have hpos : 0 < ‖ρ i‖ := lt_of_le_of_lt hr hi
  have hq : ‖z / ρ i‖ ≤ 1 := by
    rw [norm_div, div_le_one hpos]; linarith
  refine (norm_E1_sub_one_le hq).trans ?_
  rw [norm_div, div_eq_mul_inv, mul_pow, ← mul_assoc]
  gcongr

theorem multipliable_E1 (z : ℂ) :
    Multipliable fun i => (1 - z / ρ i) * exp (z / ρ i) := by
  have hm : Multipliable fun i => 1 + ((1 - z / ρ i) * exp (z / ρ i) - 1) := by
    apply multipliable_one_add_of_summable
    refine Summable.of_norm_bounded_eventually (hsum.mul_left (3 * ‖z‖ ^ 2)) ?_
    filter_upwards [eventually_norm_E1_sub_one_le hρ0 hsum ‖z‖ (norm_nonneg z)] with i hi
    rw [norm_norm]
    exact hi z (by simp)
  simpa using hm

theorem hasProdUniformlyOn_E1 {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z => (1 - z / ρ i) * exp (z / ρ i))
      (fun z => ∏' i, (1 - z / ρ i) * exp (z / ρ i)) K := by
  obtain ⟨r, hr0, hKr⟩ : ∃ r, 0 ≤ r ∧ K ⊆ closedBall 0 r := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max r 0, le_max_right _ _, hr.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have := Summable.hasProdUniformlyOn_one_add (f := fun i z => (1 - z / ρ i) * exp (z / ρ i) - 1)
    hK (hsum.mul_left (3 * r ^ 2)) ?_ ?_
  · simpa using this
  · filter_upwards [eventually_norm_E1_sub_one_le hρ0 hsum r hr0] with i hi z hz
    exact hi z (hKr hz)
  · intro i
    fun_prop

theorem hasProdLocallyUniformlyOn_E1 :
    HasProdLocallyUniformlyOn (fun i z => (1 - z / ρ i) * exp (z / ρ i))
      (fun z => ∏' i, (1 - z / ρ i) * exp (z / ρ i)) univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    fun _ _ hK => hasProdUniformlyOn_E1 hρ0 hsum hK

theorem differentiable_canonicalProduct :
    Differentiable ℂ fun z => ∏' i, (1 - z / ρ i) * exp (z / ρ i) := by
  rw [← differentiableOn_univ]
  refine (hasProdLocallyUniformlyOn_E1 hρ0 hsum).differentiableOn ?_ isOpen_univ
  filter_upwards with s
  intro z _
  refine DifferentiableAt.differentiableWithinAt ?_
  fun_prop

theorem canonicalProduct_ne_zero {z : ℂ} (hz : ∀ i, ρ i ≠ z) :
    ∏' i, (1 - z / ρ i) * exp (z / ρ i) ≠ 0 := by
  have hne : ∀ i, (1 - z / ρ i) * exp (z / ρ i) ≠ 0 := by
    intro i
    refine mul_ne_zero ?_ (exp_ne_zero _)
    intro h
    have h0 : ρ i ≠ 0 := hρ0 i
    rw [sub_eq_zero, eq_div_iff h0, one_mul] at h
    exact hz i h
  have hs : Summable fun i => log ((1 - z / ρ i) * exp (z / ρ i)) := by
    have := Complex.summable_log_one_add_of_summable
      (f := fun i => (1 - z / ρ i) * exp (z / ρ i) - 1) ?_
    · simpa using this
    refine Summable.of_norm_bounded_eventually (hsum.mul_left (3 * ‖z‖ ^ 2)) ?_
    filter_upwards [eventually_norm_E1_sub_one_le hρ0 hsum ‖z‖ (norm_nonneg z)] with i hi
    exact hi z (by simp)
  rw [← cexp_tsum_eq_tprod hne hs]
  exact exp_ne_zero _


theorem logDeriv_canonicalProduct {z : ℂ} (hz : ∀ i, ρ i ≠ z) :
    logDeriv (fun w => ∏' i, (1 - w / ρ i) * exp (w / ρ i)) z =
      ∑' i, (1 / (z - ρ i) + 1 / ρ i) := by
  have hne : ∀ i, (1 - z / ρ i) * exp (z / ρ i) ≠ 0 := by
    intro i
    refine mul_ne_zero ?_ (exp_ne_zero _)
    intro h
    rw [sub_eq_zero, eq_div_iff (hρ0 i), one_mul] at h
    exact hz i h
  have hsl : Summable fun i => logDeriv (fun w => (1 - w / ρ i) * exp (w / ρ i)) z := by
    refine Summable.of_norm_bounded_eventually (hsum.mul_left (2 * ‖z‖)) ?_
    filter_upwards [eventually_lt_norm hρ0 hsum (2 * ‖z‖)] with i hi
    rw [logDeriv_E1 (hρ0 i) (hz i).symm]
    have hpos : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ0 i)
    have hzi : z - ρ i ≠ 0 := sub_ne_zero.mpr (hz i).symm
    have h0 := hρ0 i
    have e : 1 / (z - ρ i) + 1 / ρ i = z / (ρ i * (z - ρ i)) := by
      field_simp; ring
    have hlow : ‖ρ i‖ / 2 ≤ ‖z - ρ i‖ := by
      rw [norm_sub_rev]; linarith [norm_sub_norm_le (ρ i) z]
    rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
    calc ‖z‖ = 2 * ‖z‖ * ‖ρ i‖⁻¹ ^ 2 * (‖ρ i‖ * (‖ρ i‖ / 2)) := by
          field_simp
      _ ≤ 2 * ‖z‖ * ‖ρ i‖⁻¹ ^ 2 * (‖ρ i‖ * ‖z - ρ i‖) := by gcongr
  have := logDeriv_tprod_eq_tsum (s := univ) isOpen_univ (mem_univ z) hne
    (fun i => by intro w _; refine DifferentiableAt.differentiableWithinAt ?_; fun_prop)
    hsl ⟨_, hasProdLocallyUniformlyOn_E1 hρ0 hsum⟩ (canonicalProduct_ne_zero hρ0 hsum hz)
  rw [this]
  exact tsum_congr fun i => logDeriv_E1 (hρ0 i) (hz i).symm

theorem summable_inv_sub_sq {z : ℂ} :
    Summable fun i => ‖1 / (z - ρ i) ^ 2‖ := by
  refine Summable.of_norm_bounded_eventually (hsum.mul_left 4) ?_
  filter_upwards [eventually_lt_norm hρ0 hsum (2 * ‖z‖)] with i hi
  have hpos : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ0 i)
  have hlow : ‖ρ i‖ / 2 ≤ ‖z - ρ i‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le (ρ i) z]
  have hp2 : 0 < ‖z - ρ i‖ ^ 2 := pow_pos (lt_of_lt_of_le (by positivity) hlow) 2
  rw [norm_norm, norm_div, norm_one, norm_pow, div_le_iff₀ hp2]
  calc (1 : ℝ) = 4 * ‖ρ i‖⁻¹ ^ 2 * (‖ρ i‖ / 2) ^ 2 := by field_simp; ring
    _ ≤ 4 * ‖ρ i‖⁻¹ ^ 2 * ‖z - ρ i‖ ^ 2 := by gcongr

theorem deriv_logDeriv_canonicalProduct {z : ℂ} (hz : ∀ i, ρ i ≠ z) :
    deriv (logDeriv (fun w => ∏' i, (1 - w / ρ i) * exp (w / ρ i))) z =
      -∑' i, 1 / (z - ρ i) ^ 2 := by
  obtain ⟨δ, hδ, hsep⟩ := exists_sep hρ0 hsum hz
  set U := ball z (δ / 2) with hU
  have hzU : z ∈ U := mem_ball_self (by positivity)
  have hUsep : ∀ w ∈ U, ∀ i, δ / 2 ≤ ‖w - ρ i‖ := by
    intro w hw i
    rw [mem_ball, dist_eq_norm] at hw
    have := hsep i
    have h2 : ‖z - ρ i‖ ≤ ‖w - ρ i‖ + ‖w - z‖ := by
      calc ‖z - ρ i‖ = ‖(w - ρ i) - (w - z)‖ := by ring_nf
        _ ≤ ‖w - ρ i‖ + ‖w - z‖ := norm_sub_le _ _
    linarith
  have hUne : ∀ w ∈ U, ∀ i, ρ i ≠ w := by
    intro w hw i h
    have := hUsep w hw i
    rw [h, sub_self, norm_zero] at this
    linarith
  -- eventual equality with the series
  have hev : logDeriv (fun w => ∏' i, (1 - w / ρ i) * exp (w / ρ i)) =ᶠ[𝓝 z]
      fun w => ∑' i, (1 / (w - ρ i) + 1 / ρ i) := by
    filter_upwards [isOpen_ball.mem_nhds hzU] with w hw
    exact logDeriv_canonicalProduct hρ0 hsum (hUne w hw)
  rw [hev.deriv_eq]
  -- termwise differentiation
  set a := ‖z‖ + δ
  have ha : 0 < a := by positivity
  set K := 2 * a + 4 * a ^ 2 / δ
  have hbound : ∀ i, ∀ w ∈ U, ‖1 / (w - ρ i) + 1 / ρ i‖ ≤ K * ‖ρ i‖⁻¹ ^ 2 := by
    intro i w hw
    have hwa : ‖w‖ ≤ a := by
      rw [mem_ball, dist_eq_norm] at hw
      linarith [norm_sub_norm_le w z]
    have hpos : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ0 i)
    have hwi : w - ρ i ≠ 0 := sub_ne_zero.mpr (hUne w hw i).symm
    have hsepw := hUsep w hw i
    have h0 := hρ0 i
    have e : 1 / (w - ρ i) + 1 / ρ i = w / (ρ i * (w - ρ i)) := by
      field_simp; ring
    rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity), inv_pow]
    by_cases hbig : 2 * a ≤ ‖ρ i‖
    · have hlow : ‖ρ i‖ / 2 ≤ ‖w - ρ i‖ := by
        rw [norm_sub_rev]; linarith [norm_sub_norm_le (ρ i) w]
      calc ‖w‖ ≤ a := hwa
        _ = 2 * a * (‖ρ i‖ ^ 2)⁻¹ * (‖ρ i‖ * (‖ρ i‖ / 2)) := by field_simp
        _ ≤ K * (‖ρ i‖ ^ 2)⁻¹ * (‖ρ i‖ * ‖w - ρ i‖) := by
          gcongr
          have : 0 ≤ 4 * a ^ 2 / δ := by positivity
          linarith
    · push Not at hbig
      calc ‖w‖ ≤ a := hwa
        _ = 4 * a ^ 2 / δ * (‖ρ i‖ ^ 2)⁻¹ * (‖ρ i‖ * (δ / 2)) * (‖ρ i‖ / (2 * a)) := by
          field_simp; norm_num
        _ ≤ 4 * a ^ 2 / δ * (‖ρ i‖ ^ 2)⁻¹ * (‖ρ i‖ * ‖w - ρ i‖) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact hbig.le
        _ ≤ K * (‖ρ i‖ ^ 2)⁻¹ * (‖ρ i‖ * ‖w - ρ i‖) := by
          rw [mul_one]
          gcongr
          linarith
  have hd : ∀ i, DifferentiableOn ℂ (fun w => 1 / (w - ρ i) + 1 / ρ i) U := by
    intro i w hw
    have : w - ρ i ≠ 0 := sub_ne_zero.mpr (hUne w hw i).symm
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop (disch := assumption)
  have hs := hasSum_deriv_of_summable_norm (hsum.mul_left K) hd isOpen_ball hbound hzU
  rw [← hs.tsum_eq, ← tsum_neg]
  refine tsum_congr fun i => ?_
  have hzi : z - ρ i ≠ 0 := sub_ne_zero.mpr (hz i).symm
  have h1 : HasDerivAt (fun w => 1 / (w - ρ i) + 1 / ρ i) (-(1 : ℂ) / (z - ρ i) ^ 2) z := by
    have := ((hasDerivAt_id z).sub_const (ρ i)).inv hzi
    simp only [id, one_div] at this ⊢
    convert this.add_const ((ρ i)⁻¹) using 1
  rw [h1.deriv]
  ring

end Product

section ZeroCount

variable {f : ℂ → ℂ} {ι : Type*} {ρ : ι → ℂ}

section Zeros

variable (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
  (hρ : ∀ z, {i | ρ i = z}.encard = analyticOrderAt f z)
include hf hf0 hρ

omit hρ in
theorem analyticOrderAt_ne_top (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z (fun w => hf.analyticAt w)]
  intro h
  exact hf0 (by rw [h]; rfl)

theorem fiber_finite (z : ℂ) : {i | ρ i = z}.Finite := by
  rw [← Set.encard_ne_top_iff, hρ z]
  exact analyticOrderAt_ne_top hf hf0 z

theorem fiber_ncard (z : ℂ) : ({i | ρ i = z}.ncard : ℕ∞) = analyticOrderAt f z := by
  rw [(fiber_finite hf hf0 hρ z).cast_ncard_eq, hρ z]

omit hf0 in
theorem apply_eq_zero_iff (z : ℂ) : f z = 0 ↔ ∃ i, ρ i = z := by
  constructor
  · intro h
    have h1 : analyticOrderAt f z ≠ 0 := by
      rw [Ne, (hf.analyticAt z).analyticOrderAt_eq_zero, not_not]; exact h
    rw [← hρ z] at h1
    by_contra hne
    push Not at hne
    apply h1
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    exact fun i hi => hne i hi
  · rintro ⟨i, hi⟩
    by_contra h
    have h1 := ((hf.analyticAt z).analyticOrderAt_eq_zero).mpr h
    rw [← hρ z, Set.encard_eq_zero] at h1
    exact (Set.eq_empty_iff_forall_notMem.mp h1) i hi

theorem ρ_ne_zero (i : ι) : ρ i ≠ 0 := by
  intro h
  exact hf0 ((apply_eq_zero_iff hf hρ 0).mpr ⟨i, h⟩)

/-- Each fibre card equals the divisor on a closed ball. -/
theorem divisor_closedBall_eq (r : ℝ) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) r) :
    MeromorphicOn.divisor f (closedBall 0 r) u = ({i | ρ i = u}.ncard : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hu, ← fiber_ncard hf hf0 hρ u]
  simp

/-- A finite set of indices whose zeros lie in `closedBall 0 r` has at most
`∑ᶠ u, divisor f (closedBall 0 r) u` elements. -/
theorem card_le_finsum_divisor (r : ℝ) (s : Finset ι) (hs : ∀ i ∈ s, ‖ρ i‖ ≤ r) :
    (s.card : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 r) u := by
  classical
  set D := MeromorphicOn.divisor f (closedBall (0 : ℂ) r)
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall 0 r)
  have hDnn : ∀ u, 0 ≤ D u := fun u =>
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (fun z _ => hf.analyticAt z) u
  set t := s.image ρ
  have hcard : s.card = ∑ u ∈ t, (s.filter (fun i => ρ i = u)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem ρ hi)
  have hle : ∀ u ∈ t, ((s.filter (fun i => ρ i = u)).card : ℤ) ≤ D u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hmem : ρ i ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right]; exact hs i hi
    rw [divisor_closedBall_eq hf hf0 hρ r hmem]
    have : (s.filter (fun j => ρ j = ρ i)).card ≤ {j | ρ j = ρ i}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (fiber_finite hf hf0 hρ (ρ i))
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      exact hj.2
    exact_mod_cast this
  have hsub : Function.support D ⊆ ↑(hfin.toFinset ∪ t) := by
    intro u hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
    exact Or.inl hu
  rw [finsum_eq_sum_of_support_subset D hsub, hcard]
  push_cast
  calc ∑ u ∈ t, ((s.filter (fun i => ρ i = u)).card : ℤ) ≤ ∑ u ∈ t, D u :=
        Finset.sum_le_sum hle
    _ ≤ ∑ u ∈ hfin.toFinset ∪ t, D u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun u _ _ => hDnn u)

/-- **Jensen's inequality** for the zero count: zeros in `closedBall 0 r`, counted with
multiplicity, are at most `(C (1 + 2r)^α − log ‖f 0‖) / log 2`. -/
theorem card_le_of_growth {C α : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ α)) {r : ℝ} (hr : 0 < r)
    (s : Finset ι) (hs : ∀ i ∈ s, ‖ρ i‖ ≤ r) :
    (s.card : ℝ) ≤ (C * (1 + 2 * r) ^ α - Real.log ‖f 0‖) / Real.log 2 := by
  have h1 := card_le_finsum_divisor hf hf0 hρ r s hs
  have hM : 1 ≤ Real.exp (C * (1 + 2 * r) ^ α) := by
    rw [Real.one_le_exp_iff]; positivity
  have hJ := AnalyticOnNhd.sum_divisor_le (c := 0) (r := r) (R := 2 * r)
    (by rw [abs_of_pos hr]; exact hr) (by rw [abs_of_pos hr, abs_of_pos (by linarith)]; linarith)
    hM (fun z _ => hf.analyticAt z) hf0 ?_
  · rw [abs_of_pos hr] at hJ
    have h2 : (s.card : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 r) u : ℤ) : ℝ) := by
      exact_mod_cast h1
    refine h2.trans (hJ.trans (le_of_eq ?_))
    rw [Real.log_div (by positivity) (norm_ne_zero_iff.mpr hf0), Real.log_exp,
      mul_div_assoc, div_self hr.ne', mul_one]
  · intro z hz
    rw [mem_sphere, dist_zero_right, abs_of_pos (by linarith)] at hz
    rw [← hz]
    exact hgrowth z

/-- Zero count `n(r) ≤ K (1 + r)^α`. -/
theorem exists_card_le {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ α)) :
    ∃ K, 0 ≤ K ∧ ∀ r, 0 ≤ r → ∀ s : Finset ι, (∀ i ∈ s, ‖ρ i‖ ≤ r) →
      (s.card : ℝ) ≤ K * (1 + r) ^ α := by
  set L := |Real.log ‖f 0‖|
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(C * 2 ^ α + L) / Real.log 2, by positivity, fun r hr s hs => ?_⟩
  have hone : 1 ≤ (1 + r) ^ α := Real.one_le_rpow (by linarith) hα
  rcases hr.lt_or_eq with hr | rfl
  · refine (card_le_of_growth hf hf0 hρ hC hgrowth hr s hs).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]
    have h2 : (1 + 2 * r) ^ α ≤ 2 ^ α * (1 + r) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hα
    have h3 : -Real.log ‖f 0‖ ≤ L * (1 + r) ^ α := by
      have : -Real.log ‖f 0‖ ≤ L := neg_le_abs _
      nlinarith [abs_nonneg (Real.log ‖f 0‖)]
    nlinarith
  · have : s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have := hs i hi
      have := norm_pos_iff.mpr (ρ_ne_zero hf hf0 hρ i)
      linarith
    subst this
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end Zeros

/-- Dyadic shell of `x ≥ 1`: `x ≤ 2^k ≤ 2x`. -/
theorem exists_dyadic {x : ℝ} (hx : 1 ≤ x) :
    x ≤ 2 ^ ⌈Real.logb 2 x⌉₊ ∧ (2 : ℝ) ^ ⌈Real.logb 2 x⌉₊ ≤ 2 * x := by
  have hx0 : 0 < x := by linarith
  set y := Real.logb 2 x
  have hy : 0 ≤ y := Real.logb_nonneg one_lt_two hx
  have hxy : (2 : ℝ) ^ y = x := Real.rpow_logb two_pos (by norm_num) hx0
  constructor
  · rw [← Real.rpow_natCast, ← hxy]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil y)
  · rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (⌈y⌉₊ : ℝ) ≤ 2 ^ (y + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one hy).le
      _ = 2 * x := by rw [Real.rpow_add two_pos, Real.rpow_one, hxy, mul_comm]

section Summable

variable {K α : ℝ} (hρ0 : ∀ i, ρ i ≠ 0)
  (hcount : ∀ r, 0 ≤ r → ∀ s : Finset ι, (∀ i ∈ s, ‖ρ i‖ ≤ r) → (s.card : ℝ) ≤ K * (1 + r) ^ α)
include hcount

theorem finite_of_count (r : ℝ) (hr : 0 ≤ r) : {i | ‖ρ i‖ ≤ r}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (K * (1 + r) ^ α)
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have := hcount r hr t (fun i hi => ht hi)
  rw [htc] at this
  linarith

include hρ0 in
theorem exists_pos_le_norm : ∃ δ > 0, ∀ i, δ ≤ ‖ρ i‖ := by
  have hT := finite_of_count hcount 1 zero_le_one
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ {i | ‖ρ i‖ ≤ 1}, δ ≤ ‖ρ i‖ := by
    rw [Filter.eventually_all_finite hT]
    intro i _
    exact nhdsWithin_le_nhds (eventually_le_nhds (norm_pos_iff.mpr (hρ0 i)))
  obtain ⟨δ, hδ, hδ1⟩ := ((hev.and self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (eventually_le_nhds one_pos))).exists
  refine ⟨δ, hδ.2, fun i => ?_⟩
  by_cases hi : ‖ρ i‖ ≤ 1
  · exact hδ.1 i hi
  · push Not at hi; linarith

include hρ0 in
/-- **Convergence of `∑ |ρ|⁻²`** for zero counts of order `α < 2`. -/
theorem summable_inv_sq (hα : α < 2) (hα0 : 0 ≤ α) (hK : 0 ≤ K) :
    Summable fun i => ‖ρ i‖⁻¹ ^ 2 := by
  classical
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm hρ0 hcount
  set k : ι → ℕ := fun i => ⌈Real.logb 2 (‖ρ i‖ / δ)⌉₊
  have hx1 : ∀ i, 1 ≤ ‖ρ i‖ / δ := fun i => by rw [le_div_iff₀ hδ, one_mul]; exact hδle i
  have hk1 : ∀ i, ‖ρ i‖ ≤ δ * 2 ^ k i := fun i => by
    have := (exists_dyadic (hx1 i)).1
    rw [div_le_iff₀ hδ] at this; linarith
  have hk2 : ∀ i, ‖ρ i‖⁻¹ ^ 2 ≤ 4 * δ⁻¹ ^ 2 * (1 / 4) ^ k i := fun i => by
    have h := (exists_dyadic (hx1 i)).2
    have hpos : 0 < ‖ρ i‖ := lt_of_lt_of_le hδ (hδle i)
    have h4 : (4 : ℝ) ^ k i ≤ 4 * (‖ρ i‖ / δ) ^ 2 := by
      have : (4 : ℝ) ^ k i = (2 ^ k i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]
      calc ((2 : ℝ) ^ k i) ^ 2 ≤ (2 * (‖ρ i‖ / δ)) ^ 2 := by gcongr
        _ = 4 * (‖ρ i‖ / δ) ^ 2 := by ring
    have h4' : (4 : ℝ) ^ k i * δ ^ 2 ≤ 4 * ‖ρ i‖ ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)] at h4; exact h4
    have e1 : ‖ρ i‖⁻¹ ^ 2 = 1 / ‖ρ i‖ ^ 2 := by rw [inv_pow, one_div]
    have e2 : 4 * δ⁻¹ ^ 2 * (1 / 4 : ℝ) ^ k i = 4 / (4 ^ k i * δ ^ 2) := by
      rw [one_div, inv_pow, inv_pow]; field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  set q : ℝ := 2 ^ α / 4
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one (by norm_num)]
    calc (2 : ℝ) ^ α < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα
      _ = 4 := by norm_num
  set c : ℝ := 4 * δ⁻¹ ^ 2 * K * (1 + δ) ^ α
  have hc : 0 ≤ c := by positivity
  refine summable_of_sum_le (c := c * (1 - q)⁻¹) (fun i => by positivity) fun s => ?_
  have hshell : ∀ b : ℕ, ((s.filter (fun i => k i = b)).card : ℝ) ≤ K * (1 + δ * 2 ^ b) ^ α := by
    intro b
    refine hcount _ (by positivity) _ fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [← hi.2]; exact hk1 i
  have hgeom : ∀ b : ℕ, 4 * δ⁻¹ ^ 2 * (1 / 4) ^ b * (K * (1 + δ * 2 ^ b) ^ α) ≤ c * q ^ b := by
    intro b
    have h2b : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    have : (1 + δ * 2 ^ b) ^ α ≤ (1 + δ) ^ α * (2 ^ α) ^ b := by
      calc (1 + δ * 2 ^ b) ^ α ≤ ((1 + δ) * 2 ^ b) ^ α :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) hα0
        _ = (1 + δ) ^ α * (2 ^ α) ^ b := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              mul_comm (b : ℝ) α]
    calc 4 * δ⁻¹ ^ 2 * (1 / 4) ^ b * (K * (1 + δ * 2 ^ b) ^ α)
        ≤ 4 * δ⁻¹ ^ 2 * (1 / 4) ^ b * (K * ((1 + δ) ^ α * (2 ^ α) ^ b)) := by gcongr
      _ = c * q ^ b := by
          simp only [c, q, div_pow, one_div, inv_pow]
          ring
  calc ∑ i ∈ s, ‖ρ i‖⁻¹ ^ 2 ≤ ∑ i ∈ s, 4 * δ⁻¹ ^ 2 * (1 / 4) ^ k i :=
        Finset.sum_le_sum fun i _ => hk2 i
    _ = ∑ b ∈ s.image k, ((s.filter (fun i => k i = b)).card : ℝ) * (4 * δ⁻¹ ^ 2 * (1 / 4) ^ b) := by
        rw [Finset.sum_comp (fun b => 4 * δ⁻¹ ^ 2 * (1 / 4 : ℝ) ^ b) k]
        simp [nsmul_eq_mul]
    _ ≤ ∑ b ∈ s.image k, c * q ^ b := by
        refine Finset.sum_le_sum fun b _ => ?_
        calc ((s.filter (fun i => k i = b)).card : ℝ) * (4 * δ⁻¹ ^ 2 * (1 / 4) ^ b)
            ≤ K * (1 + δ * 2 ^ b) ^ α * (4 * δ⁻¹ ^ 2 * (1 / 4) ^ b) := by
              gcongr; exact hshell b
          _ = 4 * δ⁻¹ ^ 2 * (1 / 4) ^ b * (K * (1 + δ * 2 ^ b) ^ α) := by ring
          _ ≤ c * q ^ b := hgeom b
    _ ≤ ∑' b, c * q ^ b :=
        Summable.sum_le_tsum _ (fun b _ => by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left c)
    _ = c * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]

end Summable

end ZeroCount

section Landau

theorem logDeriv_canonicalFactor {R : ℝ} (hR : R ≠ 0) {u z : ℂ} (hzu : z ≠ u)
    (hN : (R : ℂ) ^ 2 - conj u * z ≠ 0) :
    logDeriv (canonicalFactor R u) z = -conj u / (R ^ 2 - conj u * z) - 1 / (z - u) := by
  have hzu' : z - u ≠ 0 := sub_ne_zero.mpr hzu
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
  have hD : (R : ℂ) * (z - u) ≠ 0 := mul_ne_zero hR' hzu'
  have h1 : HasDerivAt (fun w => (R : ℂ) ^ 2 - conj u * w) (-conj u) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj u)).const_sub ((R : ℂ) ^ 2)
  have h2 : HasDerivAt (fun w => (R : ℂ) * (w - u)) R z := by
    simpa using ((hasDerivAt_id z).sub_const u).const_mul (R : ℂ)
  have h3 : HasDerivAt (fun w => ((R : ℂ) ^ 2 - conj u * w) / (R * (w - u)))
      ((-conj u * (R * (z - u)) - ((R : ℂ) ^ 2 - conj u * z) * R) / (R * (z - u)) ^ 2) z :=
    h1.div h2 hD
  have e : canonicalFactor R u = fun w => ((R : ℂ) ^ 2 - conj u * w) / (R * (w - u)) := by
    rw [canonicalFactor_def]
  rw [logDeriv_apply, e, h3.deriv]
  simp only
  field_simp

theorem hasDerivAt_ell (R : ℝ) {u z : ℂ} (hzu : z ≠ u) (hN : (R : ℂ) ^ 2 - conj u * z ≠ 0) :
    HasDerivAt (fun w => -conj u / ((R : ℂ) ^ 2 - conj u * w) - 1 / (w - u))
      (-(conj u) ^ 2 / ((R : ℂ) ^ 2 - conj u * z) ^ 2 + 1 / (z - u) ^ 2) z := by
  have hzu' : z - u ≠ 0 := sub_ne_zero.mpr hzu
  have h1 : HasDerivAt (fun w => (R : ℂ) ^ 2 - conj u * w) (-conj u) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj u)).const_sub ((R : ℂ) ^ 2)
  have h2 : HasDerivAt (fun w => w - u) 1 z := (hasDerivAt_id z).sub_const u
  have h3 := (h1.inv hN).const_mul (-conj u)
  have h4 := (h2.inv hzu')
  have h5 := h3.sub h4
  convert h5 using 1
  · ext w; simp [div_eq_mul_inv]
  · field_simp
    ring

/-- Holomorphic logarithm of a nonvanishing holomorphic function on a disc. -/
theorem exists_log_on_ball {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ lg : ℂ → ℂ, DifferentiableOn ℂ lg (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, exp (lg z) = g z) ∧
      lg 0 = log (g 0) := by
  have hdg : DifferentiableOn ℂ (deriv g) (ball 0 R) := hg.deriv isOpen_ball
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 R) :=
    hdg.div hg hg0
  obtain ⟨F, hF0, hF⟩ := (hq.isExactOn_ball).with_val_at 0 (log (g 0))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  -- `H = g · exp(-F)` is constant
  set H : ℂ → ℂ := fun z => g z * exp (-F z) with hH
  have hHd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt H 0 z := by
    intro z hz
    have h1 : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun z => exp (-F z)) (exp (-F z) * (-(deriv g z / g z))) z :=
      (hF z hz).neg.cexp
    convert h1.mul h2 using 1
    field_simp [hg0 z hz]
    ring
  have hHc : ∀ z ∈ ball (0 : ℂ) R, H z = H 0 := by
    intro z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun w hw => (hHd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hHd w hw).deriv) hz h0
  have hH0 : H 0 = 1 := by
    simp only [hH, hF0, exp_neg, exp_log (hg0 0 h0)]
    exact mul_inv_cancel₀ (hg0 0 h0)
  refine ⟨F, fun z hz => (hF z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_, hF0⟩
  have := hHc z hz
  rw [hH0] at this
  simp only [hH, exp_neg] at this
  have hne : exp (F z) ≠ 0 := exp_ne_zero _
  field_simp at this
  exact this.symm

/-- Borel–Carathéodory + two Cauchy estimates: bound on the second derivative. -/
theorem norm_deriv_deriv_le_of_re_le {lg : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hlg : DifferentiableOn ℂ lg (ball 0 R)) (hre : ∀ z ∈ ball (0 : ℂ) R, (lg z).re ≤ M)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ R / 8) :
    ‖deriv (deriv lg) z₀‖ ≤ 32 * (2 * M + 3 * ‖lg 0‖) / R ^ 2 := by
  set K := 2 * M + 3 * ‖lg 0‖ with hK
  have hR4 : (0 : ℝ) < R / 4 := by positivity
  have hR8 : (0 : ℝ) < R / 8 := by positivity
  -- bound on `closedBall 0 (R/2)`
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (R / 2), ‖lg z‖ ≤ K := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory hM hlg (fun w hw => hre w hw) hR hzR
    have hRz : 0 < R - ‖z‖ := by linarith
    have e1 : 2 * M * ‖z‖ / (R - ‖z‖) ≤ 2 * M := by
      rw [div_le_iff₀ hRz]; nlinarith [norm_nonneg z]
    have e2 : ‖lg 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 3 * ‖lg 0‖ := by
      rw [div_le_iff₀ hRz]; nlinarith [norm_nonneg z, norm_nonneg (lg 0)]
    linarith
  have hdlg : DifferentiableOn ℂ (deriv lg) (ball 0 R) := hlg.deriv isOpen_ball
  -- bound on the first derivative on `closedBall 0 (R/4)`
  have hbound' : ∀ w ∈ closedBall (0 : ℂ) (R / 4), ‖deriv lg w‖ ≤ K / (R / 4) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR4 ?_ ?_
    · refine DifferentiableOn.diffContOnCl (hlg.mono ?_)
      rw [closure_ball _ hR4.ne']
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_zero_right]
      linarith [norm_sub_norm_le x w]
    · intro x hx
      apply hbound
      rw [mem_sphere, dist_eq_norm] at hx
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_sub_norm_le x w]
  have key : ‖deriv (deriv lg) z₀‖ ≤ K / (R / 4) / (R / 8) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR8 ?_ ?_
    · refine DifferentiableOn.diffContOnCl (hdlg.mono ?_)
      rw [closure_ball _ hR8.ne']
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_zero_right]
      linarith [norm_sub_norm_le x z₀]
    · intro x hx
      apply hbound'
      rw [mem_sphere, dist_eq_norm] at hx
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_sub_norm_le x z₀]
  calc ‖deriv (deriv lg) z₀‖ ≤ K / (R / 4) / (R / 8) := key
    _ = 32 * K / R ^ 2 := by field_simp; ring


/-- **Local Landau estimate.** For `f` entire with `‖f z‖ ≤ exp (C (1 + ‖z‖)^α)`, no zeros on
the circle `‖z‖ = R`, and `‖z₀‖ ≤ R/8`, `f z₀ ≠ 0`: the second logarithmic derivative of `f` at
`z₀` differs from the finite Blaschke sum over the zeros in `ball 0 R` by `O((1+R)^α / R²)`. -/
theorem deriv_logDeriv_sub_blaschke_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    {C α : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ α))
    {R : ℝ} (hR : 0 < R) (hsph : ∀ w ∈ sphere (0 : ℂ) R, f w ≠ 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ R / 8) (hfz₀ : f z₀ ≠ 0) :
    ‖deriv (logDeriv f) z₀ - ∑ᶠ u, (MeromorphicOn.divisor f (ball 0 R) u : ℂ) *
        (conj u ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 - 1 / (z₀ - u) ^ 2)‖ ≤
      32 * (5 * (C * (1 + R) ^ α + 1) + 3 * |Real.log ‖f 0‖| + 3 * π) / R ^ 2 := by
  classical
  have hmero : MeromorphicOn f (closedBall 0 R) := fun z _ => (hf.analyticAt z).meromorphicAt
  have hntop : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(hf.analyticAt u).meromorphicOrderAt_eq]
    have : analyticOrderAt f u ≠ ⊤ := by
      rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (u : ℂ) (fun w => hf.analyticAt w)]
      intro h; exact hf0 (by rw [h]; rfl)
    simpa using this
  obtain ⟨g, D⟩ := hmero.exists_ecanonicalDecomp hntop
  set dB := MeromorphicOn.divisor f (ball (0 : ℂ) R) with hdB
  have hdfin : (Function.support dB).Finite := hmero.divisor_ball_support_finite
  set S := hdfin.toFinset with hS
  have hz₀ball : z₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; linarith
  have hz₀cb : z₀ ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hz₀ball
  -- the sphere divisor vanishes
  have hdS : ∀ v, MeromorphicOn.divisor f (sphere (0 : ℂ) R) v = 0 := by
    intro v
    by_cases hv : v ∈ sphere (0 : ℂ) R
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hv,
        ((hf.analyticAt v).analyticOrderAt_eq_zero).mpr (hsph v hv)]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hv
  -- facts about `S`
  have hSball : ∀ u ∈ S, u ∈ ball (0 : ℂ) R := fun u hu =>
    dB.supportWithinDomain (hdfin.mem_toFinset.mp hu)
  have hSzero : ∀ u ∈ S, f u = 0 := by
    intro u hu
    have h1 := hdfin.mem_toFinset.mp hu
    rw [Function.mem_support, hdB,
      MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) (hSball u hu)] at h1
    by_contra h2
    rw [((hf.analyticAt u).analyticOrderAt_eq_zero).mpr h2] at h1
    simp at h1
  have hSne : ∀ u ∈ S, u ≠ z₀ := fun u hu h => hfz₀ (h ▸ hSzero u hu)
  have hRne : R ≠ 0 := hR.ne'
  -- the Blaschke-type factor
  set B : ℂ → ℂ := ∏ u ∈ S, fun z => canonicalFactor R u z ^ (-dB u) with hBdef
  have hBapply : ∀ z, B z = ∏ u ∈ S, canonicalFactor R u z ^ (-dB u) := fun z => by
    rw [hBdef, Finset.prod_apply]
  have hN : ∀ u ∈ S, ∀ z ∈ closedBall (0 : ℂ) R, (R : ℂ) ^ 2 - conj u * z ≠ 0 := by
    intro u hu z hz h
    have hu' := hSball u hu
    rw [mem_ball, dist_zero_right] at hu'
    rw [mem_closedBall, dist_zero_right] at hz
    have h' := sub_eq_zero.mp h
    have h1 : R ^ 2 = ‖u‖ * ‖z‖ := by
      have := congrArg norm h'
      rwa [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
        RCLike.norm_conj] at this
    nlinarith [norm_nonneg z, norm_nonneg u]
  -- the decomposition near `z₀`
  have hRHS : ((∏ᶠ u, (canonicalFactor R u) ^ (-dB u)) *
      (∏ᶠ v, (· - v) ^ (MeromorphicOn.divisor f (sphere (0 : ℂ) R) v))) • g =
      fun z => B z * g z := by
    have h1 : (∏ᶠ v, (fun x : ℂ => x - v) ^ (MeromorphicOn.divisor f (sphere (0 : ℂ) R) v)) = 1 := by
      apply finprod_eq_one_of_forall_eq_one
      intro v; rw [hdS v, zpow_zero]
    have h2 : (∏ᶠ u, (canonicalFactor R u) ^ (-dB u)) = ∏ u ∈ S, (canonicalFactor R u) ^ (-dB u) := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0, neg_zero, zpow_zero]
    rw [h1, h2, mul_one]
    funext z
    rw [Pi.smul_apply', smul_eq_mul, hBapply, Finset.prod_apply]
    rfl
  have hfB : f =ᶠ[𝓝 z₀] fun z => B z * g z := by
    have hcd := D.eventuallyEq
    rw [hRHS] at hcd
    have hmem : {z | f z = B z * g z} ∈ codiscreteWithin (closedBall (0 : ℂ) R) := hcd
    rw [mem_codiscreteWithin] at hmem
    have h1 := hmem z₀ hz₀cb
    rw [Filter.disjoint_principal_right] at h1
    have hBa : AnalyticAt ℂ B z₀ := by
      rw [hBdef]
      refine Finset.analyticAt_prod _ fun u hu => ?_
      have hne : z₀ ∈ ({u}ᶜ : Set ℂ) := fun h => hSne u hu (Set.mem_singleton_iff.mp h).symm
      exact (analyticOnNhd_canonicalFactor R u z₀ hne).zpow
        (canonicalFactor_ne_zero (hSball u hu) hz₀cb (hSne u hu).symm)
    have hga : AnalyticAt ℂ g z₀ := D.analyticOnNhd z₀ hz₀cb
    refine ((hf.analyticAt z₀).frequently_eq_iff_eventually_eq (hBa.mul hga)).mp ?_
    apply Eventually.frequently
    have h2 : closedBall (0 : ℂ) R ∈ 𝓝[≠] z₀ :=
      nhdsWithin_le_nhds (mem_nhds_iff.mpr ⟨ball 0 R, ball_subset_closedBall, isOpen_ball, hz₀ball⟩)
    filter_upwards [h1, h2] with z hz1 hz2
    by_contra h
    exact hz1 ⟨hz2, h⟩
  -- holomorphic logarithm of `g` on the ball
  have hgd : DifferentiableOn ℂ g (ball 0 R) := fun z hz =>
    (D.analyticOnNhd z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz => D.ne_zero z (ball_subset_closedBall hz)
  obtain ⟨lg, hlgd, hlgexp, hlg0⟩ := exists_log_on_ball hR hgd hg0
  -- `‖g‖ = ‖f‖` on the circle
  have hgsph : ∀ w ∈ sphere (0 : ℂ) R, ‖g w‖ = ‖f w‖ := by
    intro w hw
    have hwcb : w ∈ closedBall (0 : ℂ) R := sphere_subset_closedBall hw
    have hord : meromorphicOrderAt f w = 0 := by
      rw [(hf.analyticAt w).meromorphicOrderAt_eq,
        ((hf.analyticAt w).analyticOrderAt_eq_zero).mpr (hsph w hw)]
      rfl
    have hl := D.log_norm_eq hwcb hord hR
    have e1 : (∑ᶠ i, (dB i : ℝ) * Real.log ‖canonicalFactor R i w‖) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro i
      by_cases hi : i ∈ ball (0 : ℂ) R
      · rw [norm_canonicalFactor_eval_circle_eq_one hi hw, Real.log_one, mul_zero]
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi]; simp
    have e2 : (∑ᶠ i, (MeromorphicOn.divisor f (sphere (0 : ℂ) R) i : ℝ) *
        Real.log ‖w - i‖) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero; intro i; rw [hdS i]; simp
    rw [e1, e2, (hf.analyticAt w).meromorphicTrailingCoeffAt_of_ne_zero (hsph w hw),
      sub_zero, zero_add] at hl
    exact Real.log_injOn_pos (norm_pos_iff.mpr (D.ne_zero w hwcb))
      (norm_pos_iff.mpr (hsph w hw)) hl
  -- maximum modulus
  have hgle : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ Real.exp (C * (1 + R) ^ α) := by
    intro z hz
    have hcl : closure (ball (0 : ℂ) R) = closedBall 0 R := closure_ball 0 hRne
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ ?_ (hcl ▸ hz)
    · refine DifferentiableOn.diffContOnCl ?_
      rw [hcl]
      exact D.analyticOnNhd.differentiableOn
    · intro w hw
      rw [frontier_ball 0 hRne] at hw
      rw [hgsph w hw]
      have := hgrowth w
      rw [mem_sphere, dist_zero_right] at hw
      rw [hw] at this
      exact this
  set M := C * (1 + R) ^ α + 1 with hM
  have hMpos : 0 < M := by positivity
  have hre : ∀ z ∈ ball (0 : ℂ) R, (lg z).re ≤ M := by
    intro z hz
    have h1 := hgle z (ball_subset_closedBall hz)
    rw [← hlgexp z hz, Complex.norm_exp, Real.exp_le_exp] at h1
    linarith
  -- lower bound at the centre
  have hg0low : Real.log ‖f 0‖ ≤ Real.log ‖g 0‖ := by
    have h0cb : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
    have hord : meromorphicOrderAt f 0 = 0 := by
      rw [(hf.analyticAt 0).meromorphicOrderAt_eq,
        ((hf.analyticAt 0).analyticOrderAt_eq_zero).mpr hf0]
      rfl
    have hl := D.log_norm_eq h0cb hord hR
    have e2 : (∑ᶠ i, (MeromorphicOn.divisor f (sphere (0 : ℂ) R) i : ℝ) *
        Real.log ‖(0 : ℂ) - i‖) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero; intro i; rw [hdS i]; simp
    have e1 : 0 ≤ (∑ᶠ i, (dB i : ℝ) * Real.log ‖canonicalFactor R i 0‖) := by
      apply finsum_nonneg
      intro i
      by_cases hi : dB i = 0
      · rw [hi]; simp
      · have hiS : i ∈ S := hdfin.mem_toFinset.mpr hi
        have hib := hSball i hiS
        have hi0 : i ≠ 0 := fun h => hf0 (h ▸ hSzero i hiS)
        have hdnn : (0 : ℝ) ≤ dB i := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
            (fun z _ => hf.analyticAt z) i
        refine mul_nonneg hdnn (Real.log_nonneg ?_)
        rw [canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_neg,
          norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hR]
        rw [mem_ball, dist_zero_right] at hib
        rw [le_div_iff₀ (by positivity), one_mul]
        nlinarith [norm_nonneg i]
    rw [e2, (hf.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hf0, sub_zero] at hl
    linarith
  have hlg0le : ‖lg 0‖ ≤ M + |Real.log ‖f 0‖| + π := by
    rw [hlg0]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    have h1 : |Real.log ‖g 0‖| ≤ M + |Real.log ‖f 0‖| := by
      have hup : Real.log ‖g 0‖ ≤ C * (1 + R) ^ α := by
        rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr (hg0 0 (mem_ball_self hR)))]
        exact hgle 0 (mem_closedBall_self hR.le)
      rw [abs_le]
      constructor
      · have := neg_abs_le (Real.log ‖f 0‖)
        have : 0 ≤ M := hMpos.le
        linarith
      · have := abs_nonneg (Real.log ‖f 0‖)
        linarith
    linarith [Complex.abs_arg_le_pi (g 0)]
  -- the logarithmic derivative near `z₀`
  set ℓ : ℂ → ℂ → ℂ := fun u w => -conj u / ((R : ℂ) ^ 2 - conj u * w) - 1 / (w - u) with hℓ
  set L : ℂ → ℂ := fun w => ∑ u ∈ S, (-(dB u : ℂ)) * ℓ u w + deriv lg w with hL
  have hSc : ((S : Set ℂ))ᶜ ∈ 𝓝 z₀ :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds (fun h => hSne z₀ h rfl)
  have hev : logDeriv f =ᶠ[𝓝 z₀] L := by
    filter_upwards [logDeriv_congr_nhds hfB, hSc, isOpen_ball.mem_nhds hz₀ball] with w hw1 hw2 hw3
    rw [hw1]
    have hwcb := ball_subset_closedBall hw3
    have hwu : ∀ u ∈ S, w ≠ u := fun u hu h => hw2 (h ▸ hu)
    have hcfne : ∀ u ∈ S, canonicalFactor R u w ≠ 0 := fun u hu =>
      canonicalFactor_ne_zero (hSball u hu) hwcb (hwu u hu)
    have hcfd : ∀ u ∈ S, DifferentiableAt ℂ (canonicalFactor R u) w := fun u hu =>
      (analyticOnNhd_canonicalFactor R u w (fun h => hwu u hu (Set.mem_singleton_iff.mp h))).differentiableAt
    have hBne : B w ≠ 0 := by
      rw [hBapply]; exact Finset.prod_ne_zero_iff.mpr (fun u hu => zpow_ne_zero _ (hcfne u hu))
    have hBd : DifferentiableAt ℂ B w := by
      rw [hBdef]
      refine (Finset.analyticAt_prod _ fun u hu => ?_).differentiableAt
      exact (analyticOnNhd_canonicalFactor R u w
        (fun h => hwu u hu (Set.mem_singleton_iff.mp h))).zpow (hcfne u hu)
    have hgd' : DifferentiableAt ℂ g w := hgd.differentiableAt (isOpen_ball.mem_nhds hw3)
    rw [show (fun z => B z * g z) = B * g from rfl, logDeriv_mul w hBne (hg0 w hw3) hBd hgd']
    have hlB : logDeriv B w = ∑ u ∈ S, (-(dB u : ℂ)) * ℓ u w := by
      rw [hBdef, logDeriv_prod (f := fun u z => canonicalFactor R u z ^ (-dB u))
        (fun u hu => zpow_ne_zero _ (hcfne u hu))
        (fun u hu => (hcfd u hu).zpow (Or.inl (hcfne u hu)))]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [logDeriv_fun_zpow (hcfd u hu), logDeriv_canonicalFactor hRne (hwu u hu) (hN u hu w hwcb)]
      push_cast
      rfl
    have hlg : logDeriv g w = deriv lg w := by
      have hge : g =ᶠ[𝓝 w] fun z => exp (lg z) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw3) (fun z hz => (hlgexp z hz).symm)
      rw [(logDeriv_congr_nhds hge).eq_of_nhds, logDeriv_apply]
      have hlgw : HasDerivAt lg (deriv lg w) w :=
        (hlgd.differentiableAt (isOpen_ball.mem_nhds hw3)).hasDerivAt
      rw [hlgw.cexp.deriv]
      field_simp [exp_ne_zero]
    rw [hlB, hlg]
  -- the derivative of `L` at `z₀`
  have hL' : HasDerivAt L (∑ u ∈ S, (-(dB u : ℂ)) *
      (-(conj u) ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 + 1 / (z₀ - u) ^ 2) +
      deriv (deriv lg) z₀) z₀ := by
    refine HasDerivAt.add (HasDerivAt.fun_sum fun u hu => ?_) ?_
    · exact (hasDerivAt_ell R (hSne u hu).symm (hN u hu z₀ hz₀cb)).const_mul _
    · exact ((hlgd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz₀ball)).hasDerivAt
  have hderiv : deriv (logDeriv f) z₀ = ∑ u ∈ S, (-(dB u : ℂ)) *
      (-(conj u) ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 + 1 / (z₀ - u) ^ 2) +
      deriv (deriv lg) z₀ := by
    rw [hev.deriv_eq, hL'.deriv]
  have hfs : (∑ᶠ u, (dB u : ℂ) * (conj u ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 - 1 / (z₀ - u) ^ 2))
      = ∑ u ∈ S, (dB u : ℂ) * (conj u ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 - 1 / (z₀ - u) ^ 2) := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    rw [Function.mem_support] at hu
    rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0; apply hu; rw [h0]; simp
  rw [hfs, hderiv]
  have hcancel : ∑ u ∈ S, (-(dB u : ℂ)) *
      (-(conj u) ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 + 1 / (z₀ - u) ^ 2) =
      ∑ u ∈ S, (dB u : ℂ) * (conj u ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2 - 1 / (z₀ - u) ^ 2) :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [hcancel, add_sub_cancel_left]
  calc ‖deriv (deriv lg) z₀‖ ≤ 32 * (2 * M + 3 * ‖lg 0‖) / R ^ 2 :=
        norm_deriv_deriv_le_of_re_le hR hMpos hlgd hre hz₀
    _ ≤ 32 * (5 * M + 3 * |Real.log ‖f 0‖| + 3 * π) / R ^ 2 := by
        have : 2 * M + 3 * ‖lg 0‖ ≤ 5 * M + 3 * |Real.log ‖f 0‖| + 3 * π := by linarith
        gcongr

end Landau

section Limit

variable {f : ℂ → ℂ} {ι : Type*} {ρ : ι → ℂ}

theorem tendsto_one_add_rpow_div_sq {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 2) :
    Tendsto (fun R : ℝ => (1 + R) ^ α / R ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => (2 : ℝ) ^ α * R ^ (-(2 - α))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - α)).const_mul ((2 : ℝ) ^ α)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with R hR; positivity
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    calc (1 + R) ^ α / R ^ 2 ≤ (2 * R) ^ α / R ^ 2 := by
          gcongr; linarith
      _ = 2 ^ α * R ^ (-(2 - α)) := by
          rw [Real.mul_rpow (by norm_num) hR0.le, Real.rpow_neg hR0.le,
            Real.rpow_sub hR0, Real.rpow_two]
          field_simp

/-- The divisor sum over a ball, rewritten as a sum over the indices. -/
theorem finsum_divisor_mul_eq (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hρ : ∀ z, {i | ρ i = z}.encard = analyticOrderAt f z) (R : ℝ) (F : ℂ → ℂ)
    (I : Finset ι) (hI : ∀ i, i ∈ I ↔ ‖ρ i‖ < R) :
    ∑ᶠ u, (MeromorphicOn.divisor f (ball 0 R) u : ℂ) * F u = ∑ i ∈ I, F (ρ i) := by
  classical
  set dB := MeromorphicOn.divisor f (ball (0 : ℂ) R)
  have hdB : ∀ u ∈ ball (0 : ℂ) R, dB u = ({i | ρ i = u}.ncard : ℤ) := by
    intro u hu
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hu,
      ← fiber_ncard hf hf0 hρ u]
    simp
  have hsub : Function.support (fun u => (dB u : ℂ) * F u) ⊆ ↑(I.image ρ) := by
    intro u hu
    rw [Function.mem_support] at hu
    have h1 : dB u ≠ 0 := fun h => hu (by rw [h]; simp)
    have hu' : u ∈ ball (0 : ℂ) R := dB.supportWithinDomain h1
    rw [hdB u hu'] at h1
    have : {i | ρ i = u}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Set.ncard_empty] at h1; exact h1 rfl
    obtain ⟨i, hi⟩ := this
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨i, (hI i).mpr ?_, hi⟩
    rw [mem_ball, dist_zero_right] at hu'
    rw [Set.mem_ofPred_eq] at hi
    rw [hi]; exact hu'
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_comp F ρ]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  have hb : ρ i ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; exact (hI i).mp hi
  rw [hdB _ hb, nsmul_eq_mul]
  congr 1
  have : (I.filter (fun j => ρ j = ρ i)) = (fiber_finite hf hf0 hρ (ρ i)).toFinset := by
    ext j
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨(hI j).mpr ?_, h⟩; rw [h]; exact (hI i).mp hi
  rw [this, ← Set.ncard_eq_toFinset_card _ (fiber_finite hf hf0 hρ (ρ i))]
  push_cast; rfl

theorem norm_blaschke_term_le {R : ℝ} (hR : 0 < R) {u z₀ : ℂ} (hu : ‖u‖ < R)
    (hz₀ : ‖z₀‖ ≤ R / 8) :
    ‖conj u ^ 2 / ((R : ℂ) ^ 2 - conj u * z₀) ^ 2‖ ≤ 2 / R ^ 2 := by
  have hlow : 7 * R ^ 2 / 8 ≤ ‖(R : ℂ) ^ 2 - conj u * z₀‖ := by
    have h1 := norm_sub_norm_le ((R : ℂ) ^ 2) (conj u * z₀)
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul, RCLike.norm_conj] at h1
    have h2 : ‖u‖ * ‖z₀‖ ≤ R * (R / 8) :=
      mul_le_mul hu.le hz₀ (norm_nonneg _) hR.le
    linarith
  have hpos : 0 < 7 * R ^ 2 / 8 := by positivity
  rw [norm_div, norm_pow, norm_pow, RCLike.norm_conj, div_le_div_iff₀ (by
    exact pow_pos (lt_of_lt_of_le hpos hlow) 2) (by positivity)]
  have h3 : (7 * R ^ 2 / 8) ^ 2 ≤ ‖(R : ℂ) ^ 2 - conj u * z₀‖ ^ 2 :=
    pow_le_pow_left₀ hpos.le hlow 2
  have h4 : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu.le 2
  nlinarith [pow_pos hR 2]

/-- **The second logarithmic derivative of `f`** is `−∑ (z − ρ)⁻²` (Landau's argument:
finite Blaschke products + Borel–Carathéodory, letting the radius tend to infinity). -/
theorem deriv_logDeriv_eq_neg_tsum (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hρ : ∀ z, {i | ρ i = z}.encard = analyticOrderAt f z)
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα : α < 2)
    (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ α)) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0) :
    deriv (logDeriv f) z₀ = -∑' i, 1 / (z₀ - ρ i) ^ 2 := by
  classical
  obtain ⟨K, hK, hcount⟩ := exists_card_le hf hf0 hρ hC hα0 hgrowth
  have hρ0 : ∀ i, ρ i ≠ 0 := ρ_ne_zero hf hf0 hρ
  have hsum := summable_inv_sq hρ0 hcount hα hα0 hK
  have hS2 : Summable fun i => 1 / (z₀ - ρ i) ^ 2 := (summable_inv_sub_sq hρ0 hsum).of_norm
  set d := deriv (logDeriv f) z₀
  set T := ∑' i, 1 / (z₀ - ρ i) ^ 2
  rw [← sub_eq_zero, sub_neg_eq_add, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  -- (a) the tail of the series
  obtain ⟨t, ht⟩ : ∃ t : Finset ι, ∀ s, t ⊆ s → ‖∑ i ∈ s, 1 / (z₀ - ρ i) ^ 2 - T‖ < ε / 3 := by
    have h := hS2.hasSum
    unfold HasSum at h
    rw [SummationFilter.unconditional_filter] at h
    have h2 := h.eventually (Metric.ball_mem_nhds T (by positivity : 0 < ε / 3))
    rw [Filter.eventually_atTop] at h2
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, fun s hs => by have := ht s hs; rwa [dist_eq_norm] at this⟩
  -- (b) the error terms tend to zero
  set L := |Real.log ‖f 0‖|
  have herr : Tendsto (fun R : ℝ => 32 * (5 * (C * (1 + R) ^ α + 1) + 3 * L + 3 * π) / R ^ 2 +
      2 * K * ((1 + R) ^ α / R ^ 2)) atTop (𝓝 0) := by
    have h1 := tendsto_one_add_rpow_div_sq hα0 hα
    have h2 : Tendsto (fun R : ℝ => 1 / R ^ 2) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop
      simp only [one_div]
      exact this
    have e : (fun R : ℝ => 32 * (5 * (C * (1 + R) ^ α + 1) + 3 * L + 3 * π) / R ^ 2 +
        2 * K * ((1 + R) ^ α / R ^ 2)) = fun R => (160 * C + 2 * K) * ((1 + R) ^ α / R ^ 2) +
          32 * (5 + 3 * L + 3 * π) * (1 / R ^ 2) := by
      funext R; ring
    rw [e]
    simpa using (h1.const_mul (160 * C + 2 * K)).add (h2.const_mul (32 * (5 + 3 * L + 3 * π)))
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (herr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  -- (c) the radius
  set R₀ := max (max R₁ (8 * ‖z₀‖ + 1)) (1 + ∑ i ∈ t, ‖ρ i‖) with hR₀
  have hR₀1 : 8 * ‖z₀‖ + 1 ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le (by positivity) hR₀1
  have hfinR := finite_of_count hcount (R₀ + 1) (by linarith)
  obtain ⟨R, hRI, hRne⟩ : ∃ R ∈ Ioo R₀ (R₀ + 1), ∀ i, ‖ρ i‖ ≠ R := by
    have hinf : (Ioo R₀ (R₀ + 1)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨R, hR, hRn⟩ := (hinf.sdiff (hfinR.image (fun i => ‖ρ i‖))).nonempty
    refine ⟨R, hR, fun i h => hRn ⟨i, ?_, h⟩⟩
    rw [Set.mem_ofPred_eq, h]; exact hR.2.le
  have hRpos : 0 < R := hR₀pos.trans hRI.1
  have hR8 : ‖z₀‖ ≤ R / 8 := by linarith [hRI.1]
  have hsph : ∀ w ∈ sphere (0 : ℂ) R, f w ≠ 0 := by
    intro w hw h
    obtain ⟨i, hi⟩ := (apply_eq_zero_iff hf hρ w).mp h
    rw [mem_sphere, dist_zero_right] at hw
    exact hRne i (hi ▸ hw)
  have hIfin : {i | ‖ρ i‖ < R}.Finite :=
    (finite_of_count hcount R hRpos.le).subset (fun i hi => by
      rw [Set.mem_ofPred_eq] at hi ⊢; exact hi.le)
  set I := hIfin.toFinset with hIdef
  have hI : ∀ i, i ∈ I ↔ ‖ρ i‖ < R := fun i => by
    rw [hIdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hloc := deriv_logDeriv_sub_blaschke_le hf hf0 hC hgrowth hRpos hsph hR8 hz₀
  rw [finsum_divisor_mul_eq hf hf0 hρ R _ I hI] at hloc
  have htI : t ⊆ I := by
    intro i hi
    rw [hI]
    have h1 : ‖ρ i‖ ≤ ∑ j ∈ t, ‖ρ j‖ :=
      Finset.single_le_sum (f := fun j => ‖ρ j‖) (fun j _ => norm_nonneg _) hi
    have h2 : 1 + ∑ j ∈ t, ‖ρ j‖ ≤ R₀ := le_max_right _ _
    linarith [hRI.1]
  have htail := ht I htI
  have hA : ‖∑ i ∈ I, conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2‖ ≤
      2 * K * ((1 + R) ^ α / R ^ 2) := by
    calc ‖∑ i ∈ I, conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2‖
        ≤ ∑ i ∈ I, ‖conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, 2 / R ^ 2 :=
          Finset.sum_le_sum fun i hi => norm_blaschke_term_le hRpos ((hI i).mp hi) hR8
      _ = (I.card : ℝ) * (2 / R ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (1 + R) ^ α * (2 / R ^ 2) := by
          gcongr
          exact hcount R hRpos.le I fun i hi => ((hI i).mp hi).le
      _ = 2 * K * ((1 + R) ^ α / R ^ 2) := by ring
  have hE := hR₁ R (((le_max_left _ _).trans (le_max_left _ _)).trans hRI.1.le)
  set A := ∑ i ∈ I, conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2
  set Bs := ∑ i ∈ I, 1 / (z₀ - ρ i) ^ 2
  have hsplit : d + T = (d - ∑ i ∈ I, (conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2 -
      1 / (z₀ - ρ i) ^ 2)) + A - (Bs - T) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  calc ‖(d - ∑ i ∈ I, (conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2 -
      1 / (z₀ - ρ i) ^ 2)) + A - (Bs - T)‖
      ≤ ‖d - ∑ i ∈ I, (conj (ρ i) ^ 2 / ((R : ℂ) ^ 2 - conj (ρ i) * z₀) ^ 2 -
          1 / (z₀ - ρ i) ^ 2)‖ + ‖A‖ + ‖Bs - T‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ ε := by linarith

end Limit

section Main

/-- **Hadamard factorization (genus ≤ 1).** An entire function `f` with `f 0 ≠ 0` and
`‖f z‖ ≤ exp (C (1 + ‖z‖)^α)` for some `α < 2`, whose zeros, listed with multiplicity, are the
family `ρ`, is `exp (A + B s) ∏ (1 − s/ρ) e^{s/ρ}`. -/
theorem hadamard_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    {C α : ℝ} (hα : α < 2) (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ α))
    {ι : Type*} (ρ : ι → ℂ) (hρ : ∀ z, {i | ρ i = z}.encard = analyticOrderAt f z) :
    ∃ A B : ℂ, ∀ s : ℂ, Multipliable (fun i => (1 - s / ρ i) * exp (s / ρ i)) ∧
      f s = exp (A + B * s) * ∏' i, (1 - s / ρ i) * exp (s / ρ i) := by
  classical
  -- normalise the growth exponent
  set C' := max C 0
  set α' := max α 0
  have hα' : α' < 2 := max_lt hα two_pos
  have hgrowth' : ∀ z, ‖f z‖ ≤ Real.exp (C' * (1 + ‖z‖) ^ α') := by
    intro z
    refine (hgrowth z).trans (Real.exp_le_exp.mpr ?_)
    have h1 : (1 + ‖z‖) ^ α ≤ (1 + ‖z‖) ^ α' :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_max_left _ _)
    have h2 : 0 ≤ (1 + ‖z‖) ^ α := by positivity
    calc C * (1 + ‖z‖) ^ α ≤ C' * (1 + ‖z‖) ^ α := by gcongr; exact le_max_left _ _
      _ ≤ C' * (1 + ‖z‖) ^ α' := by gcongr
  have hC' : 0 ≤ C' := le_max_right _ _
  have hα0 : 0 ≤ α' := le_max_right _ _
  obtain ⟨K, hK, hcount⟩ := exists_card_le hf hf0 hρ hC' hα0 hgrowth'
  have hρ0 : ∀ i, ρ i ≠ 0 := ρ_ne_zero hf hf0 hρ
  have hsum := summable_inv_sq hρ0 hcount hα' hα0 hK
  set P : ℂ → ℂ := fun z => ∏' i, (1 - z / ρ i) * exp (z / ρ i) with hP
  have hPd : Differentiable ℂ P := differentiable_canonicalProduct hρ0 hsum
  -- the zero-free set
  set U := {z : ℂ | f z ≠ 0} with hU
  have hUρ : ∀ z ∈ U, ∀ i, ρ i ≠ z := fun z hz i h =>
    hz ((apply_eq_zero_iff hf hρ z).mpr ⟨i, h⟩)
  have hUo : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hZc : ({z : ℂ | f z = 0}).Countable := by
    have : {z : ℂ | f z = 0} ⊆ ⋃ n : ℕ, ρ '' {i | ‖ρ i‖ ≤ n} := by
      intro z hz
      obtain ⟨i, hi⟩ := (apply_eq_zero_iff hf hρ z).mp hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖ρ i‖
      exact Set.mem_iUnion.mpr ⟨n, i, hn, hi⟩
    refine Set.Countable.mono this (Set.countable_iUnion fun n => ?_)
    exact ((finite_of_count hcount n (Nat.cast_nonneg n)).image ρ).countable
  have hUc : Uᶜ = {z : ℂ | f z = 0} := by ext z; simp [hU]
  have hUconn : IsPreconnected U := by
    have := hZc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    rw [← hUc, compl_compl] at this
    exact this.isPreconnected
  have hUdense : Dense U := by
    have := hZc.dense_compl ℂ
    rwa [← hUc, compl_compl] at this
  have hPne : ∀ z ∈ U, P z ≠ 0 := fun z hz => canonicalProduct_ne_zero hρ0 hsum (hUρ z hz)
  -- `logDeriv f − logDeriv P` is constant on `U`
  have hdf : Differentiable ℂ (deriv f) := fun z => ((hf.analyticAt z).deriv).differentiableAt
  have hdP : Differentiable ℂ (deriv P) := fun z => ((hPd.analyticAt z).deriv).differentiableAt
  set h : ℂ → ℂ := fun z => logDeriv f z - logDeriv P z with hh
  have hhd : ∀ z ∈ U, DifferentiableAt ℂ h z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (logDeriv f) z := by
      rw [show logDeriv f = fun w => deriv f w / f w from rfl]
      exact (hdf z).div (hf z) hz
    have h2 : DifferentiableAt ℂ (logDeriv P) z := by
      rw [show logDeriv P = fun w => deriv P w / P w from rfl]
      exact (hdP z).div (hPd z) (hPne z hz)
    exact h1.sub h2
  have hh' : EqOn (deriv h) 0 U := by
    intro z hz
    have h1 : DifferentiableAt ℂ (logDeriv f) z := by
      rw [show logDeriv f = fun w => deriv f w / f w from rfl]
      exact (hdf z).div (hf z) hz
    have h2 : DifferentiableAt ℂ (logDeriv P) z := by
      rw [show logDeriv P = fun w => deriv P w / P w from rfl]
      exact (hdP z).div (hPd z) (hPne z hz)
    show deriv (logDeriv f - logDeriv P) z = 0
    rw [(h1.hasDerivAt.sub h2.hasDerivAt).deriv, deriv_logDeriv_eq_neg_tsum hf hf0 hρ hC' hα0 hα' hgrowth' hz,
      deriv_logDeriv_canonicalProduct hρ0 hsum (hUρ z hz)]
    simp
  obtain ⟨B, hB⟩ := hUo.exists_is_const_of_deriv_eq_zero hUconn
    (fun z hz => (hhd z hz).differentiableWithinAt) hh'
  -- compare with `exp (B s) · P`
  set G : ℂ → ℂ := fun z => exp (B * z) * P z with hG
  have hGd : Differentiable ℂ G := by
    intro z; exact ((differentiable_id.const_mul B).cexp z).mul (hPd z)
  have hGne : ∀ z ∈ U, G z ≠ 0 := fun z hz => mul_ne_zero (exp_ne_zero _) (hPne z hz)
  have hlog : EqOn (logDeriv f) (logDeriv G) U := by
    intro z hz
    have he : HasDerivAt (fun w => exp (B * w)) (exp (B * z) * B) z := by
      simpa using ((hasDerivAt_id z).const_mul B).cexp
    rw [show G = (fun w => exp (B * w)) * P from rfl,
      logDeriv_mul (f := fun w => exp (B * w)) (g := P) z (exp_ne_zero _) (hPne z hz)
        he.differentiableAt (hPd z),
      logDeriv_apply (fun w => exp (B * w)), he.deriv]
    have hB' : logDeriv f z - logDeriv P z = B := hB z hz
    rw [mul_div_cancel_left₀ B (exp_ne_zero _)]
    linear_combination hB'
  obtain ⟨c, hc0, hc⟩ := (logDeriv_eqOn_iff hf.differentiableOn hGd.differentiableOn hUo hUconn
    hGne (fun z hz => hz)).mp hlog
  have hext : f = fun z => c * G z := by
    refine Continuous.ext_on hUdense hf.continuous ?_ ?_
    · exact continuous_const.mul hGd.continuous
    · intro z hz; rw [hc hz]; rfl
  refine ⟨log c, B, fun s => ⟨multipliable_E1 hρ0 hsum s, ?_⟩⟩
  rw [hext, exp_add, exp_log hc0, mul_assoc]

end Main


section XiGrowth

/-- `‖mellin F w‖ ≤ ∫₀^∞ t^(Re w − 1) ‖F t‖ dt`. -/
theorem norm_mellin_le (F : ℝ → ℂ) (w : ℂ) :
    ‖mellin F w‖ ≤ ∫ t in Ioi (0 : ℝ), t ^ (w.re - 1) * ‖F t‖ := by
  unfold mellin
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

/-- Growth of a Mellin transform of a function with exponential decay at `∞`, on a right
half-plane: `‖mellin F w‖ ≤ J₀ + M n! (2/p)^(n+1)` with `n = ⌈Re w⌉₊`. -/
theorem norm_mellin_le_of_decay {F : ℝ → ℂ} (hF : ∀ s : ℂ, MellinConvergent F s) {p M : ℝ}
    (hp : 0 < p) (hM : 0 ≤ M) (hdecay : ∀ t : ℝ, 1 < t → ‖F t‖ ≤ M * Real.exp (-p * t))
    (σ₀ : ℝ) :
    ∃ J₀, 0 ≤ J₀ ∧ ∀ w : ℂ, σ₀ ≤ w.re →
      ‖mellin F w‖ ≤ J₀ + M * (⌈w.re⌉₊)! * (2 / p) ^ (⌈w.re⌉₊ + 1) := by
  have hint : ∀ a : ℝ, IntegrableOn (fun t : ℝ => t ^ (a - 1) * ‖F t‖) (Ioi 0) := fun a => by
    refine IntegrableOn.congr_fun (hF a).norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re]
  have hnn : ∀ a : ℝ, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ (a - 1) * ‖F t‖ := fun a t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)
  refine ⟨∫ t in Ioi (0 : ℝ), t ^ (σ₀ - 1) * ‖F t‖,
    setIntegral_nonneg measurableSet_Ioi (hnn σ₀), fun w hw => ?_⟩
  set σ := w.re
  set n := ⌈σ⌉₊
  refine (norm_mellin_le F w).trans ?_
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hJσ : (∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * ‖F t‖) =
      (∫ t in Ioc 0 1, t ^ (σ - 1) * ‖F t‖) + ∫ t in Ioi 1, t ^ (σ - 1) * ‖F t‖ := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint σ).mono_set Ioc_subset_Ioi_self) ((hint σ).mono_set (Ioi_subset_Ioi zero_le_one))]
  rw [hJσ]
  gcongr ?_ + ?_
  · calc ∫ t in Ioc 0 1, t ^ (σ - 1) * ‖F t‖ ≤ ∫ t in Ioc 0 1, t ^ (σ₀ - 1) * ‖F t‖ := by
          refine setIntegral_mono_on ((hint σ).mono_set Ioc_subset_Ioi_self)
            ((hint σ₀).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) (norm_nonneg _)
      _ ≤ ∫ t in Ioi 0, t ^ (σ₀ - 1) * ‖F t‖ := by
          refine setIntegral_mono_set (hint σ₀) ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
          exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hnn σ₀))
  · have hp2 : -p / 2 < 0 := by linarith
    have hbound : ∀ t ∈ Ioi (1 : ℝ), t ^ (σ - 1) * ‖F t‖ ≤
        M * n ! * (2 / p) ^ n * Real.exp (-p / 2 * t) := by
      intro t ht
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := by linarith
      have h1 : t ^ (σ - 1) ≤ t ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le ht1.le
          (by have := Nat.le_ceil σ; linarith)
      have h2 : t ^ n ≤ n ! * (2 / p) ^ n * Real.exp (p / 2 * t) := by
        have := Real.pow_div_factorial_le_exp (x := p / 2 * t) (by positivity) n
        rw [div_le_iff₀ (by positivity)] at this
        calc (t : ℝ) ^ n = (2 / p) ^ n * (p / 2 * t) ^ n := by
              rw [← mul_pow]; congr 1; field_simp
          _ ≤ (2 / p) ^ n * (Real.exp (p / 2 * t) * n !) := by gcongr
          _ = n ! * (2 / p) ^ n * Real.exp (p / 2 * t) := by ring
      have h3 := hdecay t ht1
      calc t ^ (σ - 1) * ‖F t‖ ≤ (n ! * (2 / p) ^ n * Real.exp (p / 2 * t)) *
            (M * Real.exp (-p * t)) := by
            gcongr
            exact h1.trans h2
        _ = M * n ! * (2 / p) ^ n * (Real.exp (p / 2 * t) * Real.exp (-p * t)) := by ring
        _ = M * n ! * (2 / p) ^ n * Real.exp (-p / 2 * t) := by
            rw [← Real.exp_add]; congr 2; ring
    calc ∫ t in Ioi 1, t ^ (σ - 1) * ‖F t‖
        ≤ ∫ t in Ioi (1 : ℝ), M * n ! * (2 / p) ^ n * Real.exp (-p / 2 * t) := by
          refine setIntegral_mono_on ((hint σ).mono_set (Ioi_subset_Ioi zero_le_one))
            ((integrableOn_exp_mul_Ioi hp2 1).const_mul _) measurableSet_Ioi hbound
      _ = M * n ! * (2 / p) ^ n * (Real.exp (-p / 2) * (2 / p)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi hp2]
          congr 1
          field_simp
      _ ≤ M * n ! * (2 / p) ^ (n + 1) := by
          have : Real.exp (-p / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h0 : 0 ≤ M * n ! * (2 / p) ^ n * (2 / p) := by positivity
          calc M * n ! * (2 / p) ^ n * (Real.exp (-p / 2) * (2 / p))
              = (M * n ! * (2 / p) ^ n * (2 / p)) * Real.exp (-p / 2) := by ring
            _ ≤ (M * n ! * (2 / p) ^ n * (2 / p)) * 1 := by gcongr
            _ = M * n ! * (2 / p) ^ (n + 1) := by rw [pow_succ]; ring


/-- Exponential decay of the modified theta kernel of `ζ` on `(1, ∞)`. -/
theorem f_modif_decay : ∃ p M : ℝ, 0 < p ∧ 0 ≤ M ∧ ∀ t : ℝ, 1 < t →
    ‖(hurwitzEvenFEPair 0).f_modif t‖ ≤ M * Real.exp (-p * t) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hc
  set T' := max T 1
  have hcont : ContinuousOn (fun t => evenKernel 0 t - 1) (Icc 1 T') :=
    ((continuousOn_evenKernel 0).mono fun t ht => lt_of_lt_of_le one_pos ht.1).sub
      continuousOn_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨p, max c 0 + max B 0 * Real.exp (p * T'), hp, by positivity, fun t ht => ?_⟩
  have hF : (hurwitzEvenFEPair 0).f_modif t = ((evenKernel 0 t - 1 : ℝ) : ℂ) := by
    simp [WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator_of_mem (show t ∈ Ioi 1 from ht),
      Set.indicator_of_notMem (show t ∉ Ioo 0 1 from fun h => by linarith [h.2])]
  rw [hF, norm_real]
  have hE : 0 < Real.exp (-p * t) := Real.exp_pos _
  by_cases htT : T ≤ t
  · have h1 := hT t htT
    simp only [ite_true, Real.norm_eq_abs, abs_of_pos hE] at h1
    have h2 : 0 ≤ max B 0 * Real.exp (p * T') * Real.exp (-p * t) := by positivity
    calc ‖evenKernel 0 t - 1‖ ≤ c * Real.exp (-p * t) := h1
      _ ≤ max c 0 * Real.exp (-p * t) := by gcongr; exact le_max_left _ _
      _ ≤ (max c 0 + max B 0 * Real.exp (p * T')) * Real.exp (-p * t) := by nlinarith
  · push Not at htT
    have hmem : t ∈ Icc 1 T' := ⟨ht.le, htT.le.trans (le_max_left _ _)⟩
    have h1 := hB t hmem
    have h3 : 1 ≤ Real.exp (p * T') * Real.exp (-p * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [hmem.2]
    have h4 : 0 ≤ max c 0 * Real.exp (-p * t) := by positivity
    calc ‖evenKernel 0 t - 1‖ ≤ max B 0 := h1.trans (le_max_left _ _)
      _ ≤ max B 0 * (Real.exp (p * T') * Real.exp (-p * t)) := le_mul_of_one_le_right
          (le_max_right _ _) h3
      _ ≤ (max c 0 + max B 0 * Real.exp (p * T')) * Real.exp (-p * t) := by nlinarith

/-- `n! ≤ exp (2 X^{3/2})` for `n ≤ X`, `1 ≤ X`. -/
theorem factorial_le_exp {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : (n : ℝ) ≤ X) :
    (n ! : ℝ) ≤ Real.exp (2 * X ^ (3 / 2 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hlog : Real.log X ≤ 2 * X ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hX0.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX
  calc (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ X ^ n := pow_le_pow_left₀ (Nat.cast_nonneg n) hn n
    _ = Real.exp (n * Real.log X) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hX0 n)]
    _ ≤ Real.exp (X * (2 * X ^ (1 / 2 : ℝ))) := by
        gcongr
    _ = Real.exp (2 * X ^ (3 / 2 : ℝ)) := by
        congr 1
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hX0, Real.rpow_one]
        ring

theorem self_le_rpow_three_halves {X : ℝ} (hX : 1 ≤ X) : X ≤ X ^ (3 / 2 : ℝ) := by
  calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
    _ ≤ X ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

/-- `c^(n+1) ≤ exp (2 log c · X^{3/2})` for `1 ≤ c`, `n ≤ X`, `1 ≤ X`. -/
theorem pow_succ_le_exp {X c : ℝ} (hX : 1 ≤ X) (hc : 1 ≤ c) {n : ℕ} (hn : (n : ℝ) ≤ X) :
    c ^ (n + 1) ≤ Real.exp (2 * Real.log c * X ^ (3 / 2 : ℝ)) := by
  have hc0 : 0 < c := by linarith
  have hl : 0 ≤ Real.log c := Real.log_nonneg hc
  calc c ^ (n + 1) = Real.exp ((n + 1 : ℕ) * Real.log c) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hc0 _)]
    _ ≤ Real.exp (2 * Real.log c * X ^ (3 / 2 : ℝ)) := by
        rw [Real.exp_le_exp]
        have h1 := self_le_rpow_three_halves hX
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * X ^ (3 / 2 : ℝ) := by push_cast; linarith
        have := mul_le_mul_of_nonneg_right h2 hl
        linarith

end XiGrowth

end Kerr.Hadamard

namespace Kerr.ZetaClassical
open Kerr.ZetaBasic Kerr.Hadamard HurwitzZeta

theorem xiEntire_eq_mellin (s : ℂ) :
    xiEntire s = s * (s - 1) * (mellin (hurwitzEvenFEPair 0).f_modif (s / 2) / 2) + 1 := rfl

theorem differentiable_xiEntire : Differentiable ℂ xiEntire := by
  have := ((differentiable_id.mul (differentiable_id.sub_const (1 : ℂ))).mul
    differentiable_completedZeta₀).add_const (1 : ℂ)
  exact this

theorem xiEntire_zero : xiEntire 0 = 1 := by simp [xiEntire]

theorem xiEntire_one_sub (s : ℂ) : xiEntire (1 - s) = xiEntire s := by
  unfold xiEntire
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- `ξ = s(s−1) Γℝ(s) ζ(s)` away from `0, 1` and the poles of `Γℝ`. -/
theorem xiEntire_eq_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hG : Gammaℝ s ≠ 0) :
    xiEntire s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  unfold xiEntire
  field_simp
  ring

/-- Growth of `ξ` on `Re s ≥ 1/2`: `‖ξ(s)‖ ≤ exp (C (1 + ‖s‖)^{3/2})`. -/
theorem norm_xiEntire_le_of_half_le_re : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s : ℂ, 1 / 2 ≤ s.re →
    ‖xiEntire s‖ ≤ Real.exp (C₁ * (1 + ‖s‖) ^ (3 / 2 : ℝ)) := by
  obtain ⟨p, M, hp, hM, hdec⟩ := f_modif_decay
  have hconv : ∀ s : ℂ, MellinConvergent (hurwitzEvenFEPair 0).f_modif s := fun s =>
    ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin s).1
  obtain ⟨J₀, hJ₀, hJ⟩ := norm_mellin_le_of_decay hconv hp hM hdec (1 / 4)
  set c := max (2 / p) 1 with hcdef
  have hc1 : 1 ≤ c := le_max_right _ _
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hlJ : 0 ≤ Real.log (J₀ + M + 1) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (J₀ + M + 1) + 4 + 2 * Real.log c, by positivity, fun s hs => ?_⟩
  set X := 1 + ‖s‖ with hXdef
  have hX : 1 ≤ X := by linarith [norm_nonneg s]
  set Y := X ^ (3 / 2 : ℝ) with hYdef
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hre : (s / 2).re = s.re / 2 := by simp
  set n := ⌈(s / 2).re⌉₊ with hndef
  have hn : (n : ℝ) ≤ X := by
    have h1 : (n : ℝ) < (s / 2).re + 1 := Nat.ceil_lt_add_one (by rw [hre]; linarith)
    have h2 : s.re ≤ ‖s‖ := Complex.re_le_norm s
    rw [hre] at h1
    linarith [norm_nonneg s]
  have hmel := hJ (s / 2) (by rw [hre]; linarith)
  rw [← hndef] at hmel
  have hfact := factorial_le_exp hX hn
  have hpow : (2 / p) ^ (n + 1) ≤ Real.exp (2 * Real.log c * Y) :=
    (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans (pow_succ_le_exp hX hc1 hn)
  set Q := Real.exp (2 * Y) * Real.exp (2 * Real.log c * Y) with hQdef
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (by positivity)) (Real.one_le_exp_iff.mpr (by positivity))
  have hmel' : ‖mellin (hurwitzEvenFEPair 0).f_modif (s / 2)‖ ≤ (J₀ + M) * Q := by
    refine hmel.trans ?_
    have : (n ! : ℝ) * (2 / p) ^ (n + 1) ≤ Q := mul_le_mul hfact hpow (by positivity) (by positivity)
    nlinarith
  have hss : ‖s * (s - 1)‖ ≤ X ^ 2 := by
    rw [norm_mul, sq]
    have : ‖s - 1‖ ≤ X := (norm_sub_le _ _).trans (by rw [norm_one, hXdef, add_comm])
    exact mul_le_mul (by linarith) this (norm_nonneg _) (by linarith)
  have hX2 : X ^ 2 ≤ Real.exp (2 * Y) := by
    have h1 : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
    have h2 : X ≤ Y := self_le_rpow_three_halves hX
    calc X ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (2 * Y) := Real.exp_le_exp.mpr (by linarith)
  have hE1 : 1 ≤ Real.exp (2 * Y) * Q :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity)) hQ1
  rw [xiEntire_eq_mellin]
  calc ‖s * (s - 1) * (mellin (hurwitzEvenFEPair 0).f_modif (s / 2) / 2) + 1‖
      ≤ ‖s * (s - 1)‖ * (‖mellin (hurwitzEvenFEPair 0).f_modif (s / 2)‖ / 2) + 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_div, norm_one, RCLike.norm_ofNat]
    _ ≤ X ^ 2 * ((J₀ + M) * Q) + 1 := by
        gcongr
        have : 0 ≤ ‖mellin (hurwitzEvenFEPair 0).f_modif (s / 2)‖ := norm_nonneg _
        linarith
    _ ≤ Real.exp (2 * Y) * ((J₀ + M) * Q) + 1 := by gcongr
    _ ≤ (J₀ + M + 1) * (Real.exp (2 * Y) * Q) := by nlinarith
    _ = Real.exp (Real.log (J₀ + M + 1) + (4 + 2 * Real.log c) * Y) := by
        rw [Real.exp_add, Real.exp_log (by linarith), hQdef, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp ((Real.log (J₀ + M + 1) + 4 + 2 * Real.log c) * Y) := by
        rw [Real.exp_le_exp]
        nlinarith

/-- **Order-of-growth bound for `ξ`**: `‖ξ(s)‖ ≤ exp (C (1 + ‖s‖)^{3/2})` on all of `ℂ`
(order `≤ 3/2 < 2`; the true order is `1`). -/
theorem norm_xiEntire_le : ∃ C : ℝ, ∀ s : ℂ,
    ‖xiEntire s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := norm_xiEntire_le_of_half_le_re
  refine ⟨4 * C₁, fun s => ?_⟩
  have hY : 0 ≤ (1 + ‖s‖) ^ (3 / 2 : ℝ) := by positivity
  by_cases hs : 1 / 2 ≤ s.re
  · refine (h s hs).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  · push Not at hs
    rw [← xiEntire_one_sub]
    have h1 := h (1 - s) (by simp; linarith)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have h2 : 1 + ‖1 - s‖ ≤ 2 * (1 + ‖s‖) := by
      have := norm_sub_le (1 : ℂ) s
      rw [norm_one] at this
      linarith [norm_nonneg s]
    have h3 : (1 + ‖1 - s‖) ^ (3 / 2 : ℝ) ≤ 4 * (1 + ‖s‖) ^ (3 / 2 : ℝ) := by
      calc (1 + ‖1 - s‖) ^ (3 / 2 : ℝ) ≤ (2 * (1 + ‖s‖)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * (1 + ‖s‖) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (1 + ‖s‖) ^ (3 / 2 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := by norm_num
    nlinarith

theorem xiEntire_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xiEntire s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [xiEntire]
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; linarith
  have hG := Gammaℝ_ne_zero_of_re_pos (by linarith : 0 < s.re)
  rw [xiEntire_eq_mul hs0 hs1 hG]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG)
    (riemannZeta_ne_zero_of_one_le_re hs)

/-- The zeros of `ξ` are exactly the nontrivial zeros of `ζ`. -/
theorem xiEntire_eq_zero_iff (s : ℂ) : xiEntire s = 0 ↔ IsNonTrivialZero s := by
  constructor
  · intro h
    have h1 : s.re < 1 := by
      by_contra h'; push Not at h'; exact xiEntire_ne_zero_of_one_le_re h' h
    have h0 : 0 < s.re := by
      by_contra h'; push Not at h'
      rw [← xiEntire_one_sub] at h
      exact xiEntire_ne_zero_of_one_le_re (by simp; linarith) h
    refine ⟨?_, h0, h1⟩
    have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at h0; linarith
    have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at h1; linarith
    have hG := Gammaℝ_ne_zero_of_re_pos h0
    rw [xiEntire_eq_mul hs0 hs1 hG] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG)
    · exact h
  · rintro ⟨hz, h0, h1⟩
    have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at h0; linarith
    have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at h1; linarith
    rw [xiEntire_eq_mul hs0 hs1 (Gammaℝ_ne_zero_of_re_pos h0), hz, mul_zero]

/-- At a nontrivial zero, `ξ` and `ζ` vanish to the same order. -/
theorem analyticOrderAt_xiEntire {s : ℂ} (hs : IsNonTrivialZero s) :
    analyticOrderAt xiEntire s = analyticOrderAt riemannZeta s := by
  obtain ⟨_, h0, h1⟩ := hs
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at h1; linarith
  set u : ℂ → ℂ := fun w => w * (w - 1) * Gammaℝ w with hu
  have hopen : {w : ℂ | 0 < w.re ∧ w ≠ 1} ∈ 𝓝 s :=
    ((isOpen_lt continuous_const continuous_re).inter isOpen_ne).mem_nhds ⟨h0, hs1⟩
  have hev : xiEntire =ᶠ[𝓝 s] u * riemannZeta := by
    filter_upwards [hopen] with w hw
    have hw0 : w ≠ 0 := by intro h; rw [h, zero_re] at hw; exact lt_irrefl _ hw.1
    rw [Pi.mul_apply, xiEntire_eq_mul hw0 hw.2 (Gammaℝ_ne_zero_of_re_pos hw.1)]
  have hGa : AnalyticAt ℂ Gammaℝ s := by
    have h := (differentiable_Gammaℝ_inv.analyticAt s).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0))
    have e : (fun w : ℂ => (Gammaℝ w)⁻¹)⁻¹ = Gammaℝ := by funext w; simp
    rwa [e] at h
  have hua : AnalyticAt ℂ u s := by
    have : AnalyticAt ℂ (fun w : ℂ => w * (w - 1)) s := by fun_prop
    exact this.mul hGa
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at h0; linarith
  have hu0 : u s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos h0)
  have hza : AnalyticAt ℂ riemannZeta s := analyticOnNhd_riemannZeta s hs1
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hua hza,
    hua.analyticOrderAt_eq_zero.mpr hu0, zero_add]

/-- The zeros of `ξ`, listed with multiplicity, are indexed by `ZeroIndex` (stated for the
underlying sigma type). -/
theorem encard_zeroIndex_fiber (z : ℂ) :
    {i : (Σ ρ : {ρ : ℂ // IsNonTrivialZero ρ}, Fin (zeroMultiplicity ρ.1)) | i.1.1 = z}.encard =
      analyticOrderAt xiEntire z := by
  by_cases hz : IsNonTrivialZero z
  · rw [analyticOrderAt_xiEntire hz]
    have hfin : analyticOrderAt xiEntire z ≠ ⊤ := by
      rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
        (fun w => differentiable_xiEntire.analyticAt w)]
      intro h
      have := congrFun h 0
      rw [xiEntire_zero] at this
      exact one_ne_zero this
    rw [analyticOrderAt_xiEntire hz] at hfin
    set mk : Fin (zeroMultiplicity z) →
        (Σ ρ : {ρ : ℂ // IsNonTrivialZero ρ}, Fin (zeroMultiplicity ρ.1)) :=
      fun k => ⟨⟨z, hz⟩, k⟩ with hmk
    have hset : {i : (Σ ρ : {ρ : ℂ // IsNonTrivialZero ρ}, Fin (zeroMultiplicity ρ.1)) |
        i.1.1 = z} = Set.range mk := by
      ext ⟨⟨w, hw⟩, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_range, hmk]
      constructor
      · rintro rfl; exact ⟨k, rfl⟩
      · rintro ⟨k', h⟩
        have := congrArg (fun i : (Σ ρ : {ρ : ℂ // IsNonTrivialZero ρ},
          Fin (zeroMultiplicity ρ.1)) => i.1.1) h
        exact this.symm
    have hinj : Function.Injective mk := by
      intro a b h
      simp only [hmk, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
      exact h
    rw [hset, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      zeroMultiplicity, ENat.natCast_toNat hfin]
  · have hset : {i : (Σ ρ : {ρ : ℂ // IsNonTrivialZero ρ}, Fin (zeroMultiplicity ρ.1)) |
        i.1.1 = z} = ∅ := by
      ext ⟨⟨w, hw⟩, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hz hw
    have hne : xiEntire z ≠ 0 := fun h => hz ((xiEntire_eq_zero_iff z).mp h)
    rw [hset, Set.encard_empty,
      ((differentiable_xiEntire.analyticAt z).analyticOrderAt_eq_zero).mpr hne]

/-- **Hadamard factorization of `ξ(s) = s(s−1)Λ(s)`** (the target `Hadamard_statement`). -/
theorem hadamard_xi : Hadamard_statement := by
  obtain ⟨C, hC⟩ := norm_xiEntire_le
  exact hadamard_of_growth differentiable_xiEntire (by rw [xiEntire_zero]; exact one_ne_zero)
    (by norm_num : (3 / 2 : ℝ) < 2) hC (fun i : ZeroIndex => i.1.1) encard_zeroIndex_fiber

end Kerr.ZetaClassical
