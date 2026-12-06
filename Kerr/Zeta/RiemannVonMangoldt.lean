import Kerr.Zeta.ClassicalResults
import Kerr.PNT.ResidueCalcOnRectangles
import Kerr.PNT.ZetaBounds
import Kerr.Spectral.RiemannSiegelThetaRoot

/-!
# The Riemann–von Mangoldt formula

This module proves the two formalization targets stated in `Kerr.Zeta.ClassicalResults`
(their definitions are used unchanged):

* `riemannVonMangoldt : RiemannVonMangoldt_statement`, i.e.
  `∃ C > 0, ∀ T ≥ 2, |ZeroCount T - mainTerm T| ≤ C * log T` (proved with `C = 30`);
* `zeroCount_asymptotic : ZeroCount_asymptotic_statement`, i.e. `ZeroCount T / mainTerm T → 1`.

Here `ZeroCount T` counts the nontrivial zeros `ρ` (`ζ ρ = 0`, `0 < Re ρ < 1`) with
`0 < Im ρ ≤ T`, each with multiplicity `zeroMultiplicity ρ` (the order of vanishing of `ζ`), and
`mainTerm T = (T/2π) log(T/2π) − T/2π`. Everything is proved; no hypotheses are added.

## What was reused (survey)
* Mathlib: Jensen's inequality `AnalyticOnNhd.sum_divisor_le`; Cauchy's theorem on rectangles
  `integral_boundary_rect_eq_zero_of_differentiableOn`; `completedRiemannZeta₀`,
  `completedRiemannZeta_conj`, `riemannZeta_conj`, `Gammaℝ`, `Gammaℝ_conj`; sum–integral
  comparison `AntitoneOn.integral_le_sum` / `AntitoneOn.sum_le_integral`. Mathlib (v4.35) has no
  complex Stirling formula and no argument principle.
* `Kerr.PNT.ResidueCalcOnRectangles` (copied PrimeNumberTheoremAnd): the residue theorem for simple
  poles on rectangles, `RectangleIntegral'_eq_sumResiduesIn`.
* `Kerr.PNT.ZetaBounds`: `Zeta0EqZeta`, `ZetaBnd_aux1b` (first-order Euler–Maclaurin for `ζ`).
* `Kerr.Spectral.RiemannSiegelThetaRoot`: `ArgSeries.Sarg`, a series that is an argument of
  `Γ(1/4 + iy)` (`ArgSeries.Gamma_polar`, from Euler's limit formula).
* `Kerr.Zeta.ClassicalResults`: no zeros with `0 < Re s < 1`, `|Im s| < 14`
  (`zeta_ne_zero_strip_lt_fourteen`); finiteness `zerosUpTo_finite`, `zeroCountSet_finite`.

## Lemma chain
* **A.** `abs_im_integral_div_le` (Backlund): if `φ ≠ 0` on `[a, b]` and the zeros of `Re φ` in
  `(a, b)` lie in a finite set `S`, then `|Im ∫ φ'/φ| ≤ (#S + 1) π`.
  `hasDerivAt_of_polar`: a continuous argument `A` of `g` has derivative `Im (g'/g)`.
* **B.** `Sarg_bounds`, `abs_Sarg_sub_le`: `|Sarg y − (y log y − y)| ≤ 2` for `y ≥ 1`
  (the phase of `Γ(1/4 + iy)`; sum–integral comparison for `arctan (y/(k + 1/4))`), and
  continuity of `Sarg` (`continuousOn_Sarg`).
* **C.** `rectangleIntegral'_logDeriv`: argument principle on rectangles for entire functions
  (zeros of order `m` are simple poles of `f'/f` with residue `m`). Riemann's `xi`
  (`ξ(s) = s(s−1)Λ₀(s) + 1 = s(s−1)Λ(s)`): entire, `ξ(1−s) = ξ(s)`, `ξ(s̄) = ξ(s)‾`, zeros =
  nontrivial zeros of `ζ` with the same orders (`analyticOrderAt_xi`).
* **D.** `im_rectangleIntegral_eq`, `im_LInt_eq_pi_mul_zeroCount`: for `T > 0` not an ordinate,
  `π N(T) = Im ∫_L ξ'/ξ`, `L : 2 → 2 + iT → 1/2 + iT` (rectangle `[−1, 2] × [0, T]`, reduced to
  `L` by the two symmetries).
* **E.** `im_LInt_xi_split`: on `L`, `ξ'/ξ = 1/s + 1/(s−1) + Γℝ'/Γℝ + ζ'/ζ`.
  `abs_im_LInt_inv_le`, `abs_im_LInt_inv_sub_one_le`: the first two contribute at most `π` each.
  `im_LInt_Gammaℝ`: the `Γℝ` part is exactly `Sarg(T/2) − (T/2) log π` (Cauchy deformation to
  `Re s = 1/2`, then lifting with `Gammaℝ_polar`).
  `abs_im_LInt_logDeriv_zeta_le`: the `ζ` part is at most `π + (q + 1) π`, `q` = number of zeros
  of `x ↦ Re ζ(x + iT)` on `(1/2, 2)` (`Re ζ ≥ 1/3` on `Re s ≥ 2`, `one_third_le_re_zeta`).
* **F.** `exists_finset_re_zeta_zeros`: `q ≤ log(3(27 + 4T)) / log(7/6)`, by Jensen for
  `g(z) = (ζ(z + iT) + ζ(z − iT))/2` (`= Re ζ(x + iT)` on the real axis) on the discs about `2` of
  radii `3/2 < 7/4`, with `norm_zeta_le`: `‖ζ s‖ ≤ 19 + 4|Im s|` for `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1`.
* **G.** `abs_zeroCount_sub_mainTerm_le_of_notOrdinate` (`T ≥ 14`, not an ordinate);
  `exists_notOrdinate_above` (move up to a non-ordinate `T' ∈ (T, T+1]` with the same count);
  `zeroCount_eq_zero_of_lt_fourteen`; then `riemannVonMangoldt` and `zeroCount_asymptotic`.

-/

noncomputable section
open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

namespace Kerr.RvM
open Kerr.ZetaBasic Kerr.ZetaClassical
open Kerr.AlphaStarDerivation.ArgSeries


/-! ### A. Two real-variable lemmas on `Im ∫ φ'/φ` -/

/-- If `Re φ ≥ 0` and `φ ≠ 0` on `[a, b]`, then `|Im ∫_a^b φ'/φ| ≤ π`
(`log ∘ φ` is a primitive; both endpoint arguments lie in `[-π/2, π/2]`). -/
theorem abs_im_integral_div_le_pi_of_re_nonneg {φ φ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hφ' : ContinuousOn φ' (Icc a b))
    (hne : ∀ x ∈ Icc a b, φ x ≠ 0) (hre : ∀ x ∈ Icc a b, 0 ≤ (φ x).re) :
    |(∫ x in a..b, φ' x / φ x).im| ≤ π := by
  have hslit : ∀ x ∈ Icc a b, φ x ∈ slitPlane := by
    intro x hx
    rw [mem_slitPlane_iff]
    rcases (hre x hx).lt_or_eq with h | h
    · exact Or.inl h
    · right; intro him; apply hne x hx; exact Complex.ext (by simp [← h]) (by simp [him])
  have hφc : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun x => Complex.log (φ x)) (Icc a b) :=
    fun x hx => ((continuousAt_clog (hslit x hx)).comp (hφ x hx).continuousAt).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun x => Complex.log (φ x)) (φ' x / φ x) x := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    exact ((Complex.hasDerivAt_log (hslit x hx')).comp x (hφ x hx')).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x => φ' x / φ x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hφ'.div hφc hne
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint, sub_im, log_im, log_im]
  have h1 := abs_arg_le_pi_div_two_iff.mpr (hre b ⟨hab, le_rfl⟩)
  have h2 := abs_arg_le_pi_div_two_iff.mpr (hre a ⟨le_rfl, hab⟩)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- No interior zero of `Re φ`: then `|Im ∫_a^b φ'/φ| ≤ π`. -/
theorem abs_im_integral_div_le_pi {φ φ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hφ' : ContinuousOn φ' (Icc a b))
    (hne : ∀ x ∈ Icc a b, φ x ≠ 0) (hre : ∀ x ∈ Ioo a b, (φ x).re ≠ 0) :
    |(∫ x in a..b, φ' x / φ x).im| ≤ π := by
  rcases hab.lt_or_eq with hab' | rfl
  swap; · simp [Real.pi_pos.le]
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hφc : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  -- sign of `Re φ` on `[a, b]` is that at `m`
  have key : ∀ (ψ : ℝ → ℂ), ContinuousOn ψ (Icc a b) → (∀ x ∈ Ioo a b, (ψ x).re ≠ 0) →
      0 < (ψ m).re → ∀ x ∈ Icc a b, 0 ≤ (ψ x).re := by
    intro ψ hψc hψre hpos x hx
    by_contra hneg
    push Not at hneg
    have hsub : uIcc x m ⊆ Icc a b := uIcc_subset_Icc hx (Ioo_subset_Icc_self hm)
    have hc : ContinuousOn (fun y => (ψ y).re) (uIcc x m) :=
      (continuous_re.comp_continuousOn hψc).mono hsub
    have h0 : (0 : ℝ) ∈ uIcc (ψ x).re (ψ m).re := by
      rw [mem_uIcc]; left; exact ⟨hneg.le, hpos.le⟩
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_uIcc hc h0
    have hcx : c ≠ x := by rintro rfl; simp at hc2; linarith
    have hcm : c ≠ m := by rintro rfl; simp at hc2; linarith
    have hcI : c ∈ Ioo a b := by
      rcases le_total x m with hxm | hxm
      · rw [uIcc_of_le hxm] at hc1
        exact ⟨lt_of_le_of_lt hx.1 (lt_of_le_of_ne hc1.1 (Ne.symm hcx)),
          lt_of_lt_of_le (lt_of_le_of_ne hc1.2 hcm) (le_of_lt hm.2)⟩
      · rw [uIcc_of_ge hxm] at hc1
        exact ⟨lt_of_lt_of_le hm.1 (le_of_lt (lt_of_le_of_ne hc1.1 (Ne.symm hcm))),
          lt_of_lt_of_le (lt_of_le_of_ne hc1.2 hcx) hx.2⟩
    exact hψre c hcI hc2
  rcases (hre m hm).lt_or_gt with hneg | hpos
  · -- replace `φ` by `-φ`
    have h := abs_im_integral_div_le_pi_of_re_nonneg (φ := fun x => -φ x) (φ' := fun x => -φ' x)
      hab'.le (fun x hx => (hφ x hx).neg) hφ'.neg (fun x hx => neg_ne_zero.mpr (hne x hx))
      (key (fun x => -φ x) hφc.neg (fun x hx => by simpa using hre x hx) (by simpa using hneg))
    simpa [neg_div_neg_eq] using h
  · exact abs_im_integral_div_le_pi_of_re_nonneg hab'.le hφ hφ' hne (key φ hφc hre hpos)

/-- **Backlund's lemma.** If `φ ≠ 0` on `[a, b]` and every zero of `Re φ` in `(a, b)` lies in
the finite set `S`, then `|Im ∫_a^b φ'/φ| ≤ (#S + 1) π`. -/
theorem abs_im_integral_div_le {φ φ' : ℝ → ℂ}
    (hφ' : Continuous φ') (hφ : ∀ x, HasDerivAt φ (φ' x) x) :
    ∀ (S : Finset ℝ) {a b : ℝ}, a ≤ b → (∀ x ∈ Icc a b, φ x ≠ 0) →
      (∀ x ∈ Ioo a b, (φ x).re = 0 → x ∈ S) →
      |(∫ x in a..b, φ' x / φ x).im| ≤ (S.card + 1) * π := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro a b hab hne hS
  by_cases hex : ∃ c ∈ Ioo a b, (φ c).re = 0
  · obtain ⟨c, hc, hc0⟩ := hex
    have hcS : c ∈ S := hS c hc hc0
    set S1 := S.filter (· < c)
    set S2 := S.filter (c < ·)
    have hS1 : S1 ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : c ∈ S1 := h ▸ hcS
      simp [S1] at this
    have hS2 : S2 ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : c ∈ S2 := h ▸ hcS
      simp [S2] at this
    have hcard : S1.card + S2.card + 1 ≤ S.card := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; linarith
      have hsub : S1 ∪ S2 ∪ {c} ⊆ S := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · exact (Finset.mem_filter.mp hx).1
        · exact (Finset.mem_filter.mp hx).1
        · exact hcS
      have hdisj2 : Disjoint (S1 ∪ S2) {c} := by
        rw [Finset.disjoint_singleton_right]
        simp [S1, S2]
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton] at this
      exact this
    have h1 := ih S1 hS1 (a := a) (b := c) hc.1.le
      (fun x hx => hne x ⟨hx.1, hx.2.trans hc.2.le⟩)
      (fun x hx h0 => Finset.mem_filter.mpr ⟨hS x ⟨hx.1, hx.2.trans hc.2⟩ h0, hx.2⟩)
    have h2 := ih S2 hS2 (a := c) (b := b) hc.2.le
      (fun x hx => hne x ⟨hc.1.le.trans hx.1, hx.2⟩)
      (fun x hx h0 => Finset.mem_filter.mpr ⟨hS x ⟨hc.1.trans hx.1, hx.2⟩ h0, hx.1⟩)
    have hii : ∀ u v : ℝ, IntervalIntegrable (fun x => φ' x / φ x) volume u v →
        True := fun _ _ _ => trivial
    have hint : ∀ u v, u ∈ Icc a b → v ∈ Icc a b →
        IntervalIntegrable (fun x => φ' x / φ x) volume u v := by
      intro u v hu hv
      apply ContinuousOn.intervalIntegrable
      exact hφ'.continuousOn.div (fun x _ => (hφ x).continuousAt.continuousWithinAt)
        (fun x hx => hne x (uIcc_subset_Icc hu hv hx))
    rw [← integral_add_adjacent_intervals (hint a c ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hc))
      (hint c b (Ioo_subset_Icc_self hc) ⟨hab, le_rfl⟩), add_im]
    calc |(∫ x in a..c, φ' x / φ x).im + (∫ x in c..b, φ' x / φ x).im|
        ≤ |(∫ x in a..c, φ' x / φ x).im| + |(∫ x in c..b, φ' x / φ x).im| := abs_add_le _ _
      _ ≤ (S1.card + 1) * π + (S2.card + 1) * π := add_le_add h1 h2
      _ = ((S1.card + S2.card + 1 : ℕ) + 1) * π := by push_cast; ring
      _ ≤ (S.card + 1) * π := by
          gcongr
  · push Not at hex
    calc _ ≤ π := abs_im_integral_div_le_pi hab (fun x _ => hφ x) hφ'.continuousOn hne hex
      _ ≤ (S.card + 1) * π := by
          have : (1 : ℝ) ≤ S.card + 1 := by linarith [(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
          nlinarith [Real.pi_pos]

/-- **Lifting.** If `g(t) = q(t) e^{i A(t)}` near `t₀` with `q > 0`, `A` continuous at `t₀` and
`g` differentiable at `t₀`, then `A` is differentiable at `t₀` with derivative `Im (g'/g)`. -/
theorem hasDerivAt_of_polar {g : ℝ → ℂ} {g' : ℂ} {A : ℝ → ℝ} {t₀ : ℝ}
    (hg : HasDerivAt g g' t₀) (hA : ContinuousAt A t₀)
    (hpolar : ∀ᶠ t in 𝓝 t₀, ∃ q : ℝ, 0 < q ∧ g t = q * exp (A t * I)) :
    HasDerivAt A (g' / g t₀).im t₀ := by
  obtain ⟨q₀, hq₀, hg₀⟩ := hpolar.self_of_nhds
  set c : ℂ := exp (-(A t₀ : ℂ) * I)
  have hgc₀ : g t₀ * c = q₀ := by
    rw [hg₀]; simp only [c, mul_assoc, ← Complex.exp_add]; ring_nf; simp
  have hslit : g t₀ * c ∈ slitPlane := by rw [hgc₀]; exact ofReal_mem_slitPlane.mpr hq₀
  have hL0 : HasDerivAt Complex.log (g t₀ * c)⁻¹ (g t₀ * c) := Complex.hasDerivAt_log hslit
  have hL : HasDerivAt (fun t => Complex.log (g t * c)) ((g t₀ * c)⁻¹ * (g' * c)) t₀ :=
    HasDerivAt.comp (h₂ := Complex.log) (h := fun t => g t * c) t₀ hL0 (hg.mul_const c)
  have hIm : HasDerivAt (fun t => (Complex.log (g t * c)).im) ((g t₀ * c)⁻¹ * (g' * c)).im t₀ :=
    (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t₀ hL
  have hval : ((g t₀ * c)⁻¹ * (g' * c)).im = (g' / g t₀).im := by
    have hc : c ≠ 0 := Complex.exp_ne_zero _
    congr 1; field_simp
  rw [← hval]
  have hev : ∀ᶠ t in 𝓝 t₀, A t = A t₀ + (Complex.log (g t * c)).im := by
    have hcl : ∀ᶠ t in 𝓝 t₀, |A t - A t₀| < π := by
      have := hA.sub_const (A t₀)
      simp only [sub_self] at this
      have h2 := this.abs
      simp only [abs_zero] at h2
      exact h2.eventually (gt_mem_nhds Real.pi_pos)
    filter_upwards [hcl, hpolar] with t ht ⟨q, hq, hgt⟩
    have hgc : g t * c = q * exp (((A t - A t₀ : ℝ) : ℂ) * I) := by
      rw [hgt]; simp only [c, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
    rw [log_im, hgc, arg_real_mul _ hq, Complex.exp_mul_I, arg_cos_add_sin_mul_I]
    · ring
    · rw [abs_lt] at ht; exact ⟨by linarith, by linarith⟩
  exact (hIm.const_add (A t₀)).congr_of_eventuallyEq hev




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
    convert this using 1
    · ext; simp [div_eq_mul_inv]
    · field_simp
  have h2 := (Real.hasDerivAt_arctan (y / u)).comp u h1
  have h3 := (hasDerivAt_id u).mul h2
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have h4 : HasDerivAt (fun u => u ^ 2 + y ^ 2) (2 * u) u := by
    have := (hasDerivAt_pow 2 u).add_const (y ^ 2)
    simpa using this
  have h5 := (h4.log hpos.ne').const_mul (y / 2)
  have h6 := h3.add h5
  unfold arctanPrim
  convert h6 using 1
  · ext v; simp [Function.comp]
  · have hu2 : u ^ 2 + y ^ 2 ≠ 0 := hpos.ne'
    have hu0 : u ≠ 0 := hu.ne'
    simp only [id, Function.comp_apply]
    field_simp
    ring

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




/-! ### C1. Argument principle on rectangles (for entire functions) -/

/-- Local form of `f'/f` at a zero of finite order `m`: `f'/f = m/(z-ρ) + G` near `ρ`. -/
theorem logDeriv_eventually_eq {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) {m : ℕ}
    (hm : analyticOrderAt f ρ = m) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧ ∀ᶠ z in 𝓝[≠] ρ, logDeriv f z = m / (z - ρ) + G z := by
  obtain ⟨h, hh, hh0, heq⟩ := (hf.analyticOrderAt_eq_natCast).mp hm
  refine ⟨logDeriv h, ?_, ?_⟩
  · exact hh.deriv.div hh hh0
  have h1 : ∀ᶠ z in 𝓝 ρ, ∀ᶠ w in 𝓝 z, f w = (w - ρ) ^ m • h w := heq.eventually_nhds
  have h2 : ∀ᶠ z in 𝓝 ρ, h z ≠ 0 := hh.continuousAt.eventually_ne hh0
  have h3 : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ h z := hh.eventually_analyticAt
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with z hz1 hz2 hz3 hz4
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hz4
  have hfz : f z = (z - ρ) ^ m * h z := by simpa using hz1.self_of_nhds
  have hd : deriv f z = deriv (fun w => (w - ρ) ^ m * h w) z :=
    Filter.EventuallyEq.deriv_eq (by filter_upwards [hz1] with w hw; simpa using hw)
  have hD : HasDerivAt (fun w => (w - ρ) ^ m * h w)
      ((m : ℂ) * (z - ρ) ^ (m - 1) * 1 * h z + (z - ρ) ^ m * deriv h z) z :=
    (((hasDerivAt_id z).sub_const ρ).pow m).mul hz3.differentiableAt.hasDerivAt
  rw [logDeriv_apply, logDeriv_apply, hd, hD.deriv, hfz]
  rcases m with _ | k
  · simp
  · rw [show k + 1 - 1 = k by omega, pow_succ]
    field_simp

/-- At a zero of order `m ≥ 1`, `f'/f` has a simple pole: meromorphic order `-1`. -/
theorem meromorphicOrderAt_logDeriv_of_zero {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) {m : ℕ}
    (hm : analyticOrderAt f ρ = m) (hm1 : m ≠ 0) :
    meromorphicOrderAt (logDeriv f) ρ = -1 ∧ residue (logDeriv f) ρ = m := by
  obtain ⟨G, hG, hev⟩ := logDeriv_eventually_eq hf hm
  have hmero : MeromorphicAt (logDeriv f) ρ :=
    (hf.deriv.meromorphicAt).div hf.meromorphicAt
  constructor
  · show meromorphicOrderAt (logDeriv f) ρ = ((-1 : ℤ) : WithTop ℤ)
    rw [meromorphicOrderAt_eq_int_iff hmero]
    refine ⟨fun z => (m : ℂ) + (z - ρ) * G z, by fun_prop, by simpa using hm1, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzρ
    have : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    rw [hz, smul_eq_mul, zpow_neg_one]
    field_simp
  · apply residue_eq_of_tendsto
    have hc : Tendsto (fun z => (m : ℂ) + (z - ρ) * G z) (𝓝[≠] ρ) (𝓝 ((m : ℂ) + (ρ - ρ) * G ρ)) :=
      ((continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        hG.continuousAt)).tendsto).mono_left nhdsWithin_le_nhds
    rw [sub_self, zero_mul, add_zero] at hc
    refine hc.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzρ
    have : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    rw [hz]
    field_simp

/-- **Argument principle on a rectangle** for an entire function with no zeros on the border:
`(1/2πi) ∮ f'/f = ∑ (orders of the zeros inside)`. -/
theorem rectangleIntegral'_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z w : ℂ}
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hb : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hfin : {s | s ∈ Rectangle z w ∧ f s = 0}.Finite) :
    RectangleIntegral' (logDeriv f) z w =
      ∑ s ∈ hfin.toFinset, ((analyticOrderAt f s).toNat : ℂ) := by
  have han : ∀ x, AnalyticAt ℂ f x := hf.analyticAt
  -- orders are finite
  have hfinord : ∀ x, analyticOrderAt f x ≠ ⊤ := by
    intro x hx
    rw [analyticOrderAt_eq_top] at hx
    have hA : AnalyticOnNhd ℂ f univ := fun y _ => han y
    have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) hx
    exact hb z (Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))) (this (mem_univ z))
  have hmero : ∀ x, MeromorphicAt (logDeriv f) x := fun x =>
    ((han x).deriv.meromorphicAt).div (han x).meromorphicAt
  -- poles = zeros
  have hpole : ∀ x, meromorphicOrderAt (logDeriv f) x < 0 ↔ f x = 0 := by
    intro x
    constructor
    · intro h
      by_contra hx
      have : AnalyticAt ℂ (logDeriv f) x := (han x).deriv.div (han x) hx
      exact absurd h (not_lt.mpr this.meromorphicOrderAt_nonneg)
    · intro hx
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hfinord x)
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact ((han x).analyticOrderAt_eq_zero.mp (by rw [← hm]; rfl)) hx
      rw [(meromorphicOrderAt_logDeriv_of_zero (han x) hm.symm hm0).1]
      decide
  have hset : Rectangle z w ∩ {x | meromorphicOrderAt (logDeriv f) x < 0} =
      ↑hfin.toFinset := by
    ext x; simp [hpole]
  rw [RectangleIntegral'_eq_sumResiduesIn hzw hzw' (fun x _ => hmero x) ?_ ?_ ?_]
  · rw [sumResiduesIn, hset]
    refine (Finset.tsum_subtype hfin.toFinset (fun x => residue (logDeriv f) x)).trans ?_
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hfinord x)
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact ((han x).analyticOrderAt_eq_zero.mp (by rw [← hm]; rfl)) hx.2
    rw [(meromorphicOrderAt_logDeriv_of_zero (han x) hm.symm hm0).2, ← hm]
    rfl
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact hb x hx ((hpole x).mp hx')
  · rw [hset]; exact Finset.finite_toSet _
  · intro x _
    by_cases hx : f x = 0
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hfinord x)
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact ((han x).analyticOrderAt_eq_zero.mp (by rw [← hm]; rfl)) hx
      rw [(meromorphicOrderAt_logDeriv_of_zero (han x) hm.symm hm0).1]
      exact le_rfl
    · exact le_trans (by decide) ((han x).deriv.div (han x) hx).meromorphicOrderAt_nonneg




/-! ### C2. Riemann's `ξ` -/

/-- Riemann's `ξ` (normalised without the factor `1/2`): `ξ(s) = s(s-1)Λ₀(s) + 1`, which equals
`s(s-1)Λ(s)` for `s ≠ 0, 1` (`Λ` = Mathlib's `completedRiemannZeta`). Entire. -/
def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp
  ring

theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  by_cases h0 : s = 0
  · subst h0; simp [xi]
  by_cases h1 : s = 1
  · subst h1; simp [xi]
  have h0' : conj s ≠ 0 := by simpa using h0
  have h1' : conj s ≠ 1 := by intro h; apply h1; simpa using congrArg conj h
  rw [xi_eq_completed h0 h1, xi_eq_completed h0' h1', completedRiemannZeta_conj]
  simp [map_mul, map_sub]

theorem xi_eq_zeta {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  have := Gammaℝ_ne_zero_of_re_pos hs
  field_simp

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp [xi]
  rw [xi_eq_zeta (by linarith) h1]
  have h0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_le_re hs)

theorem xi_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : xi s ≠ 0 := by
  rw [← xi_one_sub]
  exact xi_ne_zero_of_one_le_re (by simp; linarith)

theorem xi_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    xi s = 0 ↔ riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  rw [xi_eq_zeta h0 hs1]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exfalso
      exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos h0) h
    · exact h
  · intro h; rw [h, mul_zero]

theorem differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  convert h using 1
  funext t; simp

theorem analyticAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact DifferentiableOn.analyticAt (fun z hz => (differentiableAt_Gammaℝ hz).differentiableWithinAt)
    (hopen.mem_nhds hs)

theorem analyticAt_riemannZeta' {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  exact DifferentiableOn.analyticAt
    (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    (isOpen_ne.mem_nhds hs)

theorem xi_eventuallyEq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi =ᶠ[𝓝 s] fun t => t * (t - 1) * Gammaℝ t * riemannZeta t := by
  have hopen : IsOpen {t : ℂ | 0 < t.re ∧ t ≠ 1} :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ne
  filter_upwards [hopen.mem_nhds ⟨hs, h1⟩] with t ht
  exact xi_eq_zeta ht.1 ht.2

/-- Multiplicities: in `Re s > 0`, `s ≠ 1`, `ξ` and `ζ` vanish to the same order. -/
theorem analyticOrderAt_xi {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    analyticOrderAt xi s = analyticOrderAt riemannZeta s := by
  rw [analyticOrderAt_congr (xi_eventuallyEq hs h1)]
  have hA : AnalyticAt ℂ (fun t => t * (t - 1) * Gammaℝ t) s := by
    have := analyticAt_Gammaℝ hs
    fun_prop
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hne : s * (s - 1) * Gammaℝ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs)
  have := analyticOrderAt_mul hA (analyticAt_riemannZeta' h1)
  rw [show (fun t => t * (t - 1) * Gammaℝ t * riemannZeta t) =
    (fun t => t * (t - 1) * Gammaℝ t) * riemannZeta from rfl, this,
    hA.analyticOrderAt_eq_zero.mpr hne, zero_add]

/-- `ξ'/ξ (1 - s) = -ξ'/ξ (s)`. -/
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = -logDeriv xi s := by
  have h1 : HasDerivAt (fun t : ℂ => 1 - t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have hd : HasDerivAt (xi ∘ (fun t : ℂ => 1 - t)) (deriv xi (1 - s) * (-1)) s :=
    HasDerivAt.comp s (differentiable_xi (1 - s)).hasDerivAt h1
  have he : (xi ∘ (fun t : ℂ => 1 - t)) = xi := funext xi_one_sub
  rw [he] at hd
  rw [logDeriv_apply, logDeriv_apply, xi_one_sub, hd.deriv]
  ring

/-- `ξ'/ξ (conj s) = conj (ξ'/ξ s)`. -/
theorem logDeriv_xi_conj (s : ℂ) : logDeriv xi (conj s) = conj (logDeriv xi s) := by
  have hd := (differentiable_xi s).hasDerivAt.conj_conj
  have he : (⇑(starRingEnd ℂ) ∘ xi ∘ ⇑(starRingEnd ℂ)) = xi := by
    funext t; simp [xi_conj]
  rw [he] at hd
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, xi_conj, map_div₀]

/-! ### D. Symmetric reduction of the rectangle integral -/

/-- The path integral along `L : 2 → 2 + iT → 1/2 + iT`. -/
def LInt (H : ℂ → ℂ) (T : ℝ) : ℂ :=
  I * (∫ y in (0 : ℝ)..T, H (2 + y * I)) - ∫ x in (1 / 2 : ℝ)..2, H (x + T * I)

theorem continuousAt_logDeriv_xi {s : ℂ} (hs : xi s ≠ 0) : ContinuousAt (logDeriv xi) s := by
  have h := ((differentiable_xi.analyticAt s).deriv.div (differentiable_xi.analyticAt s) hs)
  exact h.continuousAt

/-- `Im ∮_{[-1,2]×[0,T]} ξ'/ξ = 2 Im ∫_L ξ'/ξ`, by `ξ(1-s) = ξ(s)` and `ξ(s̄) = ξ(s)‾`. -/
theorem im_rectangleIntegral_eq {T : ℝ} (htop : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 2 → xi (x + T * I) ≠ 0) :
    (RectangleIntegral (logDeriv xi) (-1) (2 + T * I)).im = 2 * (LInt (logDeriv xi) T).im := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + T * I) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ y in (0 : ℝ)..T, logDeriv xi (2 + y * I) := ⟨_, rfl⟩
  have hreal : ∀ x : ℝ, logDeriv xi x = conj (logDeriv xi x) := by
    intro x
    have := logDeriv_xi_conj (x : ℂ)
    rw [conj_ofReal] at this
    exact this
  have hbot : (∫ x in (-1 : ℝ)..2, logDeriv xi (x + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    have e : ∫ x in (-1 : ℝ)..2, logDeriv xi (x + ((0 : ℝ) : ℂ) * I) =
        conj (∫ x in (-1 : ℝ)..2, logDeriv xi (x + ((0 : ℝ) : ℂ) * I)) := by
      rw [← intervalIntegral_conj]
      congr 1; funext x; simp only [ofReal_zero, zero_mul, add_zero]; exact hreal x
    have := congrArg Complex.im e
    rw [conj_im] at this
    linarith
  have hcontTop : ContinuousOn (fun x : ℝ => logDeriv xi (x + T * I)) (Icc (-1) 2) := by
    intro x hx
    exact (ContinuousAt.comp (g := logDeriv xi) (f := fun x : ℝ => (x : ℂ) + T * I)
      (continuousAt_logDeriv_xi (htop x hx)) (by fun_prop)).continuousWithinAt
  have hint : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 2 → b ∈ Icc (-1 : ℝ) 2 →
      IntervalIntegrable (fun x : ℝ => logDeriv xi (x + T * I)) volume a b := by
    intro a b ha hb
    exact (hcontTop.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have htopsplit : ∫ x in (-1 : ℝ)..2, logDeriv xi (x + T * I) = -conj A + A := by
    rw [← integral_add_adjacent_intervals (hint (-1) (1 / 2) (by norm_num) (by norm_num))
      (hint (1 / 2) 2 (by norm_num) (by norm_num)), hA]
    congr 1
    have e : ∀ x : ℝ, logDeriv xi (x + T * I) = -conj (logDeriv xi (((1 - x : ℝ) : ℂ) + T * I)) := by
      intro x
      have h1 : (x : ℂ) + T * I = 1 - conj (((1 - x : ℝ) : ℂ) + T * I) := by
        apply Complex.ext
        · simp
        · simp
      rw [h1, logDeriv_xi_one_sub, logDeriv_xi_conj]
    calc ∫ x in (-1 : ℝ)..(1 / 2), logDeriv xi (x + T * I)
        = ∫ x in (-1 : ℝ)..(1 / 2), -conj (logDeriv xi (((1 - x : ℝ) : ℂ) + T * I)) :=
          intervalIntegral.integral_congr (fun x _ => e x)
      _ = -conj (∫ x in (-1 : ℝ)..(1 / 2), logDeriv xi (((1 - x : ℝ) : ℂ) + T * I)) := by
          rw [intervalIntegral.integral_neg, intervalIntegral_conj]
      _ = -conj (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + T * I)) := by
          rw [intervalIntegral.integral_comp_sub_left
            (fun u : ℝ => logDeriv xi ((u : ℂ) + T * I)) 1]
          norm_num
  have hleft : ∫ y in (0 : ℝ)..T, logDeriv xi (((-1 : ℂ).re : ℂ) + y * I) = -conj B := by
    rw [hB, ← intervalIntegral_conj, ← intervalIntegral.integral_neg]
    congr 1; funext y
    have h1 : (((-1 : ℂ).re : ℂ) + y * I) = 1 - conj (2 + y * I) := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [h1, logDeriv_xi_one_sub, logDeriv_xi_conj]
  have key : LInt (logDeriv xi) T = I * B - A := by rw [hA, hB]; rfl
  rw [key]
  unfold RectangleIntegral HIntegral VIntegral
  have e1 : ((-1 : ℂ).im) = 0 := by simp
  have e2 : ((2 : ℂ) + T * I).re = 2 := by simp
  have e3 : ((2 : ℂ) + T * I).im = T := by simp
  have e4 : ((-1 : ℂ).re) = -1 := by simp
  rw [e1, e2, e3, hleft]
  rw [e4, htopsplit]
  have e5 : (fun y : ℝ => logDeriv xi (((2 : ℝ) : ℂ) + y * I)) = fun y : ℝ => logDeriv xi (2 + y * I) := by
    funext y; norm_num
  rw [e5, ← hB]
  simp only [sub_im, add_im, smul_eq_mul, mul_im, I_re, I_im, neg_im, conj_im, conj_re,
    zero_mul, one_mul, zero_add, mul_neg, neg_neg] at hbot ⊢
  linarith



/-! ### D2. `π N(T) = Im ∫_L ξ'/ξ` -/

theorem isNonTrivialZero_of_xi_eq_zero {s : ℂ} (hs : xi s = 0) : IsNonTrivialZero s := by
  have h0 : 0 < s.re := by
    by_contra h; push Not at h; exact xi_ne_zero_of_re_nonpos h hs
  have h1 : s.re < 1 := by
    by_contra h; push Not at h; exact xi_ne_zero_of_one_le_re h hs
  exact ⟨(xi_eq_zero_iff h0 h1).mp hs, h0, h1⟩

theorem xi_eq_zero_of_isNonTrivialZero {s : ℂ} (hs : IsNonTrivialZero s) : xi s = 0 :=
  (xi_eq_zero_iff hs.2.1 hs.2.2).mpr hs.1

theorem fourteen_le_abs_im {s : ℂ} (hs : IsNonTrivialZero s) : 14 ≤ |s.im| := by
  by_contra h; push Not at h
  exact zeta_ne_zero_strip_lt_fourteen hs.2.1 hs.2.2 h hs.1

/-- `T` is not the ordinate of a nontrivial zero. -/
def NotOrdinate (T : ℝ) : Prop := ∀ ρ : ℂ, IsNonTrivialZero ρ → ρ.im ≠ T

theorem xi_top_ne_zero {T : ℝ} (hT : NotOrdinate T) (x : ℝ) : xi (x + T * I) ≠ 0 := by
  intro h
  exact hT _ (isNonTrivialZero_of_xi_eq_zero h) (by simp)

theorem zeroCountSet_eq {T : ℝ} (hT0 : 0 ≤ T) :
    {s | s ∈ Rectangle (-1) (2 + T * I) ∧ xi s = 0} =
      {ρ : ℂ | IsNonTrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  ext s
  simp only [Rectangle, mem_ofPred_eq, Complex.mem_reProdIm, neg_re, one_re, neg_im, one_im,
    neg_zero, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
  constructor
  · rintro ⟨⟨_, him⟩, hz⟩
    have hnt := isNonTrivialZero_of_xi_eq_zero hz
    have h14 := fourteen_le_abs_im hnt
    rw [uIcc_of_le hT0] at him
    refine ⟨hnt, lt_of_le_of_ne him.1 ?_, him.2⟩
    intro h0; rw [← h0, abs_zero] at h14; norm_num at h14
  · rintro ⟨hnt, h0, hT'⟩
    refine ⟨⟨?_, ?_⟩, xi_eq_zero_of_isNonTrivialZero hnt⟩
    · rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hnt.2.1], by linarith [hnt.2.2]⟩
    · rw [uIcc_of_le (by linarith)]; exact ⟨h0.le, hT'⟩

/-- **Zero counting via the argument principle**: for `T > 0` not an ordinate,
`Im ∫_L ξ'/ξ = π N(T)`. -/
theorem im_LInt_eq_pi_mul_zeroCount {T : ℝ} (hT0 : 0 < T) (hT : NotOrdinate T) :
    (LInt (logDeriv xi) T).im = π * ZeroCount T := by
  have hzw : ((-1 : ℂ)).re ≤ (2 + T * I).re := by norm_num
  have hzw' : ((-1 : ℂ)).im ≤ (2 + T * I).im := by simpa using hT0.le
  have hb : ∀ s ∈ RectangleBorder (-1) (2 + T * I), xi s ≠ 0 := by
    intro s hs hz
    have hnt := isNonTrivialZero_of_xi_eq_zero hz
    simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, mem_singleton_iff, neg_re,
      one_re, neg_im, one_im, neg_zero, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add] at hs
    rcases hs with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
    · have := fourteen_le_abs_im hnt; rw [h, abs_zero] at this; norm_num at this
    · linarith [hnt.2.1]
    · exact hT s hnt h
    · linarith [hnt.2.2]
  have hset := zeroCountSet_eq hT0.le
  have hfin : {s | s ∈ Rectangle (-1) (2 + T * I) ∧ xi s = 0}.Finite := by
    rw [hset]; exact zeroCountSet_finite T
  have hAP := rectangleIntegral'_logDeriv differentiable_xi hzw hzw' hb hfin
  have hIm := im_rectangleIntegral_eq (fun x _ => xi_top_ne_zero hT x)
  -- the sum of orders is `ZeroCount T`
  have hsum : (∑ s ∈ hfin.toFinset, ((analyticOrderAt xi s).toNat : ℂ)) = (ZeroCount T : ℂ) := by
    unfold ZeroCount
    rw [finsum_mem_eq_finite_toFinset_sum _ (zeroCountSet_finite T)]
    push_cast
    have hfs : hfin.toFinset = (zeroCountSet_finite T).toFinset := by
      ext s; simp only [Set.Finite.mem_toFinset]; rw [hset]
    rw [hfs]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Set.Finite.mem_toFinset] at hs
    unfold zeroMultiplicity
    rw [analyticOrderAt_xi hs.1.2.1 (by rintro rfl; simp at hs)]
  rw [hsum] at hAP
  have hR : RectangleIntegral (logDeriv xi) (-1) (2 + T * I) = 2 * π * I * (ZeroCount T : ℂ) := by
    have h2 : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    rw [RectangleIntegral', smul_eq_mul] at hAP
    calc RectangleIntegral (logDeriv xi) (-1) (2 + T * I)
        = 2 * π * I * (1 / (2 * π * I) * RectangleIntegral (logDeriv xi) (-1) (2 + T * I)) := by
          field_simp
      _ = _ := by rw [hAP]
  rw [hR] at hIm
  have : (2 * π * I * (ZeroCount T : ℂ)).im = 2 * π * ZeroCount T := by
    simp
  rw [this] at hIm
  linarith


/-! ### E. Evaluating `Im ∫_L` piece by piece -/

theorem hasDerivAt_vpath (y : ℝ) (c : ℂ) : HasDerivAt (fun y : ℝ => c + y * I) I y := by
  have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add c
  simpa using this

theorem hasDerivAt_hpath (x : ℝ) (c : ℂ) : HasDerivAt (fun x : ℝ => (x : ℂ) + c) 1 x := by
  have := (hasDerivAt_id x).ofReal_comp.add_const c
  simpa using this

/-- Fundamental theorem of calculus along `L`. -/
theorem LInt_eq_sub {G H : ℂ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ y ∈ Icc (0 : ℝ) T, HasDerivAt G (H (2 + y * I)) (2 + y * I))
    (h2 : ∀ x ∈ Icc (1 / 2 : ℝ) 2, HasDerivAt G (H (x + T * I)) (x + T * I))
    (c1 : ContinuousOn (fun y : ℝ => H (2 + y * I)) (Icc 0 T))
    (c2 : ContinuousOn (fun x : ℝ => H (x + T * I)) (Icc (1 / 2) 2)) :
    LInt H T = G (1 / 2 + T * I) - G 2 := by
  have hv : ∫ y in (0 : ℝ)..T, H (2 + y * I) * I = G (2 + T * I) - G (2 + (0 : ℝ) * I) := by
    apply integral_eq_sub_of_hasDerivAt_of_le hT
    · intro y hy
      exact ((h1 y hy).comp y (hasDerivAt_vpath y 2)).continuousAt.continuousWithinAt
    · intro y hy
      exact (h1 y (Ioo_subset_Icc_self hy)).comp y (hasDerivAt_vpath y 2)
    · exact (c1.mul continuousOn_const).intervalIntegrable_of_Icc hT
  have hh : ∫ x in (1 / 2 : ℝ)..2, H (x + T * I) = G ((2 : ℝ) + T * I) - G ((1 / 2 : ℝ) + T * I) := by
    have := integral_eq_sub_of_hasDerivAt_of_le (f := fun x : ℝ => G (x + T * I))
      (f' := fun x : ℝ => H (x + T * I) * 1) (a := 1 / 2) (b := 2) (by norm_num)
      (fun x hx => ((h2 x hx).comp x (hasDerivAt_hpath x _)).continuousAt.continuousWithinAt)
      (fun x hx => (h2 x (Ioo_subset_Icc_self hx)).comp x (hasDerivAt_hpath x _))
      ((c2.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
    simpa using this
  unfold LInt
  rw [hh, show I * ∫ y in (0 : ℝ)..T, H (2 + y * I) = ∫ y in (0 : ℝ)..T, H (2 + y * I) * I by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext y; ring, hv]
  push_cast
  ring_nf

/-- `Im ∫_L 1/s` is an argument, so at most `π` in absolute value. -/
theorem abs_im_LInt_inv_le {T : ℝ} (hT : 0 ≤ T) : |(LInt (fun s => 1 / s) T).im| ≤ π := by
  have hslit : ∀ s : ℂ, 0 < s.re → s ∈ slitPlane := fun s hs => Or.inl hs
  rw [LInt_eq_sub (G := Complex.log) hT]
  · rw [sub_im, log_im, log_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      arg_ofReal_of_nonneg (by norm_num), sub_zero]
    exact abs_arg_le_pi _
  · intro y _
    simpa using Complex.hasDerivAt_log (hslit _ (by simp))
  · intro x hx
    simpa using Complex.hasDerivAt_log (hslit _ (by simp; linarith [hx.1]))
  · intro y _
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    intro h; have := congrArg Complex.re h; simp at this
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    intro h; have := congrArg Complex.re h; simp at this; linarith [hx.1]

/-- `Im ∫_L 1/(s-1)` is an argument, so at most `π` in absolute value. -/
theorem abs_im_LInt_inv_sub_one_le {T : ℝ} (hT : 0 < T) :
    |(LInt (fun s => 1 / (s - 1)) T).im| ≤ π := by
  rw [LInt_eq_sub (G := fun s => Complex.log (s - 1)) hT.le]
  · rw [sub_im, log_im, log_im, show (2 : ℂ) - 1 = ((1 : ℝ) : ℂ) by norm_num,
      arg_ofReal_of_nonneg (by norm_num), sub_zero]
    exact abs_arg_le_pi _
  · intro y _
    have h := ((hasDerivAt_id ((2 : ℂ) + y * I)).sub_const 1).clog (by
      left; simp)
    simpa using h
  · intro x _
    have h := ((hasDerivAt_id ((x : ℂ) + T * I)).sub_const 1).clog (by
      right; simp; exact hT.ne')
    simpa using h
  · intro y _
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  · intro x _
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    intro h; have := congrArg Complex.im h; simp at this; exact hT.ne' this


/-! #### The `Γ`-factor: `Im ∫_L Γℝ'/Γℝ = Sarg(T/2) − (T/2) log π` -/

theorem integral_im' {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have := Complex.imCLM.intervalIntegral_comp_comm hf
  simpa using this.symm

theorem integral_re' {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  have := Complex.reCLM.intervalIntegral_comp_comm hf
  simpa using this.symm

theorem analyticAt_logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (logDeriv Gammaℝ) s :=
  (analyticAt_Gammaℝ hs).deriv.div (analyticAt_Gammaℝ hs) (Gammaℝ_ne_zero_of_re_pos hs)

theorem logDeriv_Gammaℝ_ofReal_im {x : ℝ} (hx : 0 < x) : (logDeriv Gammaℝ x).im = 0 := by
  have hd := (differentiableAt_Gammaℝ (s := (x : ℂ)) (by simpa using hx)).hasDerivAt.conj_conj
  have he : (⇑(starRingEnd ℂ) ∘ Gammaℝ ∘ ⇑(starRingEnd ℂ)) = Gammaℝ := by
    funext t; simp [Gammaℝ_conj]
  rw [he, conj_ofReal] at hd
  have hD : deriv Gammaℝ x = conj (deriv Gammaℝ x) := hd.deriv
  have hG : Gammaℝ x = conj (Gammaℝ x) := by rw [← Gammaℝ_conj, conj_ofReal]
  have h1 : logDeriv Gammaℝ x = conj (logDeriv Gammaℝ x) := by
    rw [logDeriv_apply, map_div₀, ← hD, ← hG]
  have := congrArg Complex.im h1
  rw [conj_im] at this
  linarith

/-- Deformation of `L` to the critical line for the holomorphic `Γℝ'/Γℝ`. -/
theorem im_LInt_Gammaℝ_eq (T : ℝ) :
    (LInt (logDeriv Gammaℝ) T).im = (∫ y in (0 : ℝ)..T, logDeriv Gammaℝ (1 / 2 + y * I)).re := by
  have hdiff : DifferentiableOn ℂ (logDeriv Gammaℝ)
      (uIcc ((1 / 2 : ℂ)).re ((2 : ℂ) + T * I).re ×ℂ uIcc ((1 / 2 : ℂ)).im ((2 : ℂ) + T * I).im) := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    have h1 : (1 / 2 : ℝ) ≤ s.re := by
      have := hs.1; simp only [one_div, inv_re, re_ofNat, normSq_ofNat, add_re, mul_re, ofReal_re,
        I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] at this
      rw [uIcc_of_le (by norm_num)] at this; linarith [this.1]
    exact (analyticAt_logDeriv_Gammaℝ (by linarith)).differentiableAt.differentiableWithinAt
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn (logDeriv Gammaℝ) (1 / 2)
    (2 + T * I) hdiff
  have e1 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have e2 : ((1 / 2 : ℂ)).im = 0 := by simp
  have e3 : ((2 : ℂ) + T * I).re = 2 := by simp
  have e4 : ((2 : ℂ) + T * I).im = T := by simp
  rw [e1, e2, e3, e4] at hC
  have hreal : (∫ x in (1 / 2 : ℝ)..2, logDeriv Gammaℝ (x + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    have hc : ContinuousOn (fun x : ℝ => logDeriv Gammaℝ (x + ((0 : ℝ) : ℂ) * I)) (uIcc (1 / 2) 2) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.comp (g := logDeriv Gammaℝ)
        (analyticAt_logDeriv_Gammaℝ (by simp; linarith [hx.1])).continuousAt (by fun_prop)
    rw [integral_im' hc.intervalIntegrable]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simp only [ofReal_zero, zero_mul, add_zero]
      exact logDeriv_Gammaℝ_ofReal_im (by linarith [hx.1])
  have e5 : (fun y : ℝ => logDeriv Gammaℝ (((2 : ℝ) : ℂ) + y * I)) =
      fun y : ℝ => logDeriv Gammaℝ (2 + y * I) := by funext y; norm_num
  have e6 : (fun y : ℝ => logDeriv Gammaℝ (((1 / 2 : ℝ) : ℂ) + y * I)) =
      fun y : ℝ => logDeriv Gammaℝ (1 / 2 + y * I) := by funext y; norm_num
  rw [e5, e6] at hC
  unfold LInt
  have : I * (∫ y in (0 : ℝ)..T, logDeriv Gammaℝ (2 + y * I)) -
      ∫ x in (1 / 2 : ℝ)..2, logDeriv Gammaℝ (x + T * I) =
      I * (∫ y in (0 : ℝ)..T, logDeriv Gammaℝ (1 / 2 + y * I)) -
      ∫ x in (1 / 2 : ℝ)..2, logDeriv Gammaℝ (x + ((0 : ℝ) : ℂ) * I) := by
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  rw [this, sub_im, hreal, sub_zero, mul_im, I_re, I_im]
  ring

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

theorem im_LInt_Gammaℝ {T : ℝ} (hT : 0 ≤ T) :
    (LInt (logDeriv Gammaℝ) T).im = Sarg (T / 2) - T / 2 * Real.log π := by
  rw [im_LInt_Gammaℝ_eq T]
  set g : ℝ → ℂ := fun t => Gammaℝ (1 / 2 + t * I)
  set g' : ℝ → ℂ := fun t => deriv Gammaℝ (1 / 2 + t * I) * I
  have hre : ∀ t : ℝ, 0 < (1 / 2 + t * I : ℂ).re := fun t => by norm_num
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
    HasDerivAt.comp (h₂ := Gammaℝ) (h := fun y : ℝ => (1 / 2 : ℂ) + y * I) t
      (differentiableAt_Gammaℝ (hre t)).hasDerivAt (hasDerivAt_vpath t (1 / 2))
  have hgne : ∀ t : ℝ, g t ≠ 0 := fun t => Gammaℝ_ne_zero_of_re_pos (hre t)
  have hcont : Continuous fun t : ℝ => logDeriv Gammaℝ (1 / 2 + t * I) := by
    rw [continuous_iff_continuousAt]; intro t
    exact ContinuousAt.comp (g := logDeriv Gammaℝ) (analyticAt_logDeriv_Gammaℝ (hre t)).continuousAt
      (by fun_prop)
  have hratio : ∀ t, g' t / g t = I * logDeriv Gammaℝ (1 / 2 + t * I) := by
    intro t; simp only [g, g', logDeriv_apply]; ring
  have hre_eq : (∫ y in (0 : ℝ)..T, logDeriv Gammaℝ (1 / 2 + y * I)).re =
      ∫ y in (0 : ℝ)..T, (g' y / g y).im := by
    simp_rw [hratio]
    have hI : IntervalIntegrable (fun y : ℝ => I * logDeriv Gammaℝ (1 / 2 + (y : ℂ) * I)) volume 0 T :=
      (continuous_const.mul hcont).intervalIntegrable _ _
    rw [← integral_im' hI, intervalIntegral.integral_const_mul, mul_im, I_re, I_im]
    ring
  rw [hre_eq]
  set A : ℝ → ℝ := fun t => Sarg (t / 2) - t / 2 * Real.log π
  have hAc : ContinuousOn A (Icc 0 T) := by
    apply ContinuousOn.sub _ (by fun_prop)
    exact continuousOn_Sarg.comp (by fun_prop) (fun t ht => by simp; linarith [ht.1])
  have hAd : ∀ t ∈ Ioo 0 T, HasDerivAt A (g' t / g t).im t := by
    intro t ht
    apply hasDerivAt_of_polar (hg t)
    · apply ContinuousAt.sub _ (by fun_prop)
      exact (continuousAt_Sarg (by linarith [ht.1])).comp (by fun_prop)
    · filter_upwards [lt_mem_nhds ht.1] with u hu
      exact Gammaℝ_polar hu.le
  rw [integral_eq_sub_of_hasDerivAt_of_le hT hAc hAd]
  · simp [A, Sarg_zero]
  · apply Continuous.intervalIntegrable
    have : (fun t => (g' t / g t).im) = fun t : ℝ => (I * logDeriv Gammaℝ (1 / 2 + (t : ℂ) * I)).im := by
      funext t; rw [hratio]
    rw [this]
    exact continuous_im.comp (continuous_const.mul hcont)


/-! #### Splitting `ξ'/ξ` on `L` -/

theorem logDeriv_xi_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hP : HasDerivAt (fun t => t * (t - 1) * Gammaℝ t * riemannZeta t)
      ((((1 : ℂ) * (s - 1) + s * 1) * Gammaℝ s + s * (s - 1) * deriv Gammaℝ s) * riemannZeta s +
        s * (s - 1) * Gammaℝ s * deriv riemannZeta s) s := by
    have h0 := ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).mul
      (differentiableAt_Gammaℝ hs).hasDerivAt
    exact (h0.mul (differentiableAt_riemannZeta h1).hasDerivAt).congr_deriv (by simp only [id, Pi.mul_apply])
  rw [logDeriv_apply, (xi_eventuallyEq hs h1).deriv_eq, hP.deriv, xi_eq_zeta hs h1,
    logDeriv_apply, logDeriv_apply]
  field_simp

theorem LInt_congr {H₁ H₂ : ℂ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ y ∈ Icc (0 : ℝ) T, H₁ (2 + y * I) = H₂ (2 + y * I))
    (h2 : ∀ x ∈ Icc (1 / 2 : ℝ) 2, H₁ (x + T * I) = H₂ (x + T * I)) :
    LInt H₁ T = LInt H₂ T := by
  unfold LInt
  rw [intervalIntegral.integral_congr (fun y hy => h1 y (by rwa [uIcc_of_le hT] at hy)),
    intervalIntegral.integral_congr (fun x hx => h2 x (by rwa [uIcc_of_le (by norm_num)] at hx))]

theorem LInt_add {H₁ H₂ : ℂ → ℂ} {T : ℝ}
    (a1 : IntervalIntegrable (fun y : ℝ => H₁ (2 + y * I)) volume 0 T)
    (a2 : IntervalIntegrable (fun y : ℝ => H₂ (2 + y * I)) volume 0 T)
    (b1 : IntervalIntegrable (fun x : ℝ => H₁ (x + T * I)) volume (1 / 2) 2)
    (b2 : IntervalIntegrable (fun x : ℝ => H₂ (x + T * I)) volume (1 / 2) 2) :
    LInt (fun s => H₁ s + H₂ s) T = LInt H₁ T + LInt H₂ T := by
  unfold LInt
  rw [intervalIntegral.integral_add a1 a2, intervalIntegral.integral_add b1 b2]
  ring

/-- Points of `L` avoid `0`, `1` and the zeros of `ζ`. -/
theorem L_points {T : ℝ} (hT : 0 < T) (hno : NotOrdinate T) :
    (∀ y ∈ Icc (0 : ℝ) T, let s := (2 : ℂ) + y * I; 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0) ∧
    (∀ x ∈ Icc (1 / 2 : ℝ) 2, let s := (x : ℂ) + T * I; 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0) := by
  constructor
  · intro y _
    refine ⟨by simp, fun h => by have := congrArg Complex.re h; norm_num at this,
      riemannZeta_ne_zero_of_one_le_re (by norm_num)⟩
  · intro x hx
    refine ⟨by simp; linarith [hx.1], fun h => by
      have := congrArg Complex.im h; simp at this; exact hT.ne' this, fun hz => ?_⟩
    by_cases hx1 : 1 ≤ x
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using hx1) hz
    · push Not at hx1
      exact hno _ ⟨hz, by simp; linarith [hx.1], by simpa using hx1⟩ (by simp)

theorem continuousAt_logDeriv_zeta {s : ℂ} (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s :=
  ((analyticAt_riemannZeta' h1).deriv.div (analyticAt_riemannZeta' h1) hz).continuousAt

theorem im_LInt_xi_split {T : ℝ} (hT : 0 < T) (hno : NotOrdinate T) :
    (LInt (logDeriv xi) T).im = (LInt (fun s => 1 / s) T).im +
      (LInt (fun s => 1 / (s - 1)) T).im + (LInt (logDeriv Gammaℝ) T).im +
      (LInt (logDeriv riemannZeta) T).im := by
  obtain ⟨hR, hTop⟩ := L_points hT hno
  have hcongr : LInt (logDeriv xi) T = LInt (fun s => ((1 / s + 1 / (s - 1)) +
      logDeriv Gammaℝ s) + logDeriv riemannZeta s) T :=
    LInt_congr hT.le (fun y hy => logDeriv_xi_eq (hR y hy).1 (hR y hy).2.1 (hR y hy).2.2)
      (fun x hx => logDeriv_xi_eq (hTop x hx).1 (hTop x hx).2.1 (hTop x hx).2.2)
  -- continuity on the two segments
  have cv : ∀ H : ℂ → ℂ, (∀ y ∈ Icc (0 : ℝ) T, ContinuousAt H (2 + y * I)) →
      IntervalIntegrable (fun y : ℝ => H (2 + y * I)) volume 0 T := by
    intro H hH
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    intro y hy
    exact (ContinuousAt.comp (g := H) (f := fun y : ℝ => (2 : ℂ) + y * I) (hH y hy)
      (by fun_prop)).continuousWithinAt
  have ch : ∀ H : ℂ → ℂ, (∀ x ∈ Icc (1 / 2 : ℝ) 2, ContinuousAt H (x + T * I)) →
      IntervalIntegrable (fun x : ℝ => H (x + T * I)) volume (1 / 2) 2 := by
    intro H hH
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    exact (ContinuousAt.comp (g := H) (f := fun x : ℝ => (x : ℂ) + T * I) (hH x hx)
      (by fun_prop)).continuousWithinAt
  have k1 : ∀ s : ℂ, 0 < s.re → ContinuousAt (fun s : ℂ => 1 / s) s := fun s hs =>
    continuousAt_const.div continuousAt_id (by rintro rfl; simp at hs)
  have k2 : ∀ s : ℂ, s ≠ 1 → ContinuousAt (fun s : ℂ => 1 / (s - 1)) s := fun s hs =>
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hs)
  have k3 : ∀ s : ℂ, 0 < s.re → ContinuousAt (logDeriv Gammaℝ) s := fun s hs =>
    (analyticAt_logDeriv_Gammaℝ hs).continuousAt
  rw [hcongr, LInt_add, LInt_add, LInt_add]
  · simp only [add_im]
  all_goals first
    | exact cv _ (fun y hy => k1 _ (hR y hy).1)
    | exact ch _ (fun x hx => k1 _ (hTop x hx).1)
    | exact cv _ (fun y hy => k2 _ (hR y hy).2.1)
    | exact ch _ (fun x hx => k2 _ (hTop x hx).2.1)
    | exact cv _ (fun y hy => k3 _ (hR y hy).1)
    | exact ch _ (fun x hx => k3 _ (hTop x hx).1)
    | exact cv _ (fun y hy => continuousAt_logDeriv_zeta (hR y hy).2.1 (hR y hy).2.2)
    | exact ch _ (fun x hx => continuousAt_logDeriv_zeta (hTop x hx).2.1 (hTop x hx).2.2)
    | exact cv _ (fun y hy => (k1 _ (hR y hy).1).add (k2 _ (hR y hy).2.1))
    | exact ch _ (fun x hx => (k1 _ (hTop x hx).1).add (k2 _ (hTop x hx).2.1))
    | exact cv _ (fun y hy => ((k1 _ (hR y hy).1).add (k2 _ (hR y hy).2.1)).add (k3 _ (hR y hy).1))
    | exact ch _ (fun x hx => ((k1 _ (hTop x hx).1).add (k2 _ (hTop x hx).2.1)).add
        (k3 _ (hTop x hx).1))

/-! #### `Re ζ ≥ 1/3` on `Re s ≥ 2` -/

theorem one_third_le_re_zeta {s : ℂ} (hs : 2 ≤ s.re) : 1 / 3 ≤ (riemannZeta s).re := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (Complex.summable_one_div_nat_cpow.mpr hs1)
    exact (summable_nat_add_iff 1).mpr this |>.congr (fun n => by push_cast; rfl)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_re, one_re]
  -- the tail
  set f : ℕ → ℂ := fun n => 1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ s
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    simp only [f]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have e : (((n + 1 : ℕ) : ℂ) + 1) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast, show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hs)
  have hs2 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (π ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simp [Finset.sum_range_succ] at this
    convert this using 1
    · funext n; ring_nf
  have hsummable : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hs2.summable
  have htail : ‖∑' n, f n‖ ≤ π ^ 2 / 6 - 1 :=
    (norm_tsum_le_tsum_norm hsummable).trans
      ((hsummable.tsum_le_tsum hnorm hs2.summable).trans hs2.tsum_eq.le)
  have hre : -(π ^ 2 / 6 - 1) ≤ (∑' n, f n).re := by
    have := Complex.abs_re_le_norm (∑' n, f n)
    rw [abs_le] at this; linarith [this.1]
  have hpi := Real.pi_lt_d2
  have hpi2 : π ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
  simp only [f] at hre
  linarith

/-! #### The `ζ` part: `|Im ∫_L ζ'/ζ| ≤ π + (q + 1) π` (Backlund) -/

theorem abs_im_LInt_logDeriv_zeta_le {T : ℝ} (hT : 0 < T) (hno : NotOrdinate T) (S : Finset ℝ)
    (hS : ∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta (x + T * I)).re = 0 → x ∈ S) :
    |(LInt (logDeriv riemannZeta) T).im| ≤ π + (S.card + 1) * π := by
  obtain ⟨hR, hTop⟩ := L_points hT hno
  -- right edge
  set φ : ℝ → ℂ := fun y => riemannZeta (2 + y * I)
  set φ' : ℝ → ℂ := fun y => deriv riemannZeta (2 + y * I) * I
  have hne1 : ∀ y : ℝ, (2 : ℂ) + y * I ≠ 1 := fun y h => by
    have := congrArg Complex.re h; norm_num at this
  have hφ : ∀ y : ℝ, HasDerivAt φ (φ' y) y := fun y =>
    HasDerivAt.comp (h₂ := riemannZeta) (h := fun y : ℝ => (2 : ℂ) + y * I) y
      (differentiableAt_riemannZeta (hne1 y)).hasDerivAt (hasDerivAt_vpath y 2)
  have hφ'c : Continuous φ' := by
    have : Continuous fun y : ℝ => deriv riemannZeta (2 + y * I) := by
      rw [continuous_iff_continuousAt]; intro y
      exact ContinuousAt.comp (g := deriv riemannZeta)
        (analyticAt_riemannZeta' (hne1 y)).deriv.continuousAt (by fun_prop)
    exact this.mul continuous_const
  have hB := abs_im_integral_div_le_pi_of_re_nonneg (φ := φ) (φ' := φ') hT.le
    (fun y _ => hφ y) hφ'c.continuousOn (fun y hy => (hR y hy).2.2)
    (fun y _ => le_trans (by norm_num) (one_third_le_re_zeta (by simp)))
  have hBeq : I * (∫ y in (0 : ℝ)..T, logDeriv riemannZeta (2 + y * I)) =
      ∫ y in (0 : ℝ)..T, φ' y / φ y := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext y; simp only [φ, φ', logDeriv_apply]; ring
  -- top edge
  set ψ : ℝ → ℂ := fun x => riemannZeta (x + T * I)
  set ψ' : ℝ → ℂ := fun x => deriv riemannZeta (x + T * I) * 1
  have hne2 : ∀ x : ℝ, (x : ℂ) + T * I ≠ 1 := fun x h => by
    have := congrArg Complex.im h; simp at this; exact hT.ne' this
  have hψ : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x =>
    HasDerivAt.comp (h₂ := riemannZeta) (h := fun x : ℝ => (x : ℂ) + T * I) x
      (differentiableAt_riemannZeta (hne2 x)).hasDerivAt (hasDerivAt_hpath x _)
  have hψ'c : Continuous ψ' := by
    have : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) := by
      rw [continuous_iff_continuousAt]; intro x
      exact ContinuousAt.comp (g := deriv riemannZeta)
        (analyticAt_riemannZeta' (hne2 x)).deriv.continuousAt (by fun_prop)
    exact this.mul continuous_const
  have hA := abs_im_integral_div_le hψ'c hψ S (a := 1 / 2) (b := 2) (by norm_num)
    (fun x hx => (hTop x hx).2.2) hS
  have hAeq : ∫ x in (1 / 2 : ℝ)..2, logDeriv riemannZeta (x + T * I) =
      ∫ x in (1 / 2 : ℝ)..2, ψ' x / ψ x := by
    congr 1; funext x; simp only [ψ, ψ', logDeriv_apply, mul_one]
  unfold LInt
  rw [hBeq, hAeq, sub_im]
  calc |(∫ y in (0 : ℝ)..T, φ' y / φ y).im - (∫ x in (1 / 2 : ℝ)..2, ψ' x / ψ x).im|
      ≤ |(∫ y in (0 : ℝ)..T, φ' y / φ y).im| + |(∫ x in (1 / 2 : ℝ)..2, ψ' x / ψ x).im| :=
        abs_sub _ _
    _ ≤ π + (S.card + 1) * π := add_le_add hB hA



/-! ### F. Growth of `ζ` and the Jensen count of zeros of `Re ζ(x + iT)` -/

/-- Polynomial growth of `ζ` for `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1` (first-order Euler–Maclaurin,
`Kerr.PNT.ZetaBounds` with `N = 1`). -/
theorem norm_zeta_le {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 4) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 19 + 4 * |s.im| := by
  have hσ : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at ht; norm_num at ht
  have hs0 : s ≠ 0 := by rintro rfl; simp at hσ
  rw [← Zeta0EqZeta one_pos hσ hs1]
  have hJ := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hJ
  simp only [Nat.cast_one, Real.one_rpow] at hJ
  unfold riemannZeta0
  simp only [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero,
    Nat.cast_one, one_cpow, div_one]
  rw [zero_cpow hs0, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
  have h1s : 1 ≤ ‖1 - s‖ := by
    refine ht.trans ?_
    have := Complex.abs_im_le_norm (1 - s)
    simpa using this
  have hA : ‖-(1 : ℂ) / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_one]
    exact div_le_one_of_le₀ h1s (norm_nonneg _)
  have hB : ‖-(1 : ℂ) / 2‖ = 1 / 2 := by simp
  have hs : ‖s‖ ≤ 4 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hσ]; linarith
  have hC : ‖s * J‖ ≤ (4 + |s.im|) * 4 := by
    rw [norm_mul]
    apply mul_le_mul hs _ (norm_nonneg _) (by positivity)
    refine hJ.trans ?_
    rw [div_le_iff₀ hσ]; linarith
  calc ‖1 + -(1 : ℂ) / (1 - s) + -1 / 2 + s * J‖
      ≤ ‖(1 : ℂ)‖ + ‖-(1 : ℂ) / (1 - s)‖ + ‖-(1 : ℂ) / 2‖ + ‖s * J‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 1 + 1 + 1 / 2 + (4 + |s.im|) * 4 := by
        rw [norm_one, hB]; linarith
    _ ≤ 19 + 4 * |s.im| := by linarith

/-- The auxiliary function `g(z) = (ζ(z + iT) + ζ(z − iT))/2`, equal to `Re ζ(x + iT)` on the
real axis. -/
def gAux (T : ℝ) (z : ℂ) : ℂ := (riemannZeta (z + T * I) + riemannZeta (z - T * I)) / 2

theorem gAux_ofReal (T x : ℝ) : gAux T x = ((riemannZeta (x + T * I)).re : ℂ) := by
  unfold gAux
  have : (x : ℂ) - T * I = conj ((x : ℂ) + T * I) := by
    apply Complex.ext <;> simp
  rw [this, riemannZeta_conj, Complex.add_conj]
  push_cast; ring

theorem analyticOnNhd_gAux {T : ℝ} (hT : 3 ≤ T) :
    AnalyticOnNhd ℂ (gAux T) (Metric.closedBall 2 |7 / 4|) := by
  have hopen : IsOpen {z : ℂ | z + T * I ≠ 1 ∧ z - T * I ≠ 1} :=
    (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hd : DifferentiableOn ℂ (gAux T) {z : ℂ | z + T * I ≠ 1 ∧ z - T * I ≠ 1} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold gAux
    have h1 := (differentiableAt_riemannZeta hz.1).comp z ((differentiableAt_id).add_const (T * I))
    have h2 := (differentiableAt_riemannZeta hz.2).comp z ((differentiableAt_id).sub_const (T * I))
    exact (h1.add h2).div_const 2
  intro z hz
  apply hd.analyticAt (hopen.mem_nhds _)
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have him : |z.im| ≤ 7 / 4 := by
    have := Complex.abs_im_le_norm (z - 2)
    simp at this; norm_num at hz; linarith
  rw [abs_le] at him
  constructor
  · intro h; have := congrArg Complex.im h; simp at this; linarith
  · intro h; have := congrArg Complex.im h; simp at this; linarith

theorem norm_gAux_le {T : ℝ} (hT : 3 ≤ T) {z : ℂ} (hz : z ∈ Metric.sphere (2 : ℂ) |7 / 4|) :
    ‖gAux T z‖ ≤ 27 + 4 * T := by
  rw [mem_sphere_iff_norm] at hz
  norm_num at hz
  have hre := Complex.abs_re_le_norm (z - 2)
  have him := Complex.abs_im_le_norm (z - 2)
  rw [hz] at hre him
  simp only [sub_re, re_ofNat, sub_im, im_ofNat, sub_zero] at hre him
  rw [abs_le] at hre him
  have b : ∀ s : ℂ, s.re = z.re → T - 7 / 4 ≤ |s.im| → |s.im| ≤ T + 7 / 4 →
      ‖riemannZeta s‖ ≤ 27 + 4 * T := by
    intro s hsre h1 h2
    refine (norm_zeta_le (by linarith) (by linarith) (by linarith)).trans ?_
    linarith
  have b1 := b (z + T * I) (by simp) (by
      simp; rw [abs_of_pos (by linarith)]; linarith) (by
      simp; rw [abs_of_pos (by linarith)]; linarith)
  have b2 := b (z - T * I) (by simp) (by
      simp; rw [abs_of_neg (by linarith)]; linarith) (by
      simp; rw [abs_of_neg (by linarith)]; linarith)
  unfold gAux
  rw [norm_div, Complex.norm_two]
  have := norm_add_le (riemannZeta (z + T * I)) (riemannZeta (z - T * I))
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- **Jensen count**: the zeros of `x ↦ Re ζ(x + iT)` in `(1/2, 2)` lie in a finite set of size
at most `log(3(27 + 4T)) / log(7/6)`. -/
theorem exists_finset_re_zeta_zeros {T : ℝ} (hT : 3 ≤ T) :
    ∃ S : Finset ℝ, (∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta (x + T * I)).re = 0 → x ∈ S) ∧
      (S.card : ℝ) ≤ Real.log (3 * (27 + 4 * T)) / Real.log (7 / 6) := by
  have han := analyticOnNhd_gAux hT
  have hg2 : 1 / 3 ≤ ‖gAux T 2‖ := by
    have := gAux_ofReal T 2
    push_cast at this
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact (one_third_le_re_zeta (by simp)).trans (le_abs_self _)
  have hg2' : gAux T 2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hg2; norm_num at hg2
  have hJ := AnalyticOnNhd.sum_divisor_le (c := 2) (r := 3 / 2) (R := 7 / 4) (M := 27 + 4 * T)
    (by norm_num) (by norm_num) (by linarith) han hg2' (fun z hz => norm_gAux_le hT hz)
  set D := MeromorphicOn.divisor (gAux T) (Metric.closedBall (2 : ℂ) |3 / 2|)
  have hDfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  set Z := hDfin.toFinset
  have hsmall : AnalyticOnNhd ℂ (gAux T) (Metric.closedBall (2 : ℂ) |3 / 2|) :=
    han.mono (Metric.closedBall_subset_closedBall (by norm_num))
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hsmall u
  refine ⟨Z.image Complex.re, ?_, ?_⟩
  · intro x hx hzero
    have hxB : (x : ℂ) ∈ Metric.closedBall (2 : ℂ) |3 / 2| := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      norm_num
      constructor <;> linarith [hx.1, hx.2]
    have hgx : gAux T x = 0 := by rw [gAux_ofReal, hzero, ofReal_zero]
    -- the order of `g` at `x` is finite (identity theorem on the open ball)
    have hfin : analyticOrderAt (gAux T) x ≠ ⊤ := by
      intro htop
      rw [analyticOrderAt_eq_top] at htop
      have hball : AnalyticOnNhd ℂ (gAux T) (Metric.ball (2 : ℂ) (7 / 4)) :=
        han.mono (by
          intro w hw; rw [Metric.mem_ball] at hw; rw [Metric.mem_closedBall]; norm_num; linarith)
      have hxball : (x : ℂ) ∈ Metric.ball (2 : ℂ) (7 / 4) := by
        rw [Metric.mem_closedBall] at hxB; rw [Metric.mem_ball]; norm_num at hxB; linarith
      have := hball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hxball htop
      exact hg2' (this (Metric.mem_ball_self (by norm_num)))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact ((han x (Metric.closedBall_subset_closedBall (by norm_num) hxB)).analyticOrderAt_eq_zero.mp
        (by rw [← hn]; rfl)) hgx
    have hDx : D x ≠ 0 := by
      simp only [D]
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hsmall hxB, ← hn]
      simpa using hn0
    rw [Finset.mem_image]
    exact ⟨x, by simp [Z, hDx], by simp⟩
  · have hcardZ : (Z.card : ℤ) ≤ ∑ᶠ u, D u := by
      rw [finsum_eq_sum_of_support_subset (s := Z) _ (by simp [Z])]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      apply Finset.sum_le_sum
      intro u hu
      have hu' : D u ≠ 0 := by simpa [Z] using hu
      have := hDnn u
      omega
    have h1 : (Z.image Complex.re).card ≤ Z.card := Finset.card_image_le
    have h2 : ((Z.image Complex.re).card : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
      have : ((Z.image Complex.re).card : ℤ) ≤ ∑ᶠ u, D u := le_trans (by exact_mod_cast h1) hcardZ
      exact_mod_cast this
    refine h2.trans (hJ.trans ?_)
    have hl : 0 < Real.log ((7 / 4) / (3 / 2) : ℝ) := Real.log_pos (by norm_num)
    rw [show ((7 / 4) / (3 / 2) : ℝ) = 7 / 6 by norm_num] at hl ⊢
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by
      apply div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    nlinarith


/-! ### G. Assembly -/

theorem pi_mul_mainTerm {T : ℝ} (hT : 0 < T) :
    π * mainTerm T = T / 2 * Real.log (T / 2) - T / 2 - T / 2 * Real.log π := by
  unfold mainTerm
  rw [show T / (2 * π) = (T / 2) / π by ring, Real.log_div (by positivity) Real.pi_ne_zero]
  field_simp
  ring

/-- `|N(T) − main(T)| ≤ log(3(27 + 4T))/log(7/6) + 5` when `T ≥ 14` is not an ordinate. -/
theorem abs_zeroCount_sub_mainTerm_le_of_notOrdinate {T : ℝ} (hT : 14 ≤ T) (hno : NotOrdinate T) :
    |ZeroCount T - mainTerm T| ≤ Real.log (3 * (27 + 4 * T)) / Real.log (7 / 6) + 5 := by
  have hT0 : 0 < T := by linarith
  have hN := im_LInt_eq_pi_mul_zeroCount hT0 hno
  rw [im_LInt_xi_split hT0 hno, im_LInt_Gammaℝ hT0.le] at hN
  have a1 := abs_im_LInt_inv_le (T := T) hT0.le
  have a2 := abs_im_LInt_inv_sub_one_le hT0
  obtain ⟨S, hS, hcard⟩ := exists_finset_re_zeta_zeros (T := T) (by linarith)
  have a4 := abs_im_LInt_logDeriv_zeta_le hT0 hno S hS
  have hsarg := abs_Sarg_sub_le (y := T / 2) (by linarith)
  have hM := pi_mul_mainTerm hT0
  have hpi := Real.pi_gt_three
  -- `π (N − M) = a1 + a2 + a4 + (Sarg(T/2) − ((T/2) log(T/2) − T/2))`
  have key : π * (ZeroCount T - mainTerm T) =
      (LInt (fun s => 1 / s) T).im + (LInt (fun s => 1 / (s - 1)) T).im +
      (LInt (logDeriv riemannZeta) T).im +
      (Sarg (T / 2) - (T / 2 * Real.log (T / 2) - T / 2)) := by
    rw [mul_sub, hM]; linarith
  have hbound : |π * (ZeroCount T - mainTerm T)| ≤ π + π + (π + (S.card + 1) * π) + 2 := by
    rw [key]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add a1 a2)) a4)) hsarg)
  rw [abs_mul, abs_of_pos Real.pi_pos] at hbound
  have h2 : |ZeroCount T - mainTerm T| ≤ S.card + 4 + 2 / π := by
    have h : |ZeroCount T - mainTerm T| ≤ ((S.card + 4) * π + 2) / π := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    have e : ((S.card + 4) * π + 2) / π = S.card + 4 + 2 / π := by
      field_simp
    linarith
  have h3 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
  linarith

/-- For every `T` there is a non-ordinate `T' ∈ (T, T+1]` with `N(T') = N(T)`. -/
theorem exists_notOrdinate_above (T : ℝ) :
    ∃ T' : ℝ, T < T' ∧ T' ≤ T + 1 ∧ NotOrdinate T' ∧ ZeroCount T' = ZeroCount T := by
  classical
  set O : Finset ℝ := ((zerosUpTo_finite (|T| + 1)).image Complex.im).toFinset.filter (T < ·)
  have hO : ∀ ρ : ℂ, IsNonTrivialZero ρ → T < ρ.im → ρ.im ≤ T + 1 → ρ.im ∈ O := by
    intro ρ hρ h1 h2
    simp only [O, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_image]
    refine ⟨⟨ρ, ⟨hρ, ?_⟩, rfl⟩, h1⟩
    rw [abs_le]; constructor <;> linarith [neg_abs_le T, le_abs_self T]
  obtain ⟨T', hT1, hT2, hgap⟩ : ∃ T' : ℝ, T < T' ∧ T' ≤ T + 1 ∧ ∀ γ ∈ O, T' < γ := by
    by_cases hne : O.Nonempty
    · set m := O.min' hne
      have hm : T < m := (Finset.mem_filter.mp (O.min'_mem hne)).2
      refine ⟨min (T + 1) ((T + m) / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
        fun γ hγ => ?_⟩
      have := O.min'_le γ hγ
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · refine ⟨T + 1, by linarith, le_rfl, fun γ hγ => absurd ⟨γ, hγ⟩ hne⟩
  have hnone : ∀ ρ : ℂ, IsNonTrivialZero ρ → ¬ (T < ρ.im ∧ ρ.im ≤ T') := by
    rintro ρ hρ ⟨h1, h2⟩
    have := hgap _ (hO ρ hρ h1 (h2.trans hT2))
    linarith
  refine ⟨T', hT1, hT2, fun ρ hρ heq => hnone ρ hρ ⟨by rw [heq]; exact hT1, heq.le⟩, ?_⟩
  have hset : {ρ : ℂ | IsNonTrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T'} =
      {ρ : ℂ | IsNonTrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
    ext ρ
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hρ, h0, h1⟩
      refine ⟨hρ, h0, ?_⟩
      by_contra h; push Not at h
      exact hnone ρ hρ ⟨h, h1⟩
    · rintro ⟨hρ, h0, h1⟩
      exact ⟨hρ, h0, h1.trans hT1.le⟩
  unfold ZeroCount
  rw [hset]

theorem zeroCount_eq_zero_of_lt_fourteen {T : ℝ} (hT : T < 14) : ZeroCount T = 0 := by
  unfold ZeroCount
  have : {ρ : ℂ | IsNonTrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T} = ∅ := by
    ext ρ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hρ, h0, h1⟩
    have := fourteen_le_abs_im hρ
    rw [abs_of_pos h0] at this
    linarith
  rw [this, finsum_mem_empty]

theorem mainTerm_sub_le {T T' : ℝ} (hT : 2 * π ≤ T) (hTT : T ≤ T') (hT1 : T' ≤ T + 1) :
    |mainTerm T' - mainTerm T| ≤ Real.log T' + 1 := by
  have hpi := Real.pi_gt_three
  set u := T / (2 * π)
  set u' := T' / (2 * π)
  have hu1 : 1 ≤ u := by rw [le_div_iff₀ (by positivity)]; linarith
  have huu : u ≤ u' := div_le_div_of_nonneg_right hTT (by positivity)
  have hdu : u' - u ≤ 1 := by
    have : u' - u = (T' - T) / (2 * π) := by simp only [u, u']; ring
    rw [this, div_le_one (by positivity)]; linarith
  have hu'pos : 0 < u' := by linarith
  have hl : Real.log u ≤ Real.log u' := Real.log_le_log (by linarith) huu
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlu : Real.log u' - Real.log u ≤ u' / u - 1 := by
    rw [← Real.log_div hu'pos.ne' (by linarith)]
    exact Real.log_le_sub_one_of_pos (div_pos hu'pos (by linarith))
  have hlog' : Real.log u' ≤ Real.log T' := by
    apply Real.log_le_log hu'pos
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold mainTerm
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul hl (show u ≤ u' from huu) (by linarith) (by linarith)]
  · have h1 : u * (Real.log u' - Real.log u) ≤ u' - u := by
      have := mul_le_mul_of_nonneg_left hlu (show 0 ≤ u by linarith)
      have e : u * (u' / u - 1) = u' - u := by field_simp
      linarith
    have h2 : (u' - u) * Real.log u' ≤ Real.log T' := by
      have := mul_le_mul_of_nonneg_right hdu (show 0 ≤ Real.log u' by linarith)
      linarith
    nlinarith

theorem abs_mainTerm_le_of_lt_fourteen {T : ℝ} (h2 : 2 ≤ T) (h14 : T < 14) :
    |mainTerm T| ≤ 8 := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  set u := T / (2 * π)
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 7 / 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hu2 : 1 / π ≤ u := by
    rw [le_div_iff₀ (by positivity)]; field_simp; linarith
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hlu' : -Real.log u ≤ 1 / u - 1 := by
    rw [← Real.log_inv]; have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0); simpa using this
  have hinv : 1 / u ≤ π := by
    rw [div_le_iff₀ hu0]; rw [div_le_iff₀ Real.pi_pos] at hu2; linarith
  unfold mainTerm
  rw [abs_le]
  constructor <;> nlinarith

/-- **The Riemann–von Mangoldt formula**: `|N(T) − ((T/2π) log(T/2π) − T/2π)| ≤ C log T`
for `T ≥ 2`. -/
theorem riemannVonMangoldt : RiemannVonMangoldt_statement := by
  refine ⟨30, by norm_num, fun T hT => ?_⟩
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  by_cases h14 : T < 14
  · rw [zeroCount_eq_zero_of_lt_fourteen h14, zero_sub, abs_neg]
    have := abs_mainTerm_le_of_lt_fourteen hT h14
    linarith
  push Not at h14
  obtain ⟨T', hT1, hT2, hno, hN⟩ := exists_notOrdinate_above T
  have hmain := abs_zeroCount_sub_mainTerm_le_of_notOrdinate (h14.trans hT1.le) hno
  rw [hN] at hmain
  have hpi := Real.pi_lt_d2
  have hdiff := mainTerm_sub_le (T := T) (T' := T') (by nlinarith [Real.pi_pos]) hT1.le hT2
  -- `log T' ≤ log T + log 2`
  have hlogT' : Real.log T' ≤ Real.log T + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  -- `log(3(27 + 4T')) ≤ 3 log T`
  have hlog3 : Real.log (3 * (27 + 4 * T')) ≤ 3 * Real.log T := by
    have hTT : 196 ≤ T * T := by nlinarith
    have hc : 3 * (27 + 4 * T') ≤ T ^ 3 := by nlinarith
    calc Real.log (3 * (27 + 4 * T')) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) hc
      _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
  -- `log(7/6) ≥ 1/7`
  have hl76 : 1 / 7 ≤ Real.log (7 / 6) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)
    norm_num at this ⊢; linarith
  have hq : Real.log (3 * (27 + 4 * T')) / Real.log (7 / 6) ≤ 21 * Real.log T := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlT : 2 ≤ Real.log T := by
    have : Real.log 8 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  calc |ZeroCount T - mainTerm T|
      = |(ZeroCount T - mainTerm T') + (mainTerm T' - mainTerm T)| := by ring_nf
    _ ≤ |ZeroCount T - mainTerm T'| + |mainTerm T' - mainTerm T| := abs_add_le _ _
    _ ≤ (21 * Real.log T + 5) + (Real.log T + Real.log 2 + 1) := by
        gcongr
        · linarith
        · linarith
    _ ≤ 30 * Real.log T := by linarith

/-- **`N(T) ~ (T/2π) log(T/2π) − T/2π`**. -/
theorem zeroCount_asymptotic : ZeroCount_asymptotic_statement := by
  obtain ⟨C, hC, hRvM⟩ := riemannVonMangoldt
  unfold ZeroCount_asymptotic_statement
  set T₀ := max 2 (Real.exp (2 * (Real.log (2 * π) + 1)))
  -- lower bound for `mainTerm` and the error
  have hbound : ∀ T, T₀ ≤ T → |ZeroCount T / mainTerm T - 1| ≤ 4 * π * C / T := by
    intro T hT
    have hT2 : 2 ≤ T := le_trans (le_max_left _ _) hT
    have hTexp : Real.exp (2 * (Real.log (2 * π) + 1)) ≤ T := le_trans (le_max_right _ _) hT
    have hTpos : 0 < T := by linarith
    have hlogT : 2 * (Real.log (2 * π) + 1) ≤ Real.log T := by
      rw [← Real.log_exp (2 * (Real.log (2 * π) + 1))]
      exact Real.log_le_log (Real.exp_pos _) hTexp
    have hM : T / (4 * π) * Real.log T ≤ mainTerm T := by
      unfold mainTerm
      rw [Real.log_div hTpos.ne' (by positivity)]
      have : T / (2 * π) * (Real.log T - Real.log (2 * π)) - T / (2 * π) =
          T / (2 * π) * (Real.log T - Real.log (2 * π) - 1) := by ring
      rw [this]
      have h1 : Real.log T / 2 ≤ Real.log T - Real.log (2 * π) - 1 := by linarith
      have h2 : 0 ≤ T / (2 * π) := by positivity
      calc T / (4 * π) * Real.log T = T / (2 * π) * (Real.log T / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
    have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
    have hMpos : 0 < mainTerm T := lt_of_lt_of_le (by positivity) hM
    have hE := hRvM T hT2
    rw [show ZeroCount T / mainTerm T - 1 = (ZeroCount T - mainTerm T) / mainTerm T by
      field_simp, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    calc |ZeroCount T - mainTerm T| ≤ C * Real.log T := hE
      _ = 4 * π * C / T * (T / (4 * π) * Real.log T) := by field_simp
      _ ≤ 4 * π * C / T * mainTerm T := mul_le_mul_of_nonneg_left hM (by positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun T : ℝ => 4 * π * C / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop T₀] with T hT
  rw [Real.norm_eq_abs]
  exact hbound T hT

end Kerr.RvM
