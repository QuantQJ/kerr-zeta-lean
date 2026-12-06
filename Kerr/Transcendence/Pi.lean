/-
Transcendence of π over ℚ (Lindemann 1882), via the Hermite–Lindemann argument
applied to α = iπ, e^{iπ} = -1.

Sources used (all Apache-2.0, part of Mathlib v4.35.0, imported, not copied):
* `LindemannWeierstrass.exp_polynomial_approx`
  (Mathlib/NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean, © 2022 Yuyang Zhao) —
  the analytic Hermite estimate.
* `Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`,
  `MvPolynomial.symmetricSubalgebra.aevalMultiset_map(_aroots_mem_range_algebraMap)`
  (Mathlib/RingTheory/MvPolynomial/Symmetric/Eval.lean, © 2022 Yuyang Zhao) —
  symmetric functions of conjugates are rational.
The reduction π ↦ ∏(1 + e^{θᵢ}) = 0 ↦ k + ∑ e^{βⱼ} = 0 follows the classical textbook proof
(Hermite/Lindemann, e.g. Niven, "Irrational Numbers", ch. 9); the Lean code in this file is
written for this file.
-/
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Algebraic.Basic

open Polynomial Complex
open scoped Nat

namespace KerrPi

/-- Hermite-type core: if `f : ℤ[X]` has `f(0) ≠ 0` and `k ≠ 0`, then
`k + ∑_{r root of f} exp r ≠ 0`. -/
theorem core (f : ℤ[X]) (hf0 : f.eval 0 ≠ 0) (k : ℤ) (hk : k ≠ 0) :
    (k : ℂ) + ((f.aroots ℂ).map exp).sum ≠ 0 := by
  intro H
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  have hf : f ≠ 0 := by rintro rfl; simp at hf0
  set a := f.leadingCoeff with ha_def
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hf
  set N := f.natDegree
  set m := f.aroots ℂ
  set B : ℝ := (|(a : ℝ)| ^ N * |c|)
  have hB0 : 0 ≤ B := by positivity
  -- eventually `card m * B * (B ^ n / n!) < 1`
  have hT := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul ((Multiset.card m : ℝ) * B)
  rw [mul_zero] at hT
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (hT.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes
    (n0 + 1 + (f.eval 0).natAbs + a.natAbs + k.natAbs + 2)
  obtain ⟨np, hnp, gp, hgp_deg, hgp⟩ := hc p (by omega) hp
  have hsplit : (f.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  obtain ⟨z, hz⟩ := Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (A := ℂ) f gp a (p * N) dvd_rfl (hgp_deg.trans (Nat.sub_le _ _)) hsplit
  set M : ℤ := a ^ (p * N) * np * k + p * z with hM
  -- p does not divide M
  have hpM : ¬ (p : ℤ) ∣ M := by
    rw [hM, dvd_add_left (dvd_mul_right _ _)]
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    intro h
    rcases hpp.dvd_or_dvd h with h | h
    · rcases hpp.dvd_or_dvd h with h | h
      · have := Int.natAbs_dvd_natAbs.mpr (hpp.dvd_of_dvd_pow h)
        simp only [Int.natAbs_natCast] at this
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) this
        omega
      · exact hnp h
    · have := Int.natAbs_dvd_natAbs.mpr h
      simp only [Int.natAbs_natCast] at this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) this
      omega
  have hM0 : M ≠ 0 := by rintro h; exact hpM (h ▸ dvd_zero _)
  -- the identity in ℂ
  have hid : (M : ℂ) = -((a : ℂ) ^ (p * N) *
      ((m.map fun r => (np : ℂ) * exp r - (p : ℂ) * aeval r gp).sum)) := by
    have hz' : (z : ℂ) = (a : ℂ) ^ (p * N) * (m.map fun r => aeval r gp).sum := by
      have h2 := hz
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h2
      rw [h2]; push_cast; rfl
    have H' : (m.map exp).sum = -(k : ℂ) := by linear_combination H
    rw [hM]; push_cast
    rw [hz', Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, H']
    ring
  -- norm bounds
  have h1 : (1 : ℝ) ≤ ‖(M : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hM0
  have hsum : ‖(m.map fun r => (np : ℂ) * exp r - (p : ℂ) * aeval r gp).sum‖ ≤
      Multiset.card m * (c ^ p / (p - 1)!) := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (c ^ p / (p - 1)!) ?_).trans (by simp [nsmul_eq_mul])
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    have := hgp hr
    simpa [zsmul_eq_mul, nsmul_eq_mul] using this
  have hcp : c ^ p ≤ |c| ^ p := (le_abs_self _).trans (by rw [abs_pow])
  have hlt := hn0 (p - 1) (by omega)
  have hp1 : p = (p - 1) + 1 := by have := hp.one_le; omega
  have key : ‖(M : ℂ)‖ ≤ (Multiset.card m : ℝ) * B * (B ^ (p - 1) / (p - 1)!) := by
    rw [hid, norm_neg, norm_mul, norm_pow, Complex.norm_intCast]
    calc |(a : ℝ)| ^ (p * N) * ‖(m.map fun r => (np : ℂ) * exp r - (p : ℂ) * aeval r gp).sum‖
        ≤ |(a : ℝ)| ^ (p * N) * (Multiset.card m * (|c| ^ p / (p - 1)!)) := by
          gcongr
          refine hsum.trans ?_
          gcongr
      _ = (Multiset.card m : ℝ) * B * (B ^ (p - 1) / (p - 1)!) := by
          rw [mul_assoc, show B * (B ^ (p - 1) / ((p - 1)! : ℝ)) = B ^ p / (p - 1)! by
            rw [mul_div_assoc', ← pow_succ', Nat.sub_add_cancel hp.one_le]]
          simp only [B, mul_pow, ← pow_mul, mul_comm N p]
          ring
  linarith
noncomputable def subsetSumPoly (σ : Type*) [Fintype σ] : (MvPolynomial σ ℚ)[X] :=
  ∏ t : Finset σ, (X - C (∑ i ∈ t, MvPolynomial.X i))

theorem subsetSumPoly_coeff_symm (σ : Type*) [Fintype σ] [DecidableEq σ] (n : ℕ) :
    ((subsetSumPoly σ).coeff n).IsSymmetric := by
  intro e
  rw [show (MvPolynomial.rename e) ((subsetSumPoly σ).coeff n) =
    ((subsetSumPoly σ).map (MvPolynomial.rename e).toRingHom).coeff n from
    (Polynomial.coeff_map _ _).symm]
  suffices h : (subsetSumPoly σ).map (MvPolynomial.rename e).toRingHom = subsetSumPoly σ by
    rw [h]
  unfold subsetSumPoly
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.finsetCongr e) _ _ fun t => ?_
  simp [Polynomial.map_sub, Polynomial.map_sum, Equiv.finsetCongr_apply, Finset.sum_map]

theorem subsetSumPoly_lifts (q : ℚ[X]) (hq : q.Monic) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (θ : σ → ℂ) (hθ : Finset.univ.val.map θ = q.aroots ℂ) :
    ∃ F₀ : ℚ[X], F₀.map (algebraMap ℚ ℂ) = ∏ t : Finset σ, (X - C (∑ i ∈ t, θ i)) := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hF : (∏ t : Finset σ, (X - C (∑ i ∈ t, θ i))) =
      (subsetSumPoly σ).map (MvPolynomial.aeval θ).toRingHom := by
    simp [subsetSumPoly, Polynomial.map_prod, Polynomial.map_sum]
  rw [hF, Polynomial.coeff_map]
  have hsym := subsetSumPoly_coeff_symm σ n
  have key := MvPolynomial.symmetricSubalgebra.aevalMultiset_map (R := ℚ) θ
    ⟨_, (MvPolynomial.mem_symmetricSubalgebra _).mpr hsym⟩
  simp only at key
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← key, hθ]
  have hsplit : (q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
    (σ := σ) (R := ℚ) (A := ℂ) (p := ⟨_, (MvPolynomial.mem_symmetricSubalgebra _).mpr hsym⟩)
    hsplit
  rw [hq.leadingCoeff] at this
  simpa only [one_smul, Multiset.map_id'] using this

/-- `core` for a rational polynomial (clear denominators first). -/
theorem core_rat (G : ℚ[X]) (hG : G.eval 0 ≠ 0) (k : ℤ) (hk : k ≠ 0) :
    (k : ℂ) + ((G.aroots ℂ).map exp).sum ≠ 0 := by
  obtain ⟨b, hb, hfb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) G
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) G
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hbG : b • G = C (b : ℚ) * G := by
    rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hroots : f.aroots ℂ = G.aroots ℂ := by
    rw [aroots_def, aroots_def, IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← Polynomial.map_map, hfb,
      hbG, Polynomial.map_mul, map_C, roots_C_mul]
    simpa using hb0
  have hf0 : f.eval 0 ≠ 0 := by
    intro h0
    have := congrArg (fun P => P.coeff 0) hfb
    simp only [coeff_map, coeff_smul, ← coeff_zero_eq_eval_zero] at this h0 hG
    rw [h0, map_zero, zsmul_eq_mul] at this
    exact hG ((mul_eq_zero.mp this.symm).resolve_left hb0)
  rw [← hroots]
  exact core f hf0 k hk

theorem transcendental_pi : Transcendental ℚ Real.pi := by
  intro hπ
  classical
  have hI : IsAlgebraic ℚ Complex.I := IsAlgebraic.of_pow two_pos (by
    rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
  have hπC : IsAlgebraic ℚ (Real.pi : ℂ) := by
    have := (isAlgebraic_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mpr hπ
    simpa using this
  set α : ℂ := (Real.pi : ℂ) * Complex.I with hα_def
  have hα : IsAlgebraic ℚ α := hπC.mul hI
  have hint : IsIntegral ℚ α := hα.isIntegral
  set q := minpoly ℚ α
  have hq : q.Monic := minpoly.monic hint
  set m := q.aroots ℂ
  have hαm : α ∈ m := mem_aroots.mpr ⟨minpoly.ne_zero hint, minpoly.aeval ℚ α⟩
  let θ : m.ToType → ℂ := fun x => x.fst
  have hθ : Finset.univ.val.map θ = m := Multiset.map_univ_coe m
  obtain ⟨F₀, hF₀⟩ := subsetSumPoly_lifts q hq θ hθ
  -- `∏ (1 + e^{θᵢ}) = 0` because `e^{iπ} = -1`
  have hprod : ∏ i, (1 + exp (θ i)) = 0 := by
    have : (m.map fun z => 1 + exp z).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α, hαm, by rw [hα_def, exp_pi_mul_I]; ring⟩)
    rw [← hθ, Multiset.map_map] at this
    exact this
  have hsum : ∑ t : Finset m.ToType, exp (∑ i ∈ t, θ i) = 0 := by
    rw [← hprod, Finset.prod_one_add, Finset.powerset_univ]
    simp [Complex.exp_sum]
  set S : Multiset ℂ := Finset.univ.val.map (fun t : Finset m.ToType => ∑ i ∈ t, θ i) with hS_def
  have hSexp : (S.map exp).sum = 0 := by
    rw [hS_def, Multiset.map_map]; exact hsum
  have hFS : (∏ t : Finset m.ToType, (X - C (∑ i ∈ t, θ i))) = (S.map fun s => X - C s).prod := by
    rw [hS_def, Multiset.map_map]; rfl
  set S0 := S.filter (· = 0)
  set S1 := S.filter (fun s => ¬ s = 0)
  have hSS : S0 + S1 = S := Multiset.filter_add_not _ _
  set k := S.count 0
  have hS0 : S0 = Multiset.replicate k 0 := Multiset.filter_eq' _ _
  have hk : 0 < k := Multiset.count_pos.mpr
    (Multiset.mem_map.mpr ⟨∅, Finset.mem_univ _, Finset.sum_empty⟩)
  set G := (S1.map fun s => X - C s).prod
  have hFG : (∏ t : Finset m.ToType, (X - C (∑ i ∈ t, θ i))) = X ^ k * G := by
    rw [hFS, ← hSS, Multiset.map_add, Multiset.prod_add, hS0, Multiset.map_replicate,
      Multiset.prod_replicate, map_zero, sub_zero]
  set G₀ := F₀ /ₘ X ^ k
  have hG₀ : G₀.map (algebraMap ℚ ℂ) = G := by
    rw [map_divByMonic _ (monic_X_pow k), Polynomial.map_pow, map_X, hF₀, hFG,
      mul_divByMonic_cancel_left _ (monic_X_pow k)]
  have hGroots : G₀.aroots ℂ = S1 := by
    rw [aroots_def, hG₀, roots_multiset_prod_X_sub_C]
  have hGne : G ≠ 0 := by
    refine Multiset.prod_ne_zero ?_
    intro h
    obtain ⟨s, -, hs⟩ := Multiset.mem_map.mp h
    exact X_sub_C_ne_zero s hs
  have hG0 : G₀.eval 0 ≠ 0 := by
    intro h0
    have h1 : G.eval 0 = 0 := by
      rw [← hG₀, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, h0, map_zero]
    have h2 : (0 : ℂ) ∈ G.roots := (mem_roots hGne).mpr h1
    rw [roots_multiset_prod_X_sub_C] at h2
    exact (Multiset.mem_filter.mp h2).2 rfl
  apply core_rat G₀ hG0 k (by exact_mod_cast hk.ne')
  rw [hGroots, ← hSexp, ← hSS, Multiset.map_add, Multiset.sum_add, hS0, Multiset.map_replicate,
    Multiset.sum_replicate, Complex.exp_zero, nsmul_eq_mul, mul_one]
  push_cast; ring

theorem pi_not_mem_quadratic (a b : ℚ) (d : ℕ) : Real.pi ≠ a + b * Real.sqrt d := by
  intro h
  apply transcendental_pi
  rw [h]
  have hs : IsAlgebraic ℚ (Real.sqrt d) := IsAlgebraic.of_pow two_pos (by
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (d : ℚ))
  have ha : IsAlgebraic ℚ (a : ℝ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) a
  have hb : IsAlgebraic ℚ (b : ℝ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) b
  exact ha.add (hb.mul hs)

end KerrPi

#print axioms KerrPi.transcendental_pi
#print axioms KerrPi.pi_not_mem_quadratic
