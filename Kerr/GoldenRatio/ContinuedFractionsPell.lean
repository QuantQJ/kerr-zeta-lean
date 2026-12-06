/-
# Pillar 2 Extensions: Fibonacci Sums, Continued Fractions, Diophantine Approximation, and Pell

This module extends `Certification.lean` with:
1. Additional Fibonacci/Lucas identities (sum formulas, convolution)
2. Continued fraction formalization: φ = [1; 1, 1, 1, ...] and convergents = F_{n+1}/F_n
3. Rational approximation and an explicit bad-approximability bound for φ
4. Pell equation connections: x² - 5y² = ±4 and all nonnegative solutions for d = 5

-/

import Mathlib

open scoped Real

namespace Kerr.Pillar2Extensions

/-! ## Definitions -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The conjugate of `φ`, sometimes written ψ. -/
noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

/-- The Lucas numbers: `L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_{n+1} + L_n`. -/
def lucas : ℕ → ℕ
  | 0     => 2
  | 1     => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem phi_eq : phi = Real.goldenRatio := rfl
theorem psi_eq : psi = Real.goldenConj := rfl

/-- Binet's formula for Fibonacci numbers (via Mathlib's `Real.coe_fib_eq`). -/
theorem fib_binet (n : ℕ) : (Nat.fib n : ℝ) = (phi ^ n - psi ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

/-- Binet's formula for Lucas numbers: `L_n = φ^n + ψ^n`. -/
theorem lucas_binet : ∀ n : ℕ, (lucas n : ℝ) = phi ^ n + psi ^ n
  | 0 => by norm_num [lucas]
  | 1 => by
    simp only [lucas, pow_one, Nat.cast_one, phi_eq, psi_eq, Real.goldenRatio_add_goldenConj]
  | n + 2 => by
    rw [lucas, Nat.cast_add, lucas_binet (n + 1), lucas_binet n]
    have h1 : phi ^ (n + 2) = phi ^ n * phi ^ 2 := by ring
    have h2 : psi ^ (n + 2) = psi ^ n * psi ^ 2 := by ring
    rw [h1, h2, phi_eq, psi_eq, Real.goldenRatio_sq, Real.goldenConj_sq]
    ring

/-- `L_{k+1} = F_{k+2} + F_k` over `ℕ`. -/
theorem lucas_succ_eq : ∀ k : ℕ, lucas (k + 1) = Nat.fib (k + 2) + Nat.fib k
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, lucas, lucas_succ_eq (k + 1), lucas_succ_eq k]
    have e1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have e2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have e3 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    show Nat.fib (k + 3) + Nat.fib (k + 1) + (Nat.fib (k + 2) + Nat.fib k)
      = Nat.fib (k + 4) + Nat.fib (k + 2)
    omega

/-! ## Additional Fibonacci/Lucas Identities -/

/-- Sum of first n Fibonacci numbers: Σ_{i=0}^{n-1} F_i = F_{n+1} - 1. -/
theorem fib_sum (n : ℕ) :
    ((List.range n).map (fun i => Nat.fib i)).sum = Nat.fib (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
    have e : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    show Nat.fib (k + 1) - 1 + Nat.fib k = Nat.fib (k + 2) - 1
    omega

/-- Fibonacci convolution: F_{m+n} = F_{m+1} * F_n + F_m * F_{n-1} for n ≥ 1. -/
theorem fib_convolution (m n : ℕ) (hn : 1 ≤ n) :
    Nat.fib (m + n) = Nat.fib (m + 1) * Nat.fib n + Nat.fib m * Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show m + (k + 1) = m + k + 1 by ring, Nat.fib_add, Nat.add_sub_cancel]
  ring

/-- Lucas-Fibonacci relationship: L_n = F_{n+1} + F_{n-1} for n ≥ 1. -/
theorem lucas_fib_relation (n : ℕ) (hn : 1 ≤ n) :
    (lucas n : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [lucas_succ_eq k, Nat.add_sub_cancel]
  push_cast
  ring

/-- Fibonacci doubling: F_{2n} = F_n * L_n. -/
theorem fib_doubling (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) = (Nat.fib n : ℝ) * (lucas n : ℝ) := by
  rw [fib_binet, fib_binet, lucas_binet]
  ring

/-! ## Continued Fractions: φ = [1; 1, 1, 1, ...] -/

/-- The continued fraction [1; 1, 1, ..., 1] with n ones.
    Convergents are F_{n+1}/F_n. -/
def continued_fraction_ones (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | n + 1 => 1 + 1 / continued_fraction_ones n

/-- φ is the limit of continued fraction convergents: φ = lim_{n→∞} F_{n+1}/F_n.
    This is a fundamental result: the ratio of consecutive Fibonacci numbers converges to the golden ratio. -/
theorem phi_as_continued_fraction_limit :
    Filter.Tendsto (fun n : ℕ => (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ))
      (Filter.atTop : Filter ℕ) (nhds phi) := by
  -- Key identity from Binet: F_{n+1} - φ F_n = ψ^n.
  have hsqrt : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have key : ∀ n : ℕ, (Nat.fib (n + 1) : ℝ) - phi * Nat.fib n = psi ^ n := by
    intro n
    rw [fib_binet, fib_binet]
    have hs : phi - psi = Real.sqrt 5 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_sub_goldenConj
    calc (phi ^ (n + 1) - psi ^ (n + 1)) / Real.sqrt 5 - phi * ((phi ^ n - psi ^ n) / Real.sqrt 5)
        = psi ^ n * (phi - psi) / Real.sqrt 5 := by ring
      _ = psi ^ n := by rw [hs]; field_simp
  have habs : |psi| < 1 := by
    rw [psi_eq, abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
  have hpow : Filter.Tendsto (fun n : ℕ => |psi| ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have hF : (1 : ℝ) ≤ Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hn
  have hF0 : (Nat.fib n : ℝ) ≠ 0 := by linarith
  have : (Nat.fib (n + 1) : ℝ) / Nat.fib n - phi = psi ^ n / Nat.fib n := by
    rw [← key n]; field_simp
  rw [Real.norm_eq_abs, this, abs_div, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < Nat.fib n)]
  exact div_le_self (pow_nonneg (abs_nonneg _) _) hF

/-! ## Diophantine Approximation -/

/-- Arbitrarily close rational approximation to φ, obtained from Fibonacci ratios.
This statement does not assert optimality among irrational numbers. The historical
declaration name is retained for compatibility; use `phi_rational_approximation`. -/
theorem phi_most_irrational :
    ∀ ε > 0, ∃ p q : ℤ, q > 0 ∧ |phi - (p : ℝ) / (q : ℝ)| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp phi_as_continued_fraction_limit ε hε
  refine ⟨(Nat.fib (N + 2) : ℤ), (Nat.fib (N + 1) : ℤ), ?_, ?_⟩
  · exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos N)
  · have h := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, abs_sub_comm] at h
    simpa using h

alias phi_rational_approximation := phi_most_irrational

/-- φ is badly approximable: a uniform lower bound with C = 1/4.
This is not the full sharp Hurwitz theorem. The historical name is retained for
compatibility; use `phi_badly_approximable`. -/
theorem hurwitz_phi :
    ∃ C > 0, ∀ p q : ℤ, q > 0 → |phi - (p : ℝ) / (q : ℝ)| ≥ C / (q : ℝ) ^ 2 := by
  -- Constant C = 1/4 (C = 1/√5 is not a valid lower bound: by Hurwitz infinitely many p/q beat it).
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro p q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set x : ℝ := (p : ℝ) with hx
  set y : ℝ := (q : ℝ) with hy
  have hsq5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5' : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [ge_iff_le, div_div, div_le_iff₀ (by positivity)]
  by_cases hbig : 1 ≤ |phi - x / y|
  · nlinarith
  push Not at hbig
  -- The norm form: (x - yφ)(x - yψ) = x² - xy - y² is a nonzero integer.
  have hprod : (x - y * phi) * (x - y * psi) = ((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ) := by
    push_cast
    have h1 : phi + psi = 1 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_add_goldenConj
    have h2 : phi * psi = -1 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_mul_goldenConj
    linear_combination (-(x * y)) * h1 + y ^ 2 * h2
  have hne : (p ^ 2 - p * q - q ^ 2 : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_eq_zero] at hprod
    rcases hprod with h | h
    · have : phi = x / y := by field_simp; linarith
      exact (show Irrational phi by rw [phi_eq]; exact Real.goldenRatio_irrational).ne_rational
        p q this
    · have : psi = x / y := by field_simp; linarith
      exact (show Irrational psi by rw [psi_eq]; exact Real.goldenConj_irrational).ne_rational
        p q this
  have hN : (1 : ℝ) ≤ |((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [← hprod, abs_mul] at hN
  have ha : |x - y * phi| = y * |phi - x / y| := by
    rw [show x - y * phi = -(y * (phi - x / y)) by field_simp; ring, abs_neg, abs_mul, abs_of_pos hq0]
  have hb : |x - y * psi| = y * |x / y - psi| := by
    rw [show x - y * psi = y * (x / y - psi) by field_simp, abs_mul, abs_of_pos hq0]
  have hs : phi - psi = Real.sqrt 5 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_sub_goldenConj
  have hbb : |x / y - psi| ≤ |phi - x / y| + Real.sqrt 5 := by
    calc |x / y - psi| = |(x / y - phi) + (phi - psi)| := by ring_nf
      _ ≤ |x / y - phi| + |phi - psi| := abs_add_le _ _
      _ = |phi - x / y| + Real.sqrt 5 := by rw [abs_sub_comm, hs, abs_of_nonneg hsq5']
  rw [ha, hb] at hN
  have hA := abs_nonneg (phi - x / y)
  have hB := abs_nonneg (x / y - psi)
  have hb4 : |x / y - psi| ≤ 4 := by linarith
  have hyA : 0 ≤ y * |phi - x / y| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb4 (mul_nonneg hyA hq0.le)]

/-! ## Pell Equations: x² - 5y² = ±4 -/

/-- `L_m² - 5 F_m² = 4 (φψ)^m` over `ℝ`. -/
theorem lucas_sq_sub_five_fib_sq (m : ℕ) :
    (lucas m : ℝ) ^ 2 - 5 * (Nat.fib m : ℝ) ^ 2 = 4 * (phi * psi) ^ m := by
  rw [lucas_binet, fib_binet, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  field_simp
  ring

/-- Solutions to x² - 5y² = -4 are given by (L_n, F_n) for odd n.
    Note: L_n² - 5*F_n² = 4*(-1)^n, so odd n gives -4, even n gives +4. -/
theorem pell_minus4_fibonacci (n : ℕ) :
    (lucas (2 * n + 1) : ℤ) ^ 2 - 5 * (Nat.fib (2 * n + 1) : ℤ) ^ 2 = -4 := by
  have h := lucas_sq_sub_five_fib_sq (2 * n + 1)
  have h2 : phi * psi = -1 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_mul_goldenConj
  have h3 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h2, h3] at h
  norm_num at h
  exact_mod_cast h

/-- Solutions to x² - 5y² = 4 are given by (L_n, F_n) for even n. -/
theorem pell_plus4_fibonacci (n : ℕ) :
    (lucas (2 * n) : ℤ) ^ 2 - 5 * (Nat.fib (2 * n) : ℤ) ^ 2 = 4 := by
  have h := lucas_sq_sub_five_fib_sq (2 * n)
  have h2 : phi * psi = -1 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_mul_goldenConj
  have h3 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [h2, h3] at h
  norm_num at h
  exact_mod_cast h

/-- Fundamental solution to Pell's equation x² - 5y² = 1 is (9, 4).
    Note: (L_4, F_4) = (7, 3) gives 7² - 5*3² = 4, not 1.
    The fundamental solution (9, 4) can be obtained from (L_4, F_4) via composition. -/
theorem pell_fundamental_solution :
    ∃ x y : ℕ, x ^ 2 - 5 * y ^ 2 = 1 := by
  -- The fundamental solution is (9, 4): 9² - 5*4² = 81 - 80 = 1
  exact ⟨9, 4, by norm_num⟩

/-! ## Connection to √5 Continued Fractions -/

theorem sqrt5_floor : ⌊Real.sqrt 5⌋ = 2 := by
  rw [Int.floor_eq_iff]
  constructor
  · push_cast
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · push_cast
    rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt5_sub_two_pos : 0 < Real.sqrt 5 - 2 := by
  have : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem intFractPair_of_inv_sqrt5_sub_two :
    GenContFract.IntFractPair.of ((Real.sqrt 5 - 2)⁻¹) =
      (⟨4, Real.sqrt 5 - 2⟩ : GenContFract.IntFractPair ℝ) := by
  have hpos := sqrt5_sub_two_pos
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 5 - 2)⁻¹ = Real.sqrt 5 + 2 := by
    exact inv_eq_of_mul_eq_one_right (by linear_combination h5)
  have hfl : ⌊Real.sqrt 5 + 2⌋ = 4 := by
    rw [show Real.sqrt 5 + 2 = Real.sqrt 5 + ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast,
      sqrt5_floor]
    rfl
  simp only [GenContFract.IntFractPair.of, hinv, hfl, Int.fract, Int.cast_ofNat]
  congr 1
  ring

/-- √5 has continued fraction [2; 4, 4, 4, ...] with period 1 (just 4 repeating).
    This is a standard result in continued fraction theory.
    (Formal statement via Mathlib's `GenContFract.of`: head term 2, every partial
    denominator 4.) -/
theorem sqrt5_continued_fraction :
    (GenContFract.of (Real.sqrt 5)).h = 2 ∧
      ∀ n : ℕ, (GenContFract.of (Real.sqrt 5)).partDens.get? n = some 4 := by
  have hpos := sqrt5_sub_two_pos
  have hfract : Int.fract (Real.sqrt 5) = Real.sqrt 5 - 2 := by
    rw [Int.fract, sqrt5_floor]; norm_num
  have hstream : ∀ n : ℕ, GenContFract.IntFractPair.stream (Real.sqrt 5) (n + 1) =
      some ⟨4, Real.sqrt 5 - 2⟩ := by
    intro n
    induction n with
    | zero =>
      rw [GenContFract.IntFractPair.stream_succ_of_some
        (GenContFract.IntFractPair.stream_zero (Real.sqrt 5))
        (by simp only [GenContFract.IntFractPair.of]; rw [hfract]; exact hpos.ne')]
      simp only [GenContFract.IntFractPair.of, hfract]
      rw [← GenContFract.IntFractPair.of, intFractPair_of_inv_sqrt5_sub_two]
    | succ k ih =>
      rw [GenContFract.IntFractPair.stream_succ_of_some ih (by exact hpos.ne')]
      exact congrArg some intFractPair_of_inv_sqrt5_sub_two
  refine ⟨?_, fun n => ?_⟩
  · rw [GenContFract.of_h_eq_floor, sqrt5_floor]; norm_num
  · have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (hstream n)
    simp [GenContFract.partDens, Stream'.Seq.map_get?, hs]

/-! ## Further identities -/

/-- `∑_{i ≤ n} F_i² = F_n · F_{n+1}`. -/
theorem fib_sum_squares (n : ℕ) :
    ((List.range (n + 1)).map (fun i => Nat.fib i ^ 2)).sum = Nat.fib n * Nat.fib (n + 1) := by
  induction n with
  | zero => simp [List.range_succ]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [e]
    ring

/-- The index shift is
    `continued_fraction_ones n = F_{n+2}/F_{n+1}`, for every `n`. -/
theorem continued_fraction_convergent (n : ℕ) :
    continued_fraction_ones n = (Nat.fib (n + 2) : ℚ) / (Nat.fib (n + 1) : ℚ) := by
  induction n with
  | zero => simp [continued_fraction_ones]
  | succ k ih =>
    have h1 : (0 : ℚ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)
    have h2 : (0 : ℚ) < Nat.fib (k + 2) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos _)
    have e : (Nat.fib (k + 3) : ℚ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast (Nat.fib_add_two : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2))
    show 1 + 1 / continued_fraction_ones k = (Nat.fib (k + 3) : ℚ) / (Nat.fib (k + 2) : ℚ)
    rw [ih, e]
    field_simp
    ring

/-- The solution `(9, 4)` of `x² - 5y² = 1`, as a Mathlib Pell solution. -/
def pell5Fund : Pell.Solution₁ 5 := Pell.Solution₁.mk 9 4 (by norm_num)

/-- `(9, 4)` is the fundamental solution of `x² - 5y² = 1`. -/
theorem pell5Fund_isFundamental : Pell.IsFundamental pell5Fund := by
  refine ⟨by simp [pell5Fund], by simp [pell5Fund], fun {b} hb => ?_⟩
  simp only [pell5Fund, Pell.Solution₁.x_mk]
  have hp := b.prop
  generalize b.x = x at *
  generalize b.y = y at *
  by_contra hlt
  push Not at hlt
  have hy1 : y ≤ 3 := by nlinarith
  have hy2 : -3 ≤ y := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

/-- Powers of the fundamental solution in closed form:
    `xₙ + yₙ√5 = (9 + 4√5)ⁿ` and `xₙ - yₙ√5 = (9 - 4√5)ⁿ`. -/
theorem pell5Fund_pow (n : ℕ) :
    ((pell5Fund ^ n).x : ℝ) + (pell5Fund ^ n).y * Real.sqrt 5 = (9 + 4 * Real.sqrt 5) ^ n ∧
      ((pell5Fund ^ n).x : ℝ) - (pell5Fund ^ n).y * Real.sqrt 5 = (9 - 4 * Real.sqrt 5) ^ n := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => simp
  | succ k ih =>
    have hx9 : pell5Fund.x = 9 := rfl
    have hy4 : pell5Fund.y = 4 := rfl
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, pow_succ, pow_succ, ← ih.1, ← ih.2,
      hx9, hy4]
    push_cast
    constructor <;> linear_combination (-4 * ((pell5Fund ^ k).y : ℝ)) * h5

/-- Every solution with `x, y ≥ 0` is `xₙ = (εⁿ + ε̄ⁿ)/2`, `yₙ = (εⁿ - ε̄ⁿ)/(2√5)`,
    `ε = 9 + 4√5`. -/
theorem pell_all_solutions (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 - 5 * y ^ 2 = 1) :
    ∃ n : ℕ, (x : ℝ) = ((9 + 4 * Real.sqrt 5) ^ n + (9 - 4 * Real.sqrt 5) ^ n) / 2 ∧
      (y : ℝ) = ((9 + 4 * Real.sqrt 5) ^ n - (9 - 4 * Real.sqrt 5) ^ n) / (2 * Real.sqrt 5) := by
  have hxpos : 0 < x := by
    rcases hx.lt_or_eq with hlt | heq
    · exact hlt
    · subst heq; nlinarith
  let a : Pell.Solution₁ 5 := Pell.Solution₁.mk x y h
  obtain ⟨n, hn⟩ := pell5Fund_isFundamental.eq_pow_of_nonneg (a := a)
    (by simpa [a] using hxpos) (by simpa [a] using hy)
  have hxa : x = (pell5Fund ^ n).x := by
    rw [← hn]; simp [a]
  have hya : y = (pell5Fund ^ n).y := by
    rw [← hn]; simp [a]
  obtain ⟨h1, h2⟩ := pell5Fund_pow n
  have hs : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨n, ?_, ?_⟩
  · rw [hxa, ← h1, ← h2]; ring
  · rw [hya, ← h1, ← h2]; field_simp; ring

/-- The stream of integer/fractional parts of `√5` is constantly `⟨4, √5 - 2⟩` after step 0. -/
theorem sqrt5_stream (n : ℕ) :
    GenContFract.IntFractPair.stream (Real.sqrt 5) (n + 1) = some ⟨4, Real.sqrt 5 - 2⟩ := by
  have hpos := sqrt5_sub_two_pos
  have hfract : Int.fract (Real.sqrt 5) = Real.sqrt 5 - 2 := by
    rw [Int.fract, sqrt5_floor]; norm_num
  induction n with
  | zero =>
    rw [GenContFract.IntFractPair.stream_succ_of_some
      (GenContFract.IntFractPair.stream_zero (Real.sqrt 5))
      (by simp only [GenContFract.IntFractPair.of]; rw [hfract]; exact hpos.ne')]
    simp only [GenContFract.IntFractPair.of, hfract]
    rw [← GenContFract.IntFractPair.of, intFractPair_of_inv_sqrt5_sub_two]
  | succ k ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih (by exact hpos.ne')]
    exact congrArg some intFractPair_of_inv_sqrt5_sub_two

theorem sqrt5_s_get (n : ℕ) :
    (GenContFract.of (Real.sqrt 5)).s.get? n = some ⟨1, 4⟩ := by
  rw [GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (sqrt5_stream n)]
  norm_num

theorem lucas_add_six (m : ℕ) : lucas (m + 6) = 4 * lucas (m + 3) + lucas m := by
  have h0 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
  have h1 : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
  have h2 : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := rfl
  have h3 : lucas (m + 5) = lucas (m + 4) + lucas (m + 3) := rfl
  have h4 : lucas (m + 6) = lucas (m + 5) + lucas (m + 4) := rfl
  omega

theorem fib_add_six (m : ℕ) : Nat.fib (m + 6) = 4 * Nat.fib (m + 3) + Nat.fib m := by
  have h0 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h2 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have h3 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have h4 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  omega

/-- The `n`-th convergent of `√5 = [2; 4, 4, 4, ...]` (Mathlib's `GenContFract.of`) is exactly
    `L_{3n+3}/F_{3n+3}`: numerator `L_{3n+3}/2`, denominator `F_{3n+3}/2`. -/
theorem sqrt5_convergents_fibonacci (n : ℕ) :
    (GenContFract.of (Real.sqrt 5)).nums n = (lucas (3 * n + 3) : ℝ) / 2 ∧
      (GenContFract.of (Real.sqrt 5)).dens n = (Nat.fib (3 * n + 3) : ℝ) / 2 ∧
      (GenContFract.of (Real.sqrt 5)).convs n =
        (lucas (3 * n + 3) : ℝ) / (Nat.fib (3 * n + 3) : ℝ) := by
  set g := GenContFract.of (Real.sqrt 5)
  have hh : g.h = 2 := by
    show (GenContFract.of (Real.sqrt 5)).h = 2
    rw [GenContFract.of_h_eq_floor, sqrt5_floor]; norm_num
  have L3 : lucas 3 = 4 := rfl
  have L6 : lucas 6 = 18 := rfl
  have F3 : Nat.fib 3 = 2 := by decide
  have F6 : Nat.fib 6 = 8 := by decide
  have key : ∀ n : ℕ,
      (g.nums n = (lucas (3 * n + 3) : ℝ) / 2 ∧ g.nums (n + 1) = (lucas (3 * n + 6) : ℝ) / 2) ∧
      (g.dens n = (Nat.fib (3 * n + 3) : ℝ) / 2 ∧
        g.dens (n + 1) = (Nat.fib (3 * n + 6) : ℝ) / 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [GenContFract.zeroth_num_eq_h, hh, L3]; norm_num
      · rw [GenContFract.first_num_eq (sqrt5_s_get 0), hh, L6]; norm_num
      · rw [GenContFract.zeroth_den_eq_one, F3]; norm_num
      · rw [GenContFract.first_den_eq (sqrt5_s_get 0), F6]; norm_num
    | succ k ih =>
      obtain ⟨⟨a0, a1⟩, b0, b1⟩ := ih
      have i1 : 3 * (k + 1) + 3 = 3 * k + 6 := by ring
      have i2 : 3 * (k + 1) + 6 = (3 * k + 3) + 6 := by ring
      rw [i1, i2]
      refine ⟨⟨a1, ?_⟩, b1, ?_⟩
      · rw [GenContFract.nums_recurrence (sqrt5_s_get (k + 1)) a0 a1, lucas_add_six (3 * k + 3),
          show 3 * k + 3 + 3 = 3 * k + 6 by ring]
        push_cast; ring
      · rw [GenContFract.dens_recurrence (sqrt5_s_get (k + 1)) b0 b1, fib_add_six (3 * k + 3),
          show 3 * k + 3 + 3 = 3 * k + 6 by ring]
        push_cast; ring
  obtain ⟨⟨hn, -⟩, hd, -⟩ := key n
  refine ⟨hn, hd, ?_⟩
  show g.nums n / g.dens n = _
  rw [hn, hd]
  have : (0 : ℝ) < Nat.fib (3 * n + 3) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  field_simp

/-- Error bound for the Lucas/Fibonacci ratios: for `m ≥ 2`, `|√5 - L_m/F_m| < 1/F_m²`.
    In particular this holds for the convergents `L_{3k}/F_{3k}` of `√5`, `k ≥ 1`. -/
theorem sqrt5_lucas_fib_approx (m : ℕ) (hm : 2 ≤ m) :
    |Real.sqrt 5 - (lucas m : ℝ) / (Nat.fib m : ℝ)| < 1 / (Nat.fib m : ℝ) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have hLn : 2 * Nat.fib (j + 2) ≤ lucas (j + 2) := by
    have e1 := lucas_succ_eq (j + 1)
    have e2 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
    have e3 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have e4 : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (Nat.le_succ j)
    show 2 * Nat.fib (j + 2) ≤ lucas (j + 1 + 1)
    rw [e1]
    show 2 * Nat.fib (j + 2) ≤ Nat.fib (j + 3) + Nat.fib (j + 1)
    omega
  set L : ℝ := ((lucas (j + 2) : ℕ) : ℝ) with hLdef
  set F : ℝ := ((Nat.fib (j + 2) : ℕ) : ℝ) with hFdef
  have hF : 1 ≤ F := by
    rw [hFdef]; exact Nat.one_le_cast.mpr (Nat.fib_pos.mpr (by omega))
  have hLF : 2 * F ≤ L := by rw [hLdef, hFdef]; exact_mod_cast hLn
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpell : |L ^ 2 - 5 * F ^ 2| = 4 := by
    have := lucas_sq_sub_five_fib_sq (j + 2)
    have h2 : phi * psi = -1 := by rw [phi_eq, psi_eq]; exact Real.goldenRatio_mul_goldenConj
    rw [h2] at this
    rw [hLdef, hFdef, this, abs_mul, abs_pow, abs_neg, abs_one, one_pow]; norm_num
  have hF0 : 0 < F := by linarith
  have hpos : 0 < Real.sqrt 5 * F + L := by nlinarith
  -- √5 - L/F = (5F² - L²) / (F (√5 F + L))
  have hrw : Real.sqrt 5 - L / F = (5 * F ^ 2 - L ^ 2) / (F * (Real.sqrt 5 * F + L)) := by
    field_simp
    linear_combination F ^ 2 * h5
  rw [hrw, abs_div, abs_sub_comm, hpell, abs_of_pos (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have h4 : 4 * F < Real.sqrt 5 * F + L := by nlinarith [mul_lt_mul_of_pos_right hs2 hF0]
  nlinarith [mul_lt_mul_of_pos_left h4 hF0]

/-- The convergents `L_{3k}/F_{3k}` of `√5` (`k ≥ 1`) satisfy `|√5 - L_{3k}/F_{3k}| < 1/F_{3k}²`. -/
theorem sqrt5_convergents_error (k : ℕ) (hk : 1 ≤ k) :
    |Real.sqrt 5 - (lucas (3 * k) : ℝ) / (Nat.fib (3 * k) : ℝ)| < 1 / (Nat.fib (3 * k) : ℝ) ^ 2 :=
  sqrt5_lucas_fib_approx (3 * k) (by omega)

/-- The convergents `L_{3n+3}/F_{3n+3}` tend to `√5`. -/
theorem sqrt5_convergents_tendsto :
    Filter.Tendsto (fun n : ℕ => (lucas (3 * n + 3) : ℝ) / (Nat.fib (3 * n + 3) : ℝ))
      Filter.atTop (nhds (Real.sqrt 5)) := by
  have := GenContFract.of_convergence (Real.sqrt 5)
  refine this.congr fun n => ?_
  exact (sqrt5_convergents_fibonacci n).2.2

alias phi_badly_approximable := hurwitz_phi

end Kerr.Pillar2Extensions
